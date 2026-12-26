import argparse
import json
from hashlib import sha256
from io import BytesIO
from pathlib import Path

from pypdf import PdfReader




def get_full_annotation_field_id(annotation):
    components = []
    while annotation:
        field_name = annotation.get('/T')
        if field_name:
            components.append(field_name)
        annotation = annotation.get('/Parent')
    return ".".join(reversed(components)) if components else None


def make_field_dict(field, field_id):
    field_dict = {"field_id": field_id}
    ft = field.get('/FT')
    if ft == "/Tx":
        field_dict["type"] = "text"
    elif ft == "/Btn":
        field_dict["type"] = "checkbox"  
        states = field.get("/_States_", [])
        if len(states) == 2:
            if "/Off" in states:
                field_dict["checked_value"] = states[0] if states[0] != "/Off" else states[1]
                field_dict["unchecked_value"] = "/Off"
            else:
                print(f"Unexpected state values for checkbox `${field_id}`. Its checked and unchecked values may not be correct; if you're trying to check it, visually verify the results.")
                field_dict["checked_value"] = states[0]
                field_dict["unchecked_value"] = states[1]
    elif ft == "/Ch":
        field_dict["type"] = "choice"
        states = field.get("/_States_", [])
        field_dict["choice_options"] = [{
            "value": state[0],
            "text": state[1],
        } for state in states]
    else:
        field_dict["type"] = f"unknown ({ft})"
    return field_dict


def get_field_info(reader: PdfReader):
    fields = reader.get_fields()

    field_info_by_id = {}
    possible_radio_names = set()

    for field_id, field in fields.items():
        if field.get("/Kids"):
            if field.get("/FT") == "/Btn":
                possible_radio_names.add(field_id)
            continue
        field_info_by_id[field_id] = make_field_dict(field, field_id)


    radio_fields_by_id = {}

    for page_index, page in enumerate(reader.pages):
        annotations = page.get('/Annots', [])
        for ann in annotations:
            field_id = get_full_annotation_field_id(ann)
            if field_id in field_info_by_id:
                field_info_by_id[field_id]["page"] = page_index + 1
                field_info_by_id[field_id]["rect"] = ann.get('/Rect')
            elif field_id in possible_radio_names:
                try:
                    on_values = [v for v in ann["/AP"]["/N"] if v != "/Off"]
                except KeyError:
                    continue
                if len(on_values) == 1:
                    rect = ann.get("/Rect")
                    if field_id not in radio_fields_by_id:
                        radio_fields_by_id[field_id] = {
                            "field_id": field_id,
                            "type": "radio_group",
                            "page": page_index + 1,
                            "radio_options": [],
                        }
                    radio_fields_by_id[field_id]["radio_options"].append({
                        "value": on_values[0],
                        "rect": rect,
                    })

    fields_with_location = []
    for field_info in field_info_by_id.values():
        if "page" in field_info:
            fields_with_location.append(field_info)
        else:
            print(f"Unable to determine location for field id: {field_info.get('field_id')}, ignoring")

    def sort_key(f):
        if "radio_options" in f:
            rect = f["radio_options"][0]["rect"] or [0, 0, 0, 0]
        else:
            rect = f.get("rect") or [0, 0, 0, 0]
        adjusted_position = [-rect[1], rect[0]]
        return [f.get("page"), adjusted_position]
    
    sorted_fields = fields_with_location + list(radio_fields_by_id.values())
    sorted_fields.sort(key=sort_key)

    return sorted_fields


def write_field_info(pdf_path: str, json_output_path: str):
    reader = PdfReader(pdf_path)
    field_info = get_field_info(reader)
    with open(json_output_path, "w") as f:
        json.dump(field_info, f, indent=2)
    print(f"Wrote {len(field_info)} fields to {json_output_path}")


def load_template_info(template_path, pdf_stream):
    digest = sha256()
    for chunk in iter(lambda: pdf_stream.read(1024 * 1024), b""):
        digest.update(chunk)
    pdf_stream.seek(0)

    template = json.loads(Path(template_path).read_text(encoding="utf-8"))
    version = template.get("schema_version") if isinstance(template, dict) else None
    if type(version) is not int or version != 1:
        raise ValueError("Unsupported template info format; export a new template JSON.")
    if template.get("pdf_sha256") != digest.hexdigest():
        raise ValueError("Template info does not match this PDF; export it for this PDF.")
    fields = template.get("fields")
    if not isinstance(fields, list):
        raise ValueError("Invalid fields in template info.")
    for field in fields:
        if not (
            isinstance(field, dict)
            and isinstance(field.get("field_id"), str) and field["field_id"]
            and type(field.get("page")) is int and field["page"] >= 1
            and isinstance(field.get("type"), str) and field["type"]
        ):
            raise ValueError("Invalid fields in template info.")
    return fields


def main():
    parser = argparse.ArgumentParser(description="Extract field information from a fillable PDF.")
    parser.add_argument("input_pdf", type=Path)
    parser.add_argument("output_json", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--export-template-info", action="store_true",
                       help="Write reusable field information tied to this exact PDF.")
    modes.add_argument("--reuse-template-info", type=Path, metavar="TEMPLATE_JSON",
                       help="Reuse field information exported for an identical PDF.")
    args = parser.parse_args()

    if not (args.export_template_info or args.reuse_template_info):
        write_field_info(str(args.input_pdf), str(args.output_json))
        return

    try:
        if args.reuse_template_info:
            with args.input_pdf.open("rb") as pdf_stream:
                field_info = load_template_info(args.reuse_template_info, pdf_stream)
            output = field_info
        else:
            pdf_bytes = args.input_pdf.read_bytes()
            field_info = get_field_info(PdfReader(BytesIO(pdf_bytes)))
            output = {
                "schema_version": 1,
                "pdf_sha256": sha256(pdf_bytes).hexdigest(),
                "fields": field_info,
            }

        # Refuse to overwrite the PDF, the reusable JSON, or any existing output.
        payload = json.dumps(output, indent=2)
        with args.output_json.open("x", encoding="utf-8") as f:
            f.write(payload)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"Error: {exc}\n")
    print(f"Wrote {len(field_info)} fields to {args.output_json}")


if __name__ == "__main__":
    main()
