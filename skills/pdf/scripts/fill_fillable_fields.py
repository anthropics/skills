import argparse
import json
import sys

from pypdf import PdfReader, PdfWriter

from extract_form_field_info import get_field_info, load_template_info




def fill_pdf_fields(input_pdf_path: str, fields_json_path: str, output_pdf_path: str):
    fill_pdf_fields_from_reader(PdfReader(input_pdf_path), fields_json_path, output_pdf_path)


def fill_pdf_fields_from_reader(reader, fields_json_path, output_pdf_path, cached_fields=None):
    with open(fields_json_path) as f:
        fields = json.load(f)
    fields_by_page = {}
    for field in fields:
        if "value" in field:
            field_id = field["field_id"]
            page = field["page"]
            if page not in fields_by_page:
                fields_by_page[page] = {}
            fields_by_page[page][field_id] = field["value"]
    
    has_error = False
    field_info = get_field_info(reader) if cached_fields is None else cached_fields
    fields_by_ids = {f["field_id"]: f for f in field_info}
    for field in fields:
        existing_field = fields_by_ids.get(field["field_id"])
        if not existing_field:
            has_error = True
            print(f"ERROR: `{field['field_id']}` is not a valid field ID")
        elif field["page"] != existing_field["page"]:
            has_error = True
            print(f"ERROR: Incorrect page number for `{field['field_id']}` (got {field['page']}, expected {existing_field['page']})")
        else:
            if "value" in field:
                err = validation_error_for_field_value(existing_field, field["value"])
                if err:
                    print(err)
                    has_error = True
    if has_error:
        sys.exit(1)

    writer = PdfWriter(clone_from=reader)
    if cached_fields is not None:
        requested_by_page = {}
        for field in fields:
            page = field["page"]
            if type(page) is not int:
                raise ValueError(f"Invalid PDF page number: {page!r}.")
            requested = requested_by_page.setdefault(page, {})
            field_id = field["field_id"]
            if field_id in requested:
                raise ValueError(f"Duplicate request for PDF field `{field_id}` on page {page}.")
            requested[field_id] = field
        verify_cached_targets(writer, requested_by_page)

    for page, field_values in fields_by_page.items():
        writer.update_page_form_field_values(writer.pages[page - 1], field_values, auto_regenerate=False)

    writer.set_need_appearances_writer(True)
    
    with open(output_pdf_path, "wb" if cached_fields is None else "xb") as f:
        writer.write(f)


def verify_cached_targets(writer, requested_by_page):
    """Check only the requested widgets, using the same names pypdf uses to write."""
    selected_parents = set()
    for page, fields in requested_by_page.items():
        if type(page) is not int or not 1 <= page <= len(writer.pages):
            raise ValueError(f"Invalid PDF page number: {page!r}.")
        targets = {field_id: [] for field_id in fields}
        for ref in writer.pages[page - 1].get("/Annots", []):
            widget = ref.get_object()
            if widget.get("/Subtype") != "/Widget":
                continue
            parent = widget if "/FT" in widget and "/T" in widget else widget.get("/Parent")
            if parent is None:
                continue
            parent = parent.get_object()
            names = {writer._get_qualified_field_name(parent=parent), parent.get("/T")}
            for field_id in names.intersection(targets):
                targets[field_id].append((parent, widget))

        for field_id, matches in targets.items():
            if not matches or len({id(parent) for parent, _ in matches}) != 1:
                raise ValueError(f"`{field_id}` has no unique PDF field on page {page}.")
            field = fields[field_id]
            if "value" not in field:
                continue
            value = field["value"]
            parent = matches[0][0]
            if id(parent) in selected_parents:
                raise ValueError(f"PDF field `{field_id}` was targeted more than once.")
            selected_parents.add(id(parent))
            field_type = parent.get("/FT")
            if field_type == "/Tx":
                continue
            if field_type == "/Ch":
                options = parent.get_inherited("/Opt", [])
                allowed = [option[0] if isinstance(option, list) else option for option in options]
                if value in allowed:
                    continue
            if field_type == "/Btn":
                # A radio group is one field, but its widgets may span pages.
                # The requested page must match the field above; only widgets
                # with the very same parent can supply additional states.
                if any(button_has_value(widget, value) for _, widget in matches):
                    continue
                if parent.get("/Kids") and any(
                    button_has_value(widget, value)
                    for other_page in writer.pages
                    for ref in other_page.get("/Annots", [])
                    for widget in [ref.get_object()]
                    if widget.get("/Subtype") == "/Widget"
                    and widget.get("/Parent") is not None
                    and widget["/Parent"].get_object() is parent
                ):
                    continue
            raise ValueError(f"Unsupported value {value!r} for PDF field `{field_id}` on page {page}.")


def button_has_value(widget, value):
    return "/AP" in widget and "/N" in widget["/AP"] and value in widget["/AP"]["/N"]


def validation_error_for_field_value(field_info, field_value):
    field_type = field_info["type"]
    field_id = field_info["field_id"]
    if field_type == "checkbox":
        checked_val = field_info["checked_value"]
        unchecked_val = field_info["unchecked_value"]
        if field_value != checked_val and field_value != unchecked_val:
            return f'ERROR: Invalid value "{field_value}" for checkbox field "{field_id}". The checked value is "{checked_val}" and the unchecked value is "{unchecked_val}"'
    elif field_type == "radio_group":
        option_values = [opt["value"] for opt in field_info["radio_options"]]
        if field_value not in option_values:
            return f'ERROR: Invalid value "{field_value}" for radio group field "{field_id}". Valid values are: {option_values}' 
    elif field_type == "choice":
        choice_values = [opt["value"] for opt in field_info["choice_options"]]
        if field_value not in choice_values:
            return f'ERROR: Invalid value "{field_value}" for choice field "{field_id}". Valid values are: {choice_values}'
    return None


def monkeypatch_pydpf_method():
    from pypdf.generic import DictionaryObject
    from pypdf.constants import FieldDictionaryAttributes

    original_get_inherited = DictionaryObject.get_inherited

    def patched_get_inherited(self, key: str, default = None):
        result = original_get_inherited(self, key, default)
        if key == FieldDictionaryAttributes.Opt:
            if isinstance(result, list) and all(isinstance(v, list) and len(v) == 2 for v in result):
                result = [r[0] for r in result]
        return result

    DictionaryObject.get_inherited = patched_get_inherited


def main():
    parser = argparse.ArgumentParser(description="Fill fields in a PDF form.")
    parser.add_argument("input_pdf")
    parser.add_argument("field_values_json")
    parser.add_argument("output_pdf")
    parser.add_argument("--reuse-template-info", metavar="TEMPLATE_JSON",
                        help="Reuse field information exported for an identical PDF.")
    args = parser.parse_args()
    monkeypatch_pydpf_method()
    if not args.reuse_template_info:
        fill_pdf_fields(args.input_pdf, args.field_values_json, args.output_pdf)
        return

    try:
        with open(args.input_pdf, "rb") as pdf_stream:
            field_info = load_template_info(args.reuse_template_info, pdf_stream)
            fill_pdf_fields_from_reader(PdfReader(pdf_stream), args.field_values_json, args.output_pdf, field_info)
    except (OSError, TypeError, KeyError, ValueError) as exc:
        parser.exit(1, f"Error: {exc}\n")


if __name__ == "__main__":
    main()
