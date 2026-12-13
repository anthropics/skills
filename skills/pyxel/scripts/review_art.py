# /// script
# requires-python = ">=3.11"
# dependencies = ["Pillow>=10"]
# ///
"""Inspect a native-pixel PNG before import or a region exported by read_image."""

import argparse
import os
from pathlib import Path
import stat
import struct
from tempfile import TemporaryDirectory

from PIL import Image, ImageChops, ImageColor, ImageDraw, ImageFont


DEFAULT_COLORS = """
000000 2b335f 7e2072 19959c 8b4852 395c98 a9c1ff eeeeee
d4186c d38441 e9c35b 70c6a9 7696de a3a3a3 ff9798 edc7b0
""".split()
PAPER = (235, 235, 235)
INK = (36, 36, 36)


def read_palette(path):
    lines = DEFAULT_COLORS
    if path is not None:
        # Pyxel splits on LF; CRLF and surrounding whitespace are also accepted.
        with path.open(encoding="utf-8", newline="\n") as palette_file:
            lines = palette_file.readlines()
    colors = []
    for line_number, line in enumerate(lines, start=1):
        # Python strips these four separators as whitespace; Pyxel's Rust parser keeps them.
        if any(separator in line for separator in "\x1c\x1d\x1e\x1f"):
            raise ValueError(f"unexpected control character on palette line {line_number}")
        color = line.strip()
        if not color:
            continue
        if len(color) != 6 or any(c not in "0123456789abcdefABCDEF" for c in color):
            raise ValueError(f"expected one RRGGBB color on line {line_number}")
        if len(colors) == 256:
            raise ValueError(f"palette exceeds the 256 drawable colors on line {line_number}")
        colors.append(ImageColor.getrgb("#" + color))
    if not colors:
        raise ValueError("expected at least one palette entry")
    return colors


def read_16bit_png(stream, src, raw_mode, transparency):
    if raw_mode in ("RGB;16B", "RGBA;16B"):
        # Pillow exposes one byte per channel. Read the other byte using its
        # opposite-endian raw decoder with the same PNG filters and interlacing.
        mode = src.mode
        high = src.tobytes()
        with Image.open(stream) as lower:
            codec, region, offset, _ = lower.tile[0]
            lower.tile = [(codec, region, offset, mode + ";16L")]
            low = lower.tobytes()
    else:
        if raw_mode == "LA;16B":
            # Each gray/alpha pixel is four bytes. Keep all four before scaling.
            codec, region, offset, _ = src.tile[0]
            src.tile = [(codec, region, offset, "RGBA")]
            raw = src.tobytes()
            mode = "LA"
        else:
            raw = src.tobytes("raw", "I;16B")
            mode = "L"
        high, low = raw[::2], raw[1::2]

    # Pyxel rounds 16-bit samples to the nearest 8-bit channel value.
    pixels = bytes((h * 256 + l + 128) // 257 for h, l in zip(high, low))
    image = Image.frombytes(mode, src.size, pixels)
    if mode in ("LA", "RGBA"):
        # Reserve 0 and 255 for truly transparent and truly opaque source pixels.
        alpha = bytearray(image.getchannel("A").tobytes())
        for i, offset in enumerate(range(len(mode) - 1, len(low), len(mode))):
            sample = high[offset] * 256 + low[offset]
            if 0 < sample < 65535:
                alpha[i] = max(1, min(254, alpha[i]))
        image.putalpha(Image.frombytes("L", src.size, bytes(alpha)))
    elif transparency is not None:
        key = transparency if mode == "RGB" else (transparency,)
        upper_key = bytes(value >> 8 for value in key)
        lower_key = bytes(value & 255 for value in key)
        channels = len(key)
        alpha = bytes(
            0 if high[i:i + channels] == upper_key and low[i:i + channels] == lower_key else 255
            for i in range(0, len(high), channels)
        )
        image.putalpha(Image.frombytes("L", src.size, alpha))
    return image


def png_transparency(stream, mode, raw_mode):
    # Text chunks share Pillow's info dictionary with tRNS. Only the tRNS
    # chunk before the first IDAT defines transparency, in original sample units.
    stream.seek(8)
    while header := stream.read(8):
        if len(header) != 8:
            break
        length, kind = struct.unpack(">I4s", header)
        if kind in (b"IDAT", b"IEND"):
            return None
        if kind != b"tRNS":
            stream.seek(length + 4, 1)
            continue
        if mode == "P" and 0 < length <= 256:
            table = stream.read(length)
            if len(table) == length:
                return table if min(table) < 255 else None
        elif mode == "RGB" and length == 6:
            data = stream.read(6)
            if len(data) == 6:
                return struct.unpack(">3H", data)
        elif mode in ("1", "L", "I", "I;16") and length == 2:
            data = stream.read(2)
            if len(data) == 2:
                sample = int.from_bytes(data, "big")
                return sample * {"1": 255, "L;2": 85, "L;4": 17}.get(raw_mode, 1)
        break
    raise ValueError("invalid PNG transparency or chunk header")


def read_image(path, *, single_png=False):
    with path.open("rb") as stream, Image.open(stream) as src:
        if single_png and (src.format != "PNG" or src.is_animated):
            raise ValueError(f"{path.name}: expected a single-frame PNG")
        if src.format != "PNG":
            return src.copy(), "transparency" in src.info
        raw_mode = src.tile[0][3] if src.tile else None
        position = stream.tell()
        transparency = png_transparency(stream, src.mode, raw_mode)
        stream.seek(position)
        if raw_mode in ("I;16B", "LA;16B", "RGB;16B", "RGBA;16B"):
            return read_16bit_png(stream, src, raw_mode, transparency), transparency is not None
        image = src.copy()
        image.info.pop("transparency", None)
        if transparency is not None:
            image.info["transparency"] = transparency
        return image, transparency is not None


def save_png(image, path, *, inputs):
    if path.suffix.lower() != ".png":
        raise ValueError("output must be a PNG")
    destination = Path(os.path.realpath(path))
    try:
        previous = destination.stat()
    except FileNotFoundError:
        previous = None
    if previous is not None:
        for source in inputs:
            if source is not None and os.path.samestat(previous, source.stat()):
                raise ValueError("choose an output separate from the source files")
        if not stat.S_ISREG(previous.st_mode):
            raise ValueError("output must be a regular PNG file")
        # Replacing a file must still honor its write permissions.
        os.close(os.open(destination, os.O_WRONLY))
    # Stage on the same filesystem. A failed encode or write leaves the last
    # complete review intact, including when path is a symlink to that review.
    with TemporaryDirectory(prefix=".pyxel-review-", dir=destination.parent) as directory:
        staged = Path(directory) / "output.png"
        image.save(staged)
        if previous is not None:
            staged.chmod(stat.S_IMODE(previous.st_mode))
        staged.replace(destination)


def read_atlas(args):
    palette = read_palette(args.palette)
    atlas, declared_transparency = read_image(args.source, single_png=True)
    w, h = args.size
    if min(w, h) < 1 or atlas.width % w or atlas.height % h:
        raise ValueError("the atlas must contain whole cells of the specified size")
    # A PNG palette can be reordered by an image editor. Trust indices only when
    # the used entries agree with the project palette.
    rgb_table = atlas.getpalette("RGB") if atlas.mode == "P" else None
    indexed = rgb_table is not None and all(
        i < len(palette) and tuple(rgb_table[3 * i : 3 * i + 3]) == palette[i]
        for _, i in atlas.getcolors()
    )
    if not indexed:
        atlas = atlas.convert("RGBA")
    has_alpha_mask = args.colkey is not None and (
        declared_transparency or atlas.convert("RGBA").getchannel("A").getextrema()[0] < 255
    )
    return atlas, palette, has_alpha_mask


def palette_value(atlas, palette, index, role):
    if index is None:
        return None
    if not 0 <= index < len(palette):
        raise ValueError(f"{role} must be an index in the supplied palette")
    if atlas.mode == "P":
        return index
    rgb = palette[index]
    if palette.count(rgb) > 1:
        raise ValueError(f"duplicate {role} RGB: supply an indexed PNG in project palette order")
    return rgb


def cell_images(atlas, size, ids):
    w, h = size
    cols = atlas.width // w
    count = cols * (atlas.height // h)
    cells = {}
    for i in dict.fromkeys(ids):
        if not 0 <= i < count:
            raise ValueError(f"cell {i} is outside atlas cells 0..{count - 1}")
        x, y = (i % cols) * w, (i // cols) * h
        cells[i] = atlas.crop((x, y, x + w, y + h))
    return cells


def prepare_cells(atlas, size, ids, palette, colkey, has_alpha_mask, outer_ink=None):
    if outer_ink is not None and outer_ink == colkey:
        raise ValueError("--outer-ink must differ from --colkey")
    key = palette_value(atlas, palette, colkey, "colkey")
    ink = palette_value(atlas, palette, outer_ink, "outer ink")
    cells = cell_images(atlas, size, ids)
    colors = set(palette)
    outlines = {}
    valid = True
    for index, source in cells.items():
        cell = source.convert("RGBA")
        partial = 0
        collisions = 0
        outside = set()
        for y in range(cell.height):
            for x in range(cell.width):
                r, g, b, a = cell.getpixel((x, y))
                if 0 < a < 255:
                    if not partial:
                        first_partial = (x, y)
                    partial += 1
                if a and (r, g, b) not in colors:
                    if not outside:
                        first_outside = (x, y)
                        outside_color = f"#{r:02x}{g:02x}{b:02x}"
                    outside.add((r, g, b))
                pixel = source.getpixel((x, y)) if source.mode == "P" else (r, g, b)
                if has_alpha_mask and a == 255 and pixel == key:
                    if not collisions:
                        first_collision = (x, y)
                    collisions += 1
                if not a or pixel == key:
                    cell.putpixel((x, y), (0, 0, 0, 0))
        cells[index] = cell
        if partial or outside:
            print(f"cell {index}: {partial} partially transparent pixels, "
                  f"{len(outside)} visible colors outside palette")
            if partial:
                print(f"  first partially transparent pixel at {first_partial}")
            if outside:
                print(f"  first outside color {outside_color} at {first_outside}")
            valid = False
        if collisions:
            print(f"cell {index}: {collisions} opaque source pixels would disappear with colkey {colkey}, "
                  f"first at {first_collision}")
            valid = False
        if ink is not None:
            outlines[index], closed = inspect_outer_ink(index, source, cell, ink)
            valid = valid and closed
    return cells, valid, outlines


def uneven_steps(edge):
    """Mark locations to inspect, including deliberately pointed tips."""
    candidates = set()
    # Read the two visible profiles along each axis. Runs are half-open.
    for vertical in (False, True):
        profiles = {}
        for x, y in edge:
            along, depth = (y, x) if vertical else (x, y)
            profiles.setdefault(along, []).append(depth)
        for side in (min, max):
            runs = []
            for u, depths in sorted(profiles.items()):
                level = side(depths)
                if runs and runs[-1][1:] == (u, level):
                    start, _, _ = runs.pop()
                else:
                    start = u
                runs.append((start, u + 1, level))
            for i, (left, middle, right) in enumerate(zip(runs, runs[1:], runs[2:])):
                a, b, level = middle
                if left[1] != a or right[0] != b:
                    continue  # Transparent gap between separate shapes.
                if abs(level - left[2]) != 1 or abs(right[2] - level) != 1:
                    continue  # Don't join widely separated edges.
                p, q, r = a - left[0], b - a, right[1] - b
                if left[2] == right[2]:
                    # A one-pixel notch or bump in a flat stretch.
                    flag = q == 1 and min(p, r) >= 2
                else:
                    # Require a longer slope. Two corners and a straight side
                    # (a sleeve, for example) aren't enough to judge the pace.
                    rise = level - left[2]
                    continues = (
                        i > 0 and runs[i - 1][1] == left[0] and left[2] - runs[i - 1][2] == rise
                    ) or (
                        i + 3 < len(runs) and right[1] == runs[i + 3][0]
                        and runs[i + 3][2] - right[2] == rise
                    )
                    # Comparable flanking runs help distinguish a local hitch
                    # from a long side flaring out at either end.
                    flag = (continues and min(p, r) >= 2 and abs(p - r) <= 1
                            and (q > max(p, r) or q < min(p, r))
                            and max(abs(p - q), abs(r - q)) >= 2)
                if flag:
                    for u in range(a, b):
                        candidates.add((level, u) if vertical else (u, level))
    return candidates


def inspect_outer_ink(index, source, cell, ink):
    width, height = cell.size
    # Fill transparent ground from beyond the cell. Enclosed holes stay unmarked.
    mask = Image.new("L", (width + 2, height + 2))
    mask.paste(cell.getchannel("A").point(lambda a: 255 if a else 0), (1, 1))
    ImageDraw.floodfill(mask, (0, 0), 128)
    exterior = mask.load()
    pixels = source if source.mode == "P" else cell.convert("RGB")
    edge = set()
    ink_pixels = set()
    for y in range(height):
        for x in range(width):
            if exterior[x + 1, y + 1] != 255:
                continue
            if pixels.getpixel((x, y)) == ink:
                ink_pixels.add((x, y))
            neighbors = (exterior[x, y + 1], exterior[x + 2, y + 1],
                         exterior[x + 1, y], exterior[x + 1, y + 2])
            if 128 in neighbors:
                edge.add((x, y))

    missing = edge - ink_pixels
    # Look one step inward. A second ink pixel may be a seam, hair or
    # deliberate weight. A diagonal meeting only at a corner is fine.
    weight = set()
    stroke = edge & ink_pixels
    for x, y in stroke:
        for point in ((x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)):
            if point in ink_pixels and point not in edge:
                weight.add(point)
        # A two-pixel-wide solid projection can be exposed on both sides.
        square = {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)}
        if square <= stroke:
            weight.update(square)
    steps = uneven_steps(edge)
    view = Image.new("RGB", cell.size, INK)
    for points, color in ((edge, (176, 176, 176)), (steps, (96, 216, 166)),
                          (weight, (243, 200, 91)), (missing, (245, 123, 139))):
        for point in points:
            view.putpixel(point, color)

    def first(points):
        return min(points, key=lambda p: (p[1], p[0]))

    if not edge:
        print(f"cell {index}: empty silhouette")
    if missing:
        print(f"cell {index}: {len(missing)}/{len(edge)} exterior pixels differ from outline ink; "
              f"first at {first(missing)}")
    for name, points in (("line weight", weight), ("uneven steps", steps)):
        if points:
            print(f"Inspect {name} in cell {index} at {first(points)} ({len(points)} marked)")
    return view, bool(edge) and not missing


def changes(before, after, *, show_stationary=False):
    result = Image.new("RGB", after.size, INK)
    for y in range(after.height):
        for x in range(after.width):
            old, new = before.getpixel((x, y)), after.getpixel((x, y))
            if old == new:
                if show_stationary and new[3]:
                    result.putpixel((x, y), (176, 176, 176))
                continue
            if old[3] == 0:
                color = (96, 216, 166)
            elif new[3] == 0:
                color = (245, 123, 139)
            else:
                color = (243, 200, 91)
            result.putpixel((x, y), color)
    return result


def on_background(cell, bg):
    rgb = bg.copy() if isinstance(bg, Image.Image) else Image.new("RGB", cell.size, bg)
    rgb.paste(cell, mask=cell.getchannel("A"))
    return rgb


def world_changes(before, after, previous_origin, origin):
    # Compare the same world pixels in the window occupied by the current cell.
    aligned = Image.new("RGBA", after.size)
    dx, dy = previous_origin[0] - origin[0], previous_origin[1] - origin[1]
    if abs(dx) < after.width and abs(dy) < after.height:
        aligned.paste(before, (dx, dy))
    return changes(aligned, after, show_stationary=True)


def sprite_sheet(cells, ids, zoom, loop, background, origins, outlines):
    w, h = cells[ids[0]].size
    ink_width = max(28, w * zoom)
    if origins:
        font = ImageFont.load_default()
        ink_width = max(ink_width, max(round(font.getlength(f"{x},{y}")) for x, y in origins))
    pitch = ink_width + 8
    large_row = max(12, h * zoom) + 6
    header = 34 if origins else 18
    row_count = 3 + bool(outlines)
    if background is not None:
        row_count += 1
    if origins:
        row_count += 1
    # Two native rows: dark ink can vanish on the dark one, pale ink on the light one.
    block = header + 8 + 2 * (max(12, h) + 6) + large_row * row_count
    cols = min(8, len(ids))
    page = Image.new("RGB", (68 + cols * pitch, block * ((len(ids) + cols - 1) // cols)), PAPER)
    pen = ImageDraw.Draw(page)
    for n, i in enumerate(ids):
        cell = cells[i]
        prev = cells[ids[n - 1]]
        dark = on_background(cell, INK)
        light = on_background(cell, PAPER)
        native = dark if background is None else on_background(cell, background)
        rows = [("1x", 1, native), ("1x light", 1, light),
                ("Light", zoom, light), ("Dark", zoom, dark)]
        if background is not None:
            rows.append(("In scene", zoom, native))
        if outlines:
            rows.append(("Outline", zoom, outlines[i]))
        rows.append(("Changes", zoom, changes(prev, cell) if n or loop else None))
        if origins:
            world = world_changes(prev, cell, origins[n - 1], origins[n]) if n else None
            rows.append(("World", zoom, world))

        left = 68 + n % cols * pitch
        top = n // cols * block
        if n % cols == 0:
            pen.text((3, top + 2), "Cell", fill=INK)
            if origins:
                pen.text((3, top + 16), "World xy", fill=INK)
        pen.text((left, top + 2), str(i), fill=INK)
        if origins:
            x, y = origins[n]
            pen.text((left, top + 16), f"{x},{y}", fill=INK)
        y = top + header
        for label, scale, rgb in rows:
            if n % cols == 0:
                pen.text((3, y), label, fill=INK)
            if rgb is not None:
                page.paste(rgb.resize((w * scale, h * scale), Image.Resampling.NEAREST), (left, y))
            y += max(12, h * scale) + 6
    return page


def read_layout(path):
    rows = [[int(i) for i in line.split()] for line in path.read_text().splitlines() if line.strip()]
    if not rows or any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("layout needs rectangular rows of space-separated cell numbers")
    return rows


def tile_patch(cells, layout):
    w, h = cells[layout[0][0]].size
    scene = Image.new("RGBA", (len(layout[0]) * w, len(layout) * h))
    for y, row in enumerate(layout):
        for x, i in enumerate(row):
            scene.paste(cells[i], (x * w, y * h))
    return scene


def review_tiles(args, atlas, palette, has_alpha_mask):
    layout = read_layout(args.layout)
    ids = [i for row in layout for i in row]
    for group in args.same_border:
        if len(set(group)) < 2:
            raise ValueError("--same-border needs at least two distinct cell numbers")
        ids.extend(group)
    cells, valid, _ = prepare_cells(atlas, args.size, ids, palette, args.colkey, has_alpha_mask)
    for first, *others in args.same_border:
        for i in others:
            diff = ImageChops.difference(cells[first], cells[i])
            # Only the one-pixel ring is shared; the interior is allowed to vary.
            diff.paste((0, 0, 0, 0), (1, 1, 7, 7))
            box = diff.getbbox(alpha_only=False)
            if box:
                print(f"Border differs between cells {first} and {i} inside pixel bounds {box}.")
                valid = False
    patch = tile_patch(cells, layout)
    panels = [patch]
    if args.reference:
        source, _ = read_image(args.reference)
        ref = source.convert("RGBA")
        if patch.size != ref.size:
            raise ValueError("reference must match the assembled patch at native size")
        # Hidden RGB in a transparent PNG has no effect on a Pyxel blit.
        ref.paste((0, 0, 0, 0), mask=ref.getchannel("A").point(lambda a: 255 if a == 0 else 0))
        difference = ImageChops.difference(patch, ref)
        # RGBA.getbbox() normally considers alpha alone, missing ink and seam changes.
        box = difference.getbbox(alpha_only=False)
        if box:
            x, y = box[:2]
            print(f"Reference differs inside pixel bounds {box}. Inspect the terrain around "
                  f"tile columns {x // 8}..{(box[2] - 1) // 8}, rows {y // 8}..{(box[3] - 1) // 8}.")
            valid = False
        # Show the layout, the reference and the differing pixels side by side.
        mask = Image.new("L", patch.size)
        for band in difference.split():
            mask = ImageChops.lighter(mask, band)
        marks = Image.new("RGBA", patch.size, (*INK, 255))
        marks.paste((245, 123, 139, 255), mask=mask.point(lambda v: 255 if v else 0))
        panels += [ref, marks]
    gap = 4 if len(panels) > 1 else 0
    w, h = patch.width * args.zoom, patch.height * args.zoom
    page = Image.new("RGBA", (len(panels) * w + gap * (len(panels) - 1), h))
    for n, panel in enumerate(panels):
        page.paste(panel.resize((w, h), Image.Resampling.NEAREST), (n * (w + gap), 0))
    return page, valid, len(cells)


def review_sprites(args, atlas, palette, has_alpha_mask):
    w, h = args.size
    ids = args.frames or list(range((atlas.width // w) * (atlas.height // h)))
    cells, valid, outlines = prepare_cells(
        atlas, args.size, ids, palette, args.colkey, has_alpha_mask, args.outer_ink
    )
    background = None
    if args.background:
        source, _ = read_image(args.background)
        bg = source.convert("RGBA")
        if bg.size != (w, h) or bg.getchannel("A").getextrema() != (255, 255):
            raise ValueError("background must be opaque and the size of one cell")
        background = bg.convert("RGB")
    origins = []
    if args.origins is not None:
        if len(args.origins) != len(ids) * 2:
            raise ValueError("--origins needs one integer X Y pair per sampled frame")
        origins = list(zip(args.origins[::2], args.origins[1::2]))
    return sprite_sheet(cells, ids, args.zoom, args.loop, background, origins, outlines), valid, len(cells)


def read_screen(path):
    source, _ = read_image(path, single_png=True)
    frame = source.convert("RGBA")
    if frame.getchannel("A").getextrema() != (255, 255):
        raise ValueError(f"{path.name}: use an opaque game frame")
    return frame.convert("RGB")


def review_scene(args):
    paths = [args.source, *args.compare]
    palette = set(read_palette(args.palette))
    base = read_screen(args.source)
    width, height = base.size
    allowed = Image.new("L", base.size, 0 if args.allow_change else 255)
    for x, y, w, h in args.allow_change:
        if min(x, y) < 0 or min(w, h) < 1 or x + w > width or y + h > height:
            raise ValueError("--allow-change rectangles must fit the native frame")
        allowed.paste(255, (x, y, x + w, y + h))

    size = (width * args.zoom, height * args.zoom)
    pitch = max(100, size[0]) + 8
    row = size[1] + 22
    page = Image.new("RGB", (2 * pitch, row * len(paths)), PAPER)
    pen = ImageDraw.Draw(page)
    valid = True
    for i, path in enumerate(paths):
        frame = read_screen(path) if i else base
        if frame.size != base.size:
            raise ValueError(f"{path.name}: expected the reference frame size {base.size}")
        if any(rgb not in palette for _, rgb in frame.getcolors(width * height)):
            print(f"{path.name}: visible colors outside palette")
            valid = False
        y = i * row
        pen.text((4, y), f"Frame {i}", fill=INK)
        page.paste(frame.resize(size, Image.Resampling.NEAREST), (4, y + 16))
        if i:
            r, g, b = ImageChops.difference(base, frame).split()
            diff = ImageChops.lighter(ImageChops.lighter(r, g), b).point(lambda v: 255 if v else 0)
            outside = ImageChops.subtract(diff, allowed)
            bounds = outside.getbbox()
            print(f"{path.name}: {diff.histogram()[255]} changed pixels from frame 0")
            if bounds:
                print(f"Outside allowed regions: {outside.histogram()[255]} pixels in bounds {bounds}")
                valid = False
            overlay = Image.new("RGB", base.size, INK)
            overlay.paste((96, 216, 166), mask=diff)
            overlay.paste((245, 123, 139), mask=outside)
            overlay = overlay.resize(size, Image.Resampling.NEAREST)
            if args.zoom > 1:
                # Outline allowed regions on the scaled overlay so no native pixel is hidden.
                marker = ImageDraw.Draw(overlay)
                z = args.zoom
                for ax, ay, aw, ah in args.allow_change:
                    marker.rectangle((ax * z - 1, ay * z - 1, (ax + aw) * z, (ay + ah) * z),
                                     outline=(128, 128, 128))
            pen.text((pitch + 4, y), "From frame 0", fill=INK)
            page.paste(overlay, (pitch + 4, y + 16))
    return page, valid, f"{len(paths)} frames"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    for mode in ("sprites", "tiles", "scene"):
        p = modes.add_parser(mode)
        p.add_argument("source", type=Path, help="native-resolution reference PNG")
        p.add_argument("--output", type=Path, required=True, help="review PNG")
        p.add_argument("--palette", type=Path, help="project .pyxpal, up to 256 colors, one RRGGBB per line")
        p.add_argument("--zoom", type=int, default=4 if mode == "sprites" else 1)
        if mode == "scene":
            p.add_argument("--compare", type=Path, nargs="+", required=True, help="opaque frames at the same size")
            p.add_argument("--allow-change", type=int, nargs=4, action="append", default=[],
                           metavar=("X", "Y", "W", "H"), help="region allowed to differ (repeatable)")
            continue
        p.add_argument("--colkey", type=int, help="palette index drawn transparently")
        if mode == "sprites":
            p.add_argument("--size", type=int, nargs=2, required=True, metavar=("W", "H"))
            p.add_argument("--background", type=Path, help="opaque game PNG crop the size of one cell")
            p.add_argument("--outer-ink", type=int, metavar="INDEX",
                           help="check a closed outline against this palette index and mark line weight and steps for review")
            p.add_argument("--frames", nargs="+", type=int, help="cell indices in playback order")
            p.add_argument("--origins", nargs="+", type=int, metavar="PX",
                           help="drawn world origins in pixels: X Y per sampled frame")
            p.add_argument("--loop", action="store_true", help="compare first frame with last")
        else:
            p.set_defaults(size=(8, 8))
            p.add_argument("--same-border", nargs="+", type=int, action="append", default=[],
                           metavar="CELL", help="variants intended to share their outer ring (repeatable)")
            p.add_argument("--reference", type=Path, help="intended native-resolution patch PNG")
            p.add_argument("--layout", type=Path, required=True, help="rows of cell indices")
    args = parser.parse_args()
    try:
        if args.zoom < 1:
            raise ValueError("zoom must be a positive integer")
        inputs = (args.source, args.palette, getattr(args, "layout", None),
                  getattr(args, "background", None), getattr(args, "reference", None),
                  *getattr(args, "compare", []))
        if args.mode == "scene":
            page, valid, summary = review_scene(args)
        else:
            review = review_tiles if args.mode == "tiles" else review_sprites
            page, valid, count = review(args, *read_atlas(args))
            summary = f"{count} distinct cells"
        save_png(page, args.output, inputs=inputs)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    outcome = "Checks passed" if valid else "Issues found"
    if valid and args.mode == "sprites" and args.outer_ink is not None:
        outcome = "Exterior ink matches. Review line weight and steps in the Outline row"
    print(f"{outcome}. Reviewed {summary}. Wrote {args.output}")
    return 0 if valid else 1


if __name__ == "__main__":
    raise SystemExit(main())
