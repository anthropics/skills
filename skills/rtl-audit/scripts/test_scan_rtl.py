"""Run with: python -m unittest test_scan_rtl (from this directory)."""

import unittest

from scan_rtl import scan_text


def levels(text, ext, platform="auto"):
    return [(line, level) for line, level, _, _ in scan_text(text, ext, platform)]


def advice(text, ext):
    return [a for _, _, _, a in scan_text(text, ext)]


class ScanTest(unittest.TestCase):
    def test_physical_css(self):
        cases = {
            ".a { margin-left: 4px }": "use margin-inline-start",
            ".a { border-right-color: red }": "use border-inline-end-color",
            ".a { border-top-left-radius: 4px }": "use border-start-start-radius",
            ".a { right: 0 }": "use inset-inline-end",
            ".a { float: left }": "use float: inline-start",
            ".a { text-align: right }": "use text-align: end",
        }
        for css, want in cases.items():
            self.assertEqual(advice(css, ".css"), [want], css)

    def test_clean_css(self):
        css = """.a { margin-inline-start: 4px; inset-inline-end: 0; text-align: start;
          padding: 1px 2px 3px 2px; transform: translateX(0) }
        /* margin-left: 4px */
        [dir="rtl"] .b { margin-left: 4px }
        .c { &:dir(rtl) { left: 0 } }
        .d { left: 0 } /* rtl-ignore */"""
        self.assertEqual(scan_text(css, ".css"), [])

    def test_rule_after_directional_block_is_scanned(self):
        self.assertEqual(levels('[dir="rtl"] .a { left: 0 }\n.b { left: 0 }', ".css"), [(2, "FIX")])

    def test_uneven_shorthand(self):
        self.assertEqual(levels(".a { padding: 0 4px 0 8px }", ".css"), [(1, "FIX")])

    def test_tailwind(self):
        self.assertEqual(advice('<a className="md:-ml-4 text-left" />', ".tsx"),
                         ["use md:-ms-4", "use text-start"])
        self.assertEqual(advice('<a className="left-0" />', ".tsx"),
                         ["use inset-s-0 (start-*/end-* before Tailwind 4.2)"])
        self.assertEqual(scan_text('<a className="ms-4 rtl:mr-2 copyright html-left" />', ".tsx"), [])

    def test_react_native_swaps_left_and_right(self):
        body = "const s = { marginLeft: 4 }"
        self.assertEqual(levels(body, ".tsx"), [(1, "FIX")])
        self.assertEqual(levels("import { View } from 'react-native'\n" + body, ".tsx"), [])

    def test_centering_is_left_alone(self):
        self.assertEqual(scan_text('<a className="left-1/2 -translate-x-1/2" />', ".tsx"), [])
        self.assertEqual(levels(".a { left: 50% }", ".css"), [])

    def test_icons(self):
        self.assertEqual(levels("<ChevronRight />", ".tsx"), [(1, "REVIEW")])
        self.assertEqual(levels('<ChevronRight className="rtl:rotate-180" />', ".tsx"), [])

    def test_html_line_numbers(self):
        html = '<html lang="ar">\n<style>\n.a { left: 0 }\n</style>\n<p style="margin-left: 1px">'
        self.assertEqual(levels(html, ".html"), [(1, "REVIEW"), (3, "FIX"), (5, "FIX")])


if __name__ == "__main__":
    unittest.main()
