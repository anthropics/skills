import unittest

from pptx import Presentation
from pptx.chart.data import BubbleChartData, CategoryChartData, XyChartData
from pptx.enum.chart import XL_CHART_TYPE
from pptx.util import Inches

from skills.pptx.scripts.slide_text import _chart


def make_chart(kind, data):
    deck = Presentation()
    slide = deck.slides.add_slide(deck.slide_layouts[6])
    return slide.shapes.add_chart(kind, 0, 0, Inches(6), Inches(4), data).chart


class ChartTextTest(unittest.TestCase):
    def test_scatter_keeps_each_series_coordinates(self):
        data = XyChartData()
        first = data.add_series("A | B")
        first.add_data_point(10, 21)
        second = data.add_series("C")
        second.add_data_point(5, 28)
        second.add_data_point(18, 33)

        lines = _chart(make_chart(XL_CHART_TYPE.XY_SCATTER, data))
        self.assertEqual(lines[2], "| Series | X | Y |")
        self.assertEqual(
            lines[4:], [r"| A \| B | 10 | 21 |", "| C | 5 | 28 |", "| C | 18 | 33 |"],
        )

    def test_bubble_does_not_shift_sizes_across_a_missing_value(self):
        data = BubbleChartData()
        series = data.add_series("Samples")
        series.add_data_point(1, 10, 4)
        series.add_data_point(2, 20, 5)
        series.add_data_point(3, 30, 6)
        chart = make_chart(XL_CHART_TYPE.BUBBLE, data)
        point = chart.series[0]._element.xpath("./c:yVal//c:pt[@idx='1']")[0]
        point.getparent().remove(point)

        lines = _chart(chart)
        self.assertEqual(lines[2], "| Series | X | Y | Size |")
        self.assertEqual(
            lines[4:],
            ["| Samples | 1 | 10 | 4 |", "| Samples | 2 |  | 5 |", "| Samples | 3 | 30 | 6 |"],
        )

    def test_missing_point_data_uses_the_unreadable_chart_message(self):
        data = XyChartData()
        data.add_series("Empty").add_data_point(1, 2)
        chart = make_chart(XL_CHART_TYPE.XY_SCATTER, data)
        for cache in chart.series[0]._element.xpath(".//c:numCache"):
            cache.getparent().remove(cache)

        self.assertIn("chart data not readable", _chart(chart)[1])

    def test_category_chart_keeps_category_rows(self):
        data = CategoryChartData()
        data.categories = ["Q1", "Q2"]
        data.add_series("Sales", [11, 33])
        lines = _chart(make_chart(XL_CHART_TYPE.COLUMN_CLUSTERED, data))
        self.assertEqual(lines[2], "| Category | Sales |")
        self.assertEqual(lines[4:], ["| Q1 | 11.0 |", "| Q2 | 33.0 |"])
