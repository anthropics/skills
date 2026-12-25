"""Run with: python -m unittest test_scan_money (from this directory)."""

import unittest

from scan_money import scan_text


class ScanTest(unittest.TestCase):
    def check(self, level, ext, *lines):
        for line in lines:
            self.assertEqual([f[1] for f in scan_text(line, ext)], [level] if level else [], line)

    def test_fix(self):
        self.check("FIX", ".sql", "unit_price DOUBLE PRECISION NOT NULL,", "TOTAL FLOAT")
        self.check("FIX", ".prisma", "price Float")
        self.check("FIX", ".py", "price: float", "amount = float(raw)", "total = models.FloatField()")
        self.check("FIX", ".ts", "const unitPrice = parseFloat(input)",
                   "const customerUnitPrices = parseFloat(input)")
        self.check("FIX", ".go", "TotalAmount float64")
        self.check("FIX", ".java", "private double price;")

    def test_review(self):
        self.check("REVIEW", ".ts", "charge(Math.round(amount * 100))", "const vat = subtotal * 5 / 100",
                   "label = totalPrice.toFixed(2)", "f(price/100)", "(net + tax)/100",
                   "x = price.value * 100")

    def test_clean(self):
        self.check(None, ".ts", "const width = parseFloat(x)", "opacity: value / 100",
                   "const totalCount = parseFloat(x)", "const costume = parseFloat(x)",
                   "price * 1000", "// price * 100", "price * 100 // money-ignore",
                   "const priceMinor = 1999", "get(`/invoices/100`)",
                   "min: parseFloat(price?.min_quantity)")
        self.check(None, ".sql", "price DECIMAL(19, 4)", "amount_minor BIGINT")
        self.check(None, ".py", "price: Decimal")

    def test_line_numbers_survive_comments(self):
        self.assertEqual(scan_text("/* price\n * 100 */\nx = price * 100", ".ts")[0][0], 3)


if __name__ == "__main__":
    unittest.main()
