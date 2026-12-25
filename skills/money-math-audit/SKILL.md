---
name: money-math-audit
description: Find and fix code that loses, invents or misprices money, including floating-point amounts, hard-coded "times 100" conversions, currencies with 0 or 3 decimals (JPY, KWD, BHD, OMR), rounding order, and splits or refunds that do not add up. Use this whenever code handles prices, totals, tax, discounts, invoices, refunds, payouts or a payment provider's amount field, when adding a new currency, or when the user reports totals off by a cent, a charge 10 or 100 times too large or small, or books that do not reconcile.
license: Complete terms in LICENSE.txt
---

# Money Math Audit

Money bugs pass tests because tests use round amounts in one currency. They appear later as a one-cent mismatch, or as a charge ten times too small in Kuwait. Check four things: how an amount is **stored**, **converted**, **rounded** and **divided**.

## Workflow

1. **Scan.** The script needs only Python 3.

   ```bash
   python scripts/scan_money.py path/to/src
   ```

   `FIX` is floating-point money. `REVIEW` is correct only for some currencies or values.

2. **Trace one amount end to end**: input, API, database, payment provider, webhook, display. At each step write down its unit (major or minor), type and currency. Most serious bugs are where two steps disagree, and a line scanner cannot see that.

3. **Fix at the boundary.** Parse once on the way in, format once on the way out, and keep a single representation between. Do not scatter rounding calls through the middle.

4. **Test with awkward values**, listed below.

5. **Report existing damage separately.** Changing code does not correct amounts already stored or charged. Tell the user which records could be affected and let them decide. Never rewrite financial records or issue refunds as part of a fix.

## Store

Use integer minor units (`1999`) or a decimal type (`DECIMAL`, `Decimal`, `BigDecimal`). Always store the currency next to the amount, because `1999` alone means nothing.

```js
19.99 * 100        // 1998.9999999999998
(1.005).toFixed(2) // "1.00"
parseFloat("1,234.50") // 1
```

Put the unit in the name, such as `amountMinor`. An unlabelled `amount` is how a value gets multiplied by 100 twice.

## Convert

Not every currency has two decimals.

| Decimals | Examples | 5 units in minor units |
| --- | --- | --- |
| 0 | JPY, KRW | 5 |
| 2 | USD, EUR, AED | 500 |
| 3 | KWD, BHD, OMR, JOD, TND | 5000 |

So `* 100` overcharges a JPY customer 100 times and undercharges a KWD customer 10 times. Look the exponent up by currency.

**Display decimals are not provider decimals.** `Intl.NumberFormat` is right for display and wrong for building a payment request. It reports 0 decimals for HUF and ISK, but Stripe charges take both as two-decimal amounts, so 5 ISK is sent as `500`. Take the exponent from the provider's own currency documentation, check it for each currency the product supports, and keep that table beside the provider integration.

Convert decimal input from its string, never through a float:

```js
function toMinor(input, exponent) {
  const m = /^(\d+)(?:\.(\d+))?$/.exec(input);
  if (!m || (m[2] ?? "").length > exponent) throw new Error(`Invalid amount: ${input}`);
  return BigInt(m[1] + (m[2] ?? "").padEnd(exponent, "0"));
}
```

It rejects `1,234.50` and extra decimals instead of guessing. Normalise separators for the user's locale before calling it.

## Round

- Decide where rounding happens, per line or on the total, and use the same rule everywhere. Three lines of 0.333 give 0.99 rounded per line and 1.00 rounded once. Tax rules may dictate the choice, so ask rather than assume.
- Choose the mode explicitly. Python's `round()` and `Decimal` default to half-even, while most people expect half-up.
- Round once. Never round a value that was already rounded for display.

## Divide

Rounding each share separately loses or creates money: 100 split three ways as 33 + 33 + 33 is 99. Give out the remainder instead.

```js
// Non-negative integers. The shares always add up to total.
function allocate(total, weights) {
  const sum = weights.reduce((a, b) => a + b, 0n);
  if (sum <= 0n) throw new Error("weights must add up to more than zero");
  const shares = weights.map((w) => (total * w) / sum);
  let left = total - shares.reduce((a, b) => a + b, 0n);
  for (let i = 0; left > 0n; i++) if (weights[i] > 0n) { shares[i] += 1n; left -= 1n; }
  return shares;
}
allocate(100n, [1n, 1n, 1n]); // [34n, 33n, 33n]
```

Use it for split payments, order discounts spread over lines, and commission. Store the shares: a partial refund must return what was allocated, not a fresh calculation.

## Values to test

- `0.01`, `1.005`, `19.99`, `1.15` and an amount above one million
- One currency each with 0, 2 and 3 decimals
- A three-way split of 100, and a discount over lines that do not divide evenly
- Partial refunds that together must equal the original charge
- Input written as `1,234.50` and `1.234,50`

Assert that the parts equal the whole. That check catches more than comparing single values.

## Limits

The scanner looks for money-like names on each line. It misses amounts called `value` or `x`, floats that arrive through JSON, and wrong units passed between functions, which is why step 2 matters.
