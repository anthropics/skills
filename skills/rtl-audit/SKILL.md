---
name: rtl-audit
description: Find and fix what breaks when a web or React Native interface is shown right-to-left (Arabic, Hebrew, Persian, Urdu). Covers physical left/right CSS, Tailwind classes, unmirrored icons, mixed-direction text, and phone numbers or codes that display out of order. Use this whenever the user adds Arabic or another RTL language, mentions RTL, bidi, dir="rtl", I18nManager or a mirrored layout, or reports that a layout, icon, number or punctuation mark looks wrong in one of these languages, even if they never say "RTL".
license: Complete terms in LICENSE.txt
---

# RTL Audit

An RTL interface is mirrored, not just translated. Most breakage comes from two separate causes, and they need different fixes:

- **Layout**: code that says "left" when it means "start".
- **Text**: a run of Latin letters or digits inside RTL text, which the browser reorders. No CSS layout change fixes this.

## Workflow

1. **Scan.** The script needs only Python 3.

   ```bash
   python scripts/scan_rtl.py path/to/src
   ```

   Add `--platform native` for a React Native project; without it, only files that import `react-native` are treated as native.

   `FIX` lines have a logical equivalent. `REVIEW` lines need a decision. Use `--json` for large codebases.

2. **Check the root.** Direction belongs in HTML, `<html lang="ar" dir="rtl">`, not in the CSS `direction` property. If `dir` does not follow the active locale, fix that first, because logical properties do nothing without it.

3. **Fix the layout findings.** Replace physical properties with logical ones. This leaves the LTR layout unchanged, so avoid adding parallel `[dir="rtl"]` overrides that must be kept in sync.

4. **Decide each review finding** using the tables below.

5. **Read the templates for mixed-direction text.** The scanner cannot find these. Look for places that show user names, phone numbers, order codes, URLs or prices inside translated sentences.

6. **Verify in the running app** in both directions. Take screenshots with `dir="rtl"` and real translated text, then check that LTR still looks the same.

Report what you changed, what you left alone and why, and which screens you did not look at.

## Layout

| Physical | Logical | Tailwind |
| --- | --- | --- |
| `margin-left` | `margin-inline-start` | `ml-4` to `ms-4` |
| `padding-right` | `padding-inline-end` | `pr-4` to `pe-4` |
| `left: 0` | `inset-inline-start: 0` | `left-0` to `inset-s-0` (`start-0` before 4.2) |
| `text-align: left` | `text-align: start` | `text-left` to `text-start` |
| `border-top-left-radius` | `border-start-start-radius` | `rounded-tl-lg` to `rounded-ss-lg` |

Check the project's Tailwind version supports a logical class before using it. The four-value `margin` and `padding` shorthands are always physical, so `padding: 0 8px 0 16px` has to be split.

Leave centering alone. `left: 50%` with `translateX(-50%)` is already symmetric, and changing only the `left` half pushes the element off centre in RTL.

Keep a physical value when the position really is physical, such as a map marker, a chart axis or a drag coordinate. Mark it with an `rtl-ignore` comment so the next scan stays clean.

## Icons and motion

These are common conventions. Follow the product's design system if it says otherwise.

| Mirror | Do not mirror |
| --- | --- |
| Back, forward, next, previous | Logos and brand marks |
| Breadcrumb and disclosure chevrons | Checkmarks |
| Send, reply | Clocks |
| Icons showing lines of text | Media play, rewind, fast forward |

Swipe gestures, carousels and slide-in panels follow the same rule as back and forward. `translateX` takes a physical distance, so reverse its sign.

## Mixed-direction text

Symptoms: a phone number whose `+` moves to the wrong end, a closing bracket on the wrong side, or a code whose parts swap places.

```html
<!-- Unknown direction: isolate it and let the browser detect -->
<p>مرحبا <bdi>{{ userName }}</bdi></p>

<!-- Always LTR, even in an Arabic sentence -->
<bdi dir="ltr">+971 50 123 4567</bdi>

<!-- Input that may receive either script -->
<input dir="auto">
```

Do not fix these by reversing the string or moving the punctuation. The stored text is correct; only its display needs isolating.

Digits are a locale choice, not a bug: some Arabic locales use 0-9 and others use ٠-٩. Format with `Intl.NumberFormat` and the full locale (`ar-AE`, `ar-EG`), and make sure inputs accept both.

## React Native

- `left`/`right` styles, including `marginLeft` and `textAlign`, are swapped by default in RTL, so the scanner does not report them in native files. `swapLeftAndRightInRTL(false)` turns this off.
- `translateX`, gesture distances and icons are not swapped. Check `I18nManager.isRTL`.
- `allowRTL` and `forceRTL` apply only after the app restarts. A language switch that does not restart will look broken until the next launch. Avoid `forceRTL` in production.
- On iOS, the RTL language must also be listed in the Xcode project's known regions.

## Limits

The scanner matches lines, so it misses styles assembled at runtime and bare `left:` keys in JavaScript objects, which are often coordinates. A clean scan means the common causes are gone. It does not mean the screens are correct, so always do step 6.
