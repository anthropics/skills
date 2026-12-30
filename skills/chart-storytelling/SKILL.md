---
name: chart-storytelling
description: >-
  Use when you need to calculate the relevant values, create a labeled static
  chart, and compare it with the source data.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: reasoning
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-chart-storytelling"
  source_revision: "clarity-20261121"
---
# Tell a story with a chart

Use when a chart can clarify a comparison, trend, distribution, or relationship in supplied data.

1. Read the rows or cells and identify the question the chart should answer.
2. Calculate the needed values. Keep units, time period, denominator, and treatment of missing data explicit.
3. Choose a line for ordered time, bars for category comparison, or a scatter plot for paired numeric values.
4. Label the axes and the comparison that matters. Keep an observed pattern separate from a causal explanation.
5. Save the chart in the requested format, inspect the rendering when available, and compare plotted values with source rows or totals.

Deliver the chart with a source note and a short explanation. Include a small data table or text alternative when useful.

Example: show monthly enrollment as a line and mark missing months as gaps; a line interpolated across them would imply values you do not have.

If rendering fails, repair the chart source or use an available renderer. If no renderer works, provide the underlying values and clearly identify any unrendered source.

Workflow reference: [Data Scrollytelling](https://github.com/microsoft/cat-agent-skills/blob/189409b5be6caf7c83bfaac1857044e72b053dbe/submissions/scrollytelling-data/SKILL.md) ([MIT](https://github.com/microsoft/cat-agent-skills/blob/189409b5be6caf7c83bfaac1857044e72b053dbe/LICENSE)); adapted for BLACKICE.

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
