# XLSX output eval

Generate the synthetic inputs outside the checked-in skill, then grade an edited
workbook. Run from the repository root with Python, openpyxl, and LibreOffice
(`soffice` on PATH; same dependencies as the skill). Use only the synthetic
inputs and outputs of this eval.

```sh
work=$(mktemp -d)
python skills/xlsx/evals/grade_workbook.py generate "$work"
# Use the case 1 prompt with "$work/evals/files/orders.xlsx" and save the result.
python skills/xlsx/evals/grade_workbook.py grade 1 "$work/result.xlsx" > "$work/grading.json"
python -m unittest discover -s skills/xlsx/evals
```

Paths in `evals.json` are relative to the generation workspace; the runtime
skill stays where it is. The grader emits Skill Creator's expectation records
and exits 1 on any failure. It checks the requested formula and header, compares
sheet order and untouched cell values/formulas, and uses headless Calc
conversion to recalculate scratch copies before and after changing one input.
It does not grade formatting.

Use case 1 to choose a candidate wording change. Then freeze that wording and
run cases 2–3 with both the original and candidate skill bodies, using the same
model, tools, and prompts in fresh sessions. Report per-case outcomes (including
tool errors and ties); don't tune on those two cases and then report them as
held out. The unit tests use simulated recalculation to verify that the grader
rejects incorrect outputs and exercise real conversion when LibreOffice is
installed. No model comparison is reported here.

References: [issue #2277](https://github.com/anthropics/skills/issues/2277),
[SkillOpt](https://arxiv.org/abs/2605.23904), and
[SpreadsheetBench](https://arxiv.org/abs/2406.14991).
