---
name: fp-decompose-first-principles
description: >-
  Use when you need to rebuild an explanation or solution from components,
  mechanisms, definitions, observations, and actual constraints; question
  inherited assumptions without discarding valid empirical knowledge.
license: Apache-2.0
metadata:
  version: "3.0.28"
  category: first-principles
  source_repo: https://github.com/MoonlightClarity/BLACKICE
  blackice_version: "3.0.28"
  blackice_commit: "c60a27feb4d1058a04bd9f6910d5212311bd233f"
  source_id: "library-fp-decompose-first-principles"
  source_revision: "first-principles-20261127"
---
# Decompose from First Principles

Replace an opaque conclusion with a small model whose parts and relationships can be checked. Use this when convention, analogy, an existing implementation, or a product label is carrying too much of the argument.

## Primitives

- Definitions fix meanings; observations describe cases; mechanisms connect changes; assumptions fill gaps.
- A constraint is a limit on feasible behavior. A current design choice is not automatically a constraint.
- Decomposition must preserve the interactions needed to reconstruct the whole.

## Procedure

1. Name the requested result and the claim that currently limits it. Write the claim precisely enough that a counterexample could matter.
2. Separate definitions, measured facts, established domain knowledge, design choices, and assumptions. Do not call an unsupported premise a first principle.
3. Identify the smallest components and interactions that determine the result. Select a representation that exposes those interactions: equations for quantities, graphs for dependence, state transitions for behavior, or geometry for spatial constraints.
4. Reconstruct the conclusion from those components. Give every important connection a mechanism or evidence source. Leave unexplained links visible.
5. Vary a design choice while holding actual constraints fixed. Derive an alternative and check whether it preserves the requested behavior.
6. Test the reconstructed model on one known case and one boundary case. Use discrepancies to revise the decomposition, then execute the next useful comparison or implementation step.

## Worked example

Suppose an application is said to require a particular inference backend because its model is available in that backend's file format. Decompose the requirement into model architecture, tensor values, tokenizer, image preprocessing, generation rules, memory, and executable kernels.

The file format is a representation choice. Correctly computing the architecture with available memory is a real requirement. An alternative backend is feasible only if it can represent those tensors and execute the required operations, including image handling. Matching the parameter count alone proves little. The next useful test is a small fixed input with comparable intermediate or final outputs across implementations. Conversion success is an intermediate observation, not equivalent behavior.

## Check and output

Produce the primitive facts, relationship model, derived conclusion, and one actionable test or alternative. Check that recombining the parts explains the original behavior and that each alleged hard limit has a stated basis.

## Failure boundary

First-principles reasoning does not mean rejecting accumulated empirical knowledge or reinventing every lower layer. Stop decomposing when another layer cannot change the decision. Do not replace a measured constraint with a more appealing assumption merely because the assumption produces a simpler story.

## Reference

- NASA, logical decomposition and design solutions: https://www.nasa.gov/reference/4-0-system-design-processes/

---

*Originated in [BLACKICE](https://github.com/MoonlightClarity/BLACKICE) v3.0.28 (`c60a27feb4d1`, Apache-2.0).*
