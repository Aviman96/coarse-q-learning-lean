# Contributing

For a question about the correspondence, give the manuscript edition, statement number or [record identifier](docs/THEOREMS.md), and the Lean declaration. A short example showing the suspected mismatch is particularly useful. For a build problem, include the Git revision, versions of Lean and Lake, the command and the first diagnostic. Omit credentials, local paths and unpublished manuscript material.

## Changes to documentation

Edit the source Markdown directly except for `docs/THEOREMS.md` and `docs/claims/`. To regenerate those pages from the [two tables](verification/README.md), use `python3 -IB scripts/catalogue.py --write`. Run `./scripts/verify.sh --static` before submitting a change.

## Changes to Lean

Use a new branch. Identify the affected hypotheses and conclusions, including any change in quantifier order, boundary cases or import requirements. Add a small user-level Lean example where practical. Run the [strict build and full checks](docs/REPRODUCIBILITY.md). For exploratory edits to a frozen input, use the direct Lake commands in that guide. The reference checks will deliberately report the difference.

Source hashes, expected output and the claim map describe a particular verified version. A revision of any of them needs a new review and a documented reproduction. Preserve the previous tag and its evidence. Keep the upstream notices on third-party files.
