# From the manuscript to Lean

The formalization concerns the 24 December 2026 version of *Learning to Choose with Categories: Theory and an Application to Algorithmic Prominence* by Philippe Jehiel and Aviman Satpathy. The [model](MODEL.md) introduces the notation. The [assumptions](ASSUMPTIONS.md) distinguish the baseline learning experiment from the additional conditions of individual results.

## Reading a claim

Start with [Theorem 4](claims/main.md#theorem-4). The named statement is on physical page 20, lines 793–809 of the TeX source. Its two subsidiary records separate uniqueness from global stability. The [Lean declaration](../CQL/Dynamics/CorrectiveFeedback.lean#L86) states both conclusions. Follow the definition of [the covariance condition](../CQL/Dynamics/CorrectiveAssessment.lean#L29) to check where it must hold. The conclusion concerns the joint differential equation. To deduce almost-sure convergence of the random learning process, consult [Theorem D.2](claims/d.md#theorem-d2) and its [sampling assumptions](ASSUMPTIONS.md#baseline-experiment).

This example illustrates a general practice. A correspondence can require several Lean declarations. Conversely, one declaration can discharge several obligations. A declaration's type specifies its hypotheses, variables and conclusion. Its proof can use different intermediate arguments from the paper. A specialist assessing the match should check the domains, order of quantifiers, exceptional cases and order of limits before comparing proof techniques.

## Scope of the index

The [index](THEOREMS.md) follows the manuscript’s numbering. The named statements consist of 16 theorems, 41 propositions, 24 lemmas, 14 corollaries, two definitions, two assumptions and one remark. The record counts below describe the editorial subdivision of the manuscript.

| Material | Groups | Records including subdivisions |
| --- | ---: | ---: |
| Named statements | 100 | 595 |
| Supporting material, including examples, context and proof steps | 219 | 223 |
| Total | 319 | 818 |

The [claim table](../verification/claims.tsv) identifies each record by `id` and its group by `parent`. A group begins with the row for which these fields coincide. The `scope` field summarizes the recorded conclusion. The `lean` field gives the cited names, separated by spaces. The [declaration table](../verification/declarations.tsv) gives each name’s kind, source location and reported axioms. The 4,660 associations refer to 2,564 distinct declarations in 894 files. Some names identify structures, definitions or fields.

The status `VERIFIED` records an assessment in the source register. The publication copy preserves every identifier and set of associated Lean names. It omits the private review history, annotates the named entries with printed titles and replaces internal navigation with links to the present source. For `Extra.D.near` it omits an obsolete file locator in the description. The [index generator](../scripts/catalogue.py) checks the structure, ranges, counts and source locations. The [declaration checker](../scripts/check_axioms.py) checks the digest of all associations and compiles a client for every cited name.

## Mathematical organization

1. **Represent the experiment.** Distinguish the physical menu, its class image and the reduced tree. Identify the frequency and reward sums needed to write harmonic learning as a joint system.
2. **Analyze deterministic behavior.** Establish the equilibrium conditions and compare the normalized and joint dynamics. Some results require restrictions on co-occurrence, singleton mass or payoff variation. The [cycling example](claims/e.md#theorem-e1) illustrates the limits of an equilibrium calculation alone.
3. **Connect discrete learning to the dynamics.** Use the sampling and moment assumptions to establish persistent observation and finite-window tracking. Selection, exclusion and periodic limit results require additional arguments.
4. **Apply the results.** Analyze welfare and prominence under their stated information and market assumptions. Keep the long-run limit at fixed sensitivity separate from limits across sensitivities.

The primary import [`CQL`](../CQL.lean) supplies all declarations cited by the register. The auxiliary import [`CQLConditional`](../CQLConditional.lean) contains implications with additional mathematical inputs as hypotheses. A proof of an application in this model establishes only the generality of its stated type. For example, a specialized argument for stability does not establish a general linearization theorem.

## Authorship and review

Aviman Satpathy is the author of the formalization. Philippe Jehiel and Aviman Satpathy are the authors of the manuscript. AI assistants contributed to the Lean code, proof search, statement comparisons, adversarial checks, test programs and documentation. Separate AI-assisted readings and review decisions informed the correspondence register. These are project checks and carry no claim of independent human peer review.

The [verification record](../verification/README.md) reports which tests can be rerun. Lean’s acceptance of a proof is evidence for its formal type. Deciding whether that type expresses the intended economic statement still requires reading both sources. The [limitations](LIMITATIONS.md) describe known diagnostic failures and exclusions.

## Edition identifiers

The 150-page PDF is identified by its content. Its cover reads 9 December, while the supplied snapshot is dated 24 December 2026. TeX ranges are inclusive, and PDF page numbers count physical pages from one. A dash in `proof_lines` indicates that the register supplies no separate proof range. The manuscript files are outside this repository.

| Artifact | SHA-256 |
| --- | --- |
| PDF | `b2773fe26ebd2d44ea07c905086af49d751004ac15e338b72045c32c5f2f9afd` |
| Main TeX file | `a0a2786345df64d71d97071a9e3a0c111cf7654a22f92a175d760107cf19284e` |
| Complete TeX archive | `c29c34a0d0425fead318ee408e606a37b7e22d91903a6d7c3fd36e572007ae84` |

Some Lean comments retain locators from earlier drafts. For this edition use the [theorem index](THEOREMS.md) and its links to the unchanged Lean files.
