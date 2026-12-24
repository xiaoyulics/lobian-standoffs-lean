# Löbian Standoffs: Lean 4 formalization

Lean 4 code accompanying the preprint

> Xiaoyu Li. *Löbian Standoffs: Bounded Verifier Agents and the Length of Consistency Proofs* (v1). Zenodo, 2026. https://doi.org/10.5281/zenodo.25605082

## Check it

Requires [elan](https://github.com/leanprover/elan). There are no dependencies beyond Lean itself (no Mathlib). From the repository root:

```
lean lean_formalization/Standoffs.lean
```

The version is pinned to Lean 4.32.2 in `lean-toolchain`. The file contains no `sorry` and declares no axioms. It ends with `#print axioms` commands for the main theorems, which report at most `propext`, `Classical.choice` and `Quot.sound`.

## Contents

| Namespace | What is checked |
|---|---|
| `ModalGL` | The 36 two-player matchups on the frame (ℕ, >) at worlds 0 to 15 (`modal_table_verified`); `DIMCID` defects at every world against every opponent valuation (`dimcid_modal_defects_all`); encroachment of modal `EUPOD` at every world m ≥ 1 (`modal_eupod_always_encroaches`) |
| `BoundedTheory` | Standoff exclusivity and trichotomy, the final steps of the Friedman–Pudlák lower bound and of the Löbian barrier, and the `PrudentBot` and `CDEBot` results, over an abstract formal system |
| `MetaGame` | Budget-choice meta-game equilibrium results, strict interior payoff dominance of `PrudentBot`, and the payoff-difference identities behind the replicator analysis |

## Scope

- `BoundedTheory` works with an abstract structure `FormalSystem`. It does not construct arithmetic, a proof calculus or proof lengths, and it does not instantiate the structure.
- Diagonalization, consistency transfer, proof-length overheads and Δ₀-completeness enter as hypotheses or structure fields. So does the conclusion of the parametric bounded Löb theorem (`pblt_concl` in `lobian_barrier_only_consistency`). Lean checks the deductions from these assumptions; the paper argues for the assumptions themselves.
- `modal_table_verified` is a finite computation over worlds 0 to 15, not a proof for all worlds.
- `MetaGame` takes the outcome pattern of the budget game as hypotheses. Convergence of the replicator dynamics is not formalized, only the algebraic identities and payoff inequalities.
