# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-460923`
- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Original Source**: [https://mathoverflow.net/questions/460923](https://mathoverflow.net/questions/460923) (Direct 2x2 parabolic shear counterexample in SL_2(R)/SO(2))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_460923.lean`](lean/OMAStatements/S_mo_460923.lean)
- **Statement Author**: `lefttosolve2/open-math-agents benchmark` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_460923.main`
- **Verified Resolution**: `OMA.disproof : ¬ (type_of% @OMA.S_mo_460923.main)` (`disproof`)
- **Proof SHA-256**: `f3c2c7c70efa01be021ec84f9f292a06abb7d343dbd545d3147b1f7a057ed895`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_460923.lean`)

```lean
theorem main : ∀ (n : ℕ) (A M : Mat n), A.det = 1 → InSymmetricSpace M →
    distance 1 (A * 1 * A.transpose) ≤ distance M (A * M * A.transpose) := by sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to OMA.S_mo_460923.main.
- **Proof Technique Summary**: Explicit 2x2 shear and diagonal matrix diag(6/5, 5/6) comparison (105 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-460923.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_460923.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
