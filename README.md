# Formal Proofs for Erdős Problem 781 (Palomar-ready Lean 4)

Standalone, sorry-free Lean 4 (`module` system) formalization for
[Erdős Problem 781](https://www.erdosproblems.com/781), structured as a Palomar
Challenge/Solution pair depending only on canonical Mathlib (`v4.36.0`), with
definitions copied verbatim from `FormalConjectures/ErdosProblems/781.lean`
(`e1528c85e79cbeb98f16943eeef9079c068c79e7`).

## Entries

1. **Brown–Erdős–Freedman bounds (`Erdos781.erdos_781.variants.brown_erdos_freedman`)**:
   - Challenge: `Erdos781Proofs/BEF/Challenge.lean`
   - Solution: `Erdos781Proofs/BEF/Solution.lean`
   - Comparator config: `Erdos781Proofs/BEF/comparator.json`
   - Metadata: `Erdos781Proofs/BEF/formalization.yaml`
   - Statement:
     `∀ (k : ℕ), 1 ≤ k → k ^ 2 - k + 1 ≤ Erdos781.f k ∧ (Erdos781.f k : ℚ) ≤ (k ^ 3 - 4 * k + 9) / 3`
     (Brown–Erdős–Freedman, 1990).

## Build & Verify

```bash
lake exe cache get
lake --wfail build
```

All proved theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0
