/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Inaccessible-Aleph.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Solution: Erdős Problem 781, Brown–Erdős–Freedman bounds

Lean 4 proof of `Erdos781.erdos_781.variants.brown_erdos_freedman`:
for all `k ≥ 1`, `k ^ 2 - k + 1 ≤ f k` and `(f k : ℚ) ≤ (k ^ 3 - 4 * k + 9) / 3`.

## Proof Architecture

1. **Upper bound** (via LeSaulnier–Robertson 2005 strengthened induction, implying [BEF90]):
   - By `Fin.rev` reversal on both indices and values, a monochromatic `k`-term descending wave in
     `Fin n` is equivalent to a monochromatic `k`-term ascending wave in `Fin n` for the reversed
     coloring.
   - Define `waveGapBound k` (`D 0 = 1`, `D (k + 1) = D k + k`, closed form `2 * D k + k = k^2 + 2`)
     and `waveLenBound k` (`M 0 = 0`, `M (k + 1) = M k + D (k + 1)`, closed form
     `6 * M k = k^3 + 5 * k`).
   - By induction on `k ≥ 1`, every 2-coloring of `Fin (M k)` admits a monochromatic `k`-term
     ascending wave whose consecutive gaps are at most `D k`.
   - Hence `f k ≤ M k = (k^3 + 5 * k) / 6 ≤ (k^3 - 4 * k + 9) / 3` for all `k ≥ 1`, and in
     particular the defining feasible set of `f k` is nonempty.

2. **Lower bound** ([BEF90] Theorem 4):
   - Partition `Fin (k^2 - k)` into alternating monochromatic blocks of strictly decreasing paired
     lengths `k - 1, k - 1, k - 2, k - 2, ..., 1, 1`, with closed-form pair boundaries
     `blockStart k r = r * (2 * k - 1 - r)`.
   - Any two same-color elements in pair `r` have gap `≤ k - 2 - r`, whereas any same-color jump
     out of pair `r` to a later pair `s > r` has gap `≥ k - 1 - r`.
   - Antitonicity of consecutive gaps in a descending wave prevents leaving pair `r` once two
     terms share pair `r`. Counting the strict prefix before the final pair `r_last` (`≤ r_last`
     terms) and the suffix inside the single block of length `k - 1 - r_last` yields `k ≤ k - 1`,
     a contradiction.
-/

@[expose] public section

namespace Erdos781

/-- A $k$-term *descending wave* is a sequence $x_1<\cdots <x_k$ such that, for $1<j<k$,
$x_j \geq \frac{x_{j+1}+x_{j-1}}{2}$. -/
def IsDescendingWave {k : ℕ} (x : Fin k → ℕ) : Prop :=
  StrictMono x ∧
    ∀ i j l : Fin k, (i : ℕ) + 1 = j → (j : ℕ) + 1 = l → x i + x l ≤ 2 * x j

/-- `f k` is the minimal `n` such that any $2$-colouring of $\{1,\ldots,n\}$ (identified with
`Fin n`) contains a monochromatic $k$-term descending wave. -/
noncomputable def f (k : ℕ) : ℕ :=
  sInf {n | ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n,
    IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ}

/-! ### Part 1: Upper bound via strengthened ascending-wave induction -/

/-- A `k`-term *ascending wave* is a strictly increasing sequence `w : Fin k → ℕ` with
non-decreasing consecutive gaps (`2 * w j ≤ w i + w l`). -/
private def IsAscendingWave {k : ℕ} (w : Fin k → ℕ) : Prop :=
  StrictMono w ∧
    ∀ i j l : Fin k, (i : ℕ) + 1 = j → (j : ℕ) + 1 = l → 2 * w j ≤ w i + w l

/-- Recursive upper bound on the consecutive gaps of the monochromatic `k`-term ascending wave
produced by the strengthened induction: `D 0 = 1`, `D (k + 1) = D k + k`. -/
private def waveGapBound : ℕ → ℕ
  | 0 => 1
  | k + 1 => waveGapBound k + k

/-- Recursive upper bound on the interval length guaranteeing a monochromatic `k`-term ascending
wave with bounded consecutive gaps: `M 0 = 0`, `M (k + 1) = M k + D (k + 1)`. -/
private def waveLenBound : ℕ → ℕ
  | 0 => 0
  | k + 1 => waveLenBound k + waveGapBound (k + 1)

/--
`waveGapBound k` is always at least `1`.

- **Intuition**: `D 0 = 1` and each step adds a nonnegative natural number `k`.
- **Necessity of hypotheses**: holds unconditionally for all `k : ℕ`.
-/
private lemma waveGapBound_pos (k : ℕ) : 1 ≤ waveGapBound k := by
  induction k with
  | zero => simp [waveGapBound]
  | succ k ih =>
    simp only [waveGapBound]
    omega

/--
Closed-form identity `2 * waveGapBound k + k = k ^ 2 + 2` (avoiding `Nat.sub`).

- **Intuition**: `waveGapBound k = 1 + k * (k - 1) / 2` sums the triangular progression `0 + 1 + ⋯
  + (k - 1)` on top of the base value `1`.
- **Necessity of hypotheses**: holds for all `k : ℕ` without restriction because the identity is
  stated purely with addition.
-/
private lemma two_mul_waveGapBound_add (k : ℕ) : 2 * waveGapBound k + k = k ^ 2 + 2 := by
  induction k with
  | zero => simp [waveGapBound]
  | succ k ih =>
    simp only [waveGapBound]
    calc
      2 * (waveGapBound k + k) + (k + 1) = (2 * waveGapBound k + k) + 2 * k + 1 := by ring
      _ = k ^ 2 + 2 + 2 * k + 1 := by rw [ih]
      _ = (k + 1) ^ 2 + 2 := by ring

/--
Closed-form identity `6 * waveLenBound k = k ^ 3 + 5 * k`.

- **Intuition**: summing `D j = 1 + j * (j - 1) / 2` over `j = 1, ..., k` gives
  `k + (k + 1) * k * (k - 1) / 6 = (k ^ 3 + 5 * k) / 6`.
- **Necessity of hypotheses**: holds for all `k : ℕ`.
-/
private lemma six_mul_waveLenBound (k : ℕ) : 6 * waveLenBound k = k ^ 3 + 5 * k := by
  induction k with
  | zero => simp [waveLenBound]
  | succ k ih =>
    have hd := two_mul_waveGapBound_add (k + 1)
    simp only [waveLenBound]
    have h : 6 * (waveLenBound k + waveGapBound (k + 1)) + 3 * (k + 1) =
        ((k + 1) ^ 3 + 5 * (k + 1)) + 3 * (k + 1) := by
      calc
        6 * (waveLenBound k + waveGapBound (k + 1)) + 3 * (k + 1)
            = 6 * waveLenBound k + 3 * (2 * waveGapBound (k + 1) + (k + 1)) := by ring
        _ = (k ^ 3 + 5 * k) + 3 * ((k + 1) ^ 2 + 2) := by rw [ih, hd]
        _ = ((k + 1) ^ 3 + 5 * (k + 1)) + 3 * (k + 1) := by ring
    omega

/--
Reversing both indices and values turns an ascending wave in `Fin n` into a descending wave in
`Fin n`.

- **Intuition**: under `x ↦ n - 1 - x`, the order reverses and the gap sequence is reversed, so
  non-decreasing gaps become non-increasing gaps.
- **Necessity of hypotheses**:
  - Without `IsAscendingWave (fun i ↦ (w i : ℕ))`, e.g. `w = ![0, 2, 3]` in `Fin 4` is not an
    ascending wave (`2 * 2 > 0 + 3`) and its reversal `![0, 1, 3]` is not a descending wave
    (`0 + 3 > 2 * 1`).
-/
private lemma isDescendingWave_rev {k n : ℕ} {w : Fin k → Fin n}
    (hw : IsAscendingWave (fun i ↦ (w i : ℕ))) :
    IsDescendingWave (fun i ↦ ((w i.rev).rev : ℕ)) := by
  constructor
  · intro i j hij
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have hwlt : (w j.rev : ℕ) < (w i.rev : ℕ) := hw.1 hrev
    have hi := (w i.rev).isLt
    have hj := (w j.rev).isLt
    simp only [Fin.val_rev]
    omega
  · intro i j l hij hjl
    have h1 : (l.rev : ℕ) + 1 = (j.rev : ℕ) := by
      have hi := i.isLt
      have hj := j.isLt
      have hl := l.isLt
      simp only [Fin.val_rev]
      omega
    have h2 : (j.rev : ℕ) + 1 = (i.rev : ℕ) := by
      have hi := i.isLt
      have hj := j.isLt
      simp only [Fin.val_rev]
      omega
    have hgap := hw.2 l.rev j.rev i.rev h1 h2
    dsimp only at hgap
    have hi := (w i.rev).isLt
    have hj := (w j.rev).isLt
    have hl := (w l.rev).isLt
    simp only [Fin.val_rev]
    omega

/--
Inductive extension step for bounded-gap monochromatic ascending waves: from a monochromatic
`k`-term ascending wave in `Fin (waveLenBound k)` with consecutive gaps `≤ waveGapBound k`, any
2-coloring of `Fin (waveLenBound (k + 1))` contains a monochromatic `(k + 1)`-term ascending wave
with consecutive gaps `≤ waveGapBound (k + 1)`.

- **Intuition**: inspect the `k + 1` consecutive integers starting at `w_{k-1} + D k`, all of which
  fit inside `Fin (M (k + 1))` since `w_{k-1} ≤ M k - 1` and `D (k + 1) = D k + k`. Either one
  shares the color of `w` (extending `w` with gap in `[D k, D (k + 1)]`), or all `k + 1` have the
  opposite color (forming a `(k + 1)`-term arithmetic progression of step `1 ≤ D (k + 1)`).
- **Necessity of hypotheses**:
  - Without `1 ≤ k`, `w` has no last element `w_{k-1}` to anchor the probe interval.
  - Without the gap bound `≤ waveGapBound k`, a `k`-wave could have last gap `> D k`, so an element
    at distance `D k` from `w_{k-1}` would not preserve non-decreasing gaps.
-/
private lemma exists_mono_ascendingWave_step {k : ℕ} (hk : 1 ≤ k)
    (c : Fin (waveLenBound (k + 1)) → Fin 2)
    (w : Fin k → Fin (waveLenBound k)) (γ : Fin 2)
    (hw : IsAscendingWave (fun i ↦ (w i : ℕ)))
    (hcw : ∀ i, c (Fin.castLE (Nat.le_add_right _ _) (w i)) = γ)
    (hgap : ∀ i j : Fin k, (i : ℕ) + 1 = j → (w j : ℕ) ≤ (w i : ℕ) + waveGapBound k) :
    ∃ (w' : Fin (k + 1) → Fin (waveLenBound (k + 1))) (γ' : Fin 2),
      IsAscendingWave (fun i ↦ (w' i : ℕ)) ∧ (∀ i, c (w' i) = γ') ∧
        ∀ i j : Fin (k + 1), (i : ℕ) + 1 = j → (w' j : ℕ) ≤ (w' i : ℕ) + waveGapBound (k + 1) := by
  let last : Fin k := ⟨k - 1, by omega⟩
  let start : ℕ := (w last : ℕ) + waveGapBound k
  have hbound : ∀ t : Fin (k + 1), start + t.1 < waveLenBound (k + 1) := by
    intro t
    have hlast : (w last : ℕ) < waveLenBound k := (w last).isLt
    have ht : t.1 ≤ k := Nat.le_of_lt_succ t.isLt
    simp only [start, waveLenBound, waveGapBound]
    omega
  let probe : Fin (k + 1) → Fin (waveLenBound (k + 1)) := fun t ↦ ⟨start + t.1, hbound t⟩
  by_cases hhit : ∃ t : Fin (k + 1), c (probe t) = γ
  · rcases hhit with ⟨t₀, ht₀⟩
    let w' : Fin (k + 1) → Fin (waveLenBound (k + 1)) := fun i ↦
      if hi : i.1 < k then Fin.castLE (Nat.le_add_right _ _) (w ⟨i.1, hi⟩) else probe t₀
    refine ⟨w', γ, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j.1 < k
      · have hi : i.1 < k := by omega
        simp only [w', hi, hj, ↓reduceDIte, Fin.castLE]
        exact hw.1 hij
      · have hi : i.1 < k := by omega
        have hle : (w ⟨i.1, hi⟩ : ℕ) ≤ (w last : ℕ) :=
          hw.1.monotone (show (⟨i.1, hi⟩ : Fin k) ≤ last by simp [Fin.le_def, last]; omega)
        have hd : 1 ≤ waveGapBound k := waveGapBound_pos k
        simp only [w', hi, hj, ↓reduceDIte, Fin.castLE, probe, start]
        omega
    · intro i j l hij hjl
      by_cases hl : l.1 < k
      · have hi : i.1 < k := by omega
        have hj : j.1 < k := by omega
        simp only [w', hi, hj, hl, ↓reduceDIte, Fin.castLE]
        exact hw.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩ hij hjl
      · have hi : i.1 < k := by omega
        have hj : j.1 < k := by omega
        have hjlast : (⟨j.1, hj⟩ : Fin k) = last := by
          ext
          simp only [last]
          omega
        have hg : (w last : ℕ) ≤ (w ⟨i.1, hi⟩ : ℕ) + waveGapBound k :=
          hgap ⟨i.1, hi⟩ last (by simp only [last]; omega)
        simp only [w', hi, hj, hl, ↓reduceDIte, Fin.castLE, hjlast, probe, start]
        omega
    · intro i
      by_cases hi : i.1 < k
      · simp only [w', hi, ↓reduceDIte]
        exact hcw ⟨i.1, hi⟩
      · simp only [w', hi, ↓reduceDIte]
        exact ht₀
    · intro i j hij
      by_cases hj : j.1 < k
      · have hi : i.1 < k := by omega
        have hg := hgap ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
        simp only [w', hi, hj, ↓reduceDIte, Fin.castLE, waveGapBound]
        omega
      · have hi : i.1 < k := by omega
        have hilast : (⟨i.1, hi⟩ : Fin k) = last := by
          ext
          simp only [last]
          omega
        have ht : t₀.1 ≤ k := Nat.le_of_lt_succ t₀.isLt
        simp only [w', hi, hj, ↓reduceDIte, Fin.castLE, hilast, probe, start, waveGapBound]
        omega
  · let γ' : Fin 2 := ⟨1 - γ.1, by omega⟩
    refine ⟨probe, γ', ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i j hij
      simp only [probe]
      exact Nat.add_lt_add_left hij start
    · intro i j l hij hjl
      simp only [probe]
      omega
    · intro t
      have hne : c (probe t) ≠ γ := fun h ↦ hhit ⟨t, h⟩
      ext
      have hc2 := (c (probe t)).isLt
      have hγ2 := γ.isLt
      have hne' : (c (probe t)).1 ≠ γ.1 := fun h ↦ hne (Fin.ext h)
      simp only [γ']
      omega
    · intro i j hij
      have hd : 1 ≤ waveGapBound (k + 1) := waveGapBound_pos (k + 1)
      simp only [probe]
      omega

/--
Strengthened Ramsey upper bound for ascending waves: for every `k ≥ 1`, any 2-coloring of
`Fin (waveLenBound k)` contains a monochromatic `k`-term ascending wave whose consecutive gaps are
at most `waveGapBound k`.

- **Intuition**: base case `k = 1` uses the unique point `0 : Fin 1`; the inductive step applies
  `exists_mono_ascendingWave_step` to the restriction of `c` to `Fin (waveLenBound k)`.
- **Necessity of hypotheses**:
  - Without `1 ≤ k`, `waveLenBound 0 = 0`, though vacuously `Fin 0 → Fin 0` exists; we restrict to
    `1 ≤ k` to align with the inductive step `exists_mono_ascendingWave_step`.
-/
private lemma exists_mono_ascendingWave_bounded (k : ℕ) (hk : 1 ≤ k)
    (c : Fin (waveLenBound k) → Fin 2) :
    ∃ (w : Fin k → Fin (waveLenBound k)) (γ : Fin 2),
      IsAscendingWave (fun i ↦ (w i : ℕ)) ∧ (∀ i, c (w i) = γ) ∧
        ∀ i j : Fin k, (i : ℕ) + 1 = j → (w j : ℕ) ≤ (w i : ℕ) + waveGapBound k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨fun _ ↦ ⟨0, by decide⟩, c ⟨0, by decide⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro i j hij
        omega
      · intro i j l hij hjl
        omega
      · intro i
        rfl
      · intro i j hij
        omega
    | succ m' =>
      let c₀ : Fin (waveLenBound (m' + 1)) → Fin 2 :=
        fun x ↦ c (Fin.castLE (Nat.le_add_right _ _) x)
      obtain ⟨w, γ, hw, hcw, hgap⟩ := ih (by omega) c₀
      exact exists_mono_ascendingWave_step (by omega) c w γ hw hcw hgap

/--
For every `k ≥ 1`, `waveLenBound k` belongs to the defining feasible set of `f k`, i.e. every
2-coloring of `Fin (waveLenBound k)` contains a monochromatic `k`-term descending wave.

- **Intuition**: apply `exists_mono_ascendingWave_bounded` to the reversed coloring `c ∘ Fin.rev`
  and reverse the resulting ascending wave back using `isDescendingWave_rev`.
- **Necessity of hypotheses**:
  - `1 ≤ k` is inherited from `exists_mono_ascendingWave_bounded`.
-/
private lemma waveLenBound_mem_feasible {k : ℕ} (hk : 1 ≤ k) :
    ∀ c : Fin (waveLenBound k) → Fin 2, ∃ x : Fin k → Fin (waveLenBound k),
      IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ := by
  intro c
  obtain ⟨w, γ, hw, hcw, _⟩ :=
    exists_mono_ascendingWave_bounded k hk (fun x ↦ c x.rev)
  refine ⟨fun i ↦ (w i.rev).rev, isDescendingWave_rev hw, γ, ?_⟩
  intro i
  exact hcw i.rev

/--
`f k ≤ waveLenBound k` for all `k ≥ 1`.

- **Intuition**: `waveLenBound k` lies in the set whose `sInf` defines `f k`, so `Nat.sInf_le`
  applies directly.
- **Necessity of hypotheses**:
  - `1 ≤ k` ensures `waveLenBound_mem_feasible` applies.
-/
private lemma f_le_waveLenBound {k : ℕ} (hk : 1 ≤ k) : f k ≤ waveLenBound k :=
  Nat.sInf_le (waveLenBound_mem_feasible hk)

/--
The strengthened bound `waveLenBound k = (k ^ 3 + 5 * k) / 6` is dominated by the
Brown–Erdős–Freedman upper bound `(k ^ 3 - 4 * k + 9) / 3` for all `k ≥ 1`.

- **Intuition**: clearing the denominator `6`, `k ^ 3 + 5 * k ≤ 2 * k ^ 3 - 8 * k + 18` is
  equivalent to `13 * k ≤ k ^ 3 + 18`, which holds for `k = 0, 1, 2, 3` by direct check and for
  `k ≥ 4` since `k ^ 2 ≥ 16 > 13`.
- **Necessity of hypotheses**: holds unconditionally for all `k : ℕ`.
-/
private lemma waveLenBound_le_bef_upper (k : ℕ) :
    (waveLenBound k : ℚ) ≤ ((k : ℚ) ^ 3 - 4 * k + 9) / 3 := by
  have hM : (6 : ℚ) * (waveLenBound k : ℚ) = (k : ℚ) ^ 3 + 5 * (k : ℚ) := by
    exact_mod_cast six_mul_waveLenBound k
  have hineq : 13 * k ≤ k ^ 3 + 18 := by
    rcases lt_or_ge k 4 with hk4 | hk4
    · interval_cases k <;> decide
    · have hsq : 16 ≤ k ^ 2 := by nlinarith
      nlinarith
  have hq : (13 : ℚ) * (k : ℚ) ≤ (k : ℚ) ^ 3 + 18 := by
    exact_mod_cast hineq
  linarith

/-! ### Part 2: Lower bound via decreasing alternating block coloring -/

/--
In a descending wave, consecutive gaps are non-increasing: if `a + 1 = b`, `c + 1 = d`, and
`a ≤ c`, then `x d - x c ≤ x b - x a` (written additively as `x d + x a ≤ x c + x b`).

- **Intuition**: telescoping the local concavity inequality `x i + x (i + 2) ≤ 2 * x (i + 1)`
  across `c - a` adjacent steps shows the gap never increases.
- **Necessity of hypotheses**:
  - Without `IsDescendingWave x`, e.g. `x = ![0, 1, 3]` has `x 2 + x 0 = 3 > 2 = x 1 + x 1`.
  - Without `a ≤ c`, e.g. `x = ![0, 3, 4]` is a descending wave with `a = 1, b = 2, c = 0, d = 1`,
    where `x 1 + x 1 = 6 > 4 = x 0 + x 2`.
-/
private lemma isDescendingWave_gap_antitone {k : ℕ} {x : Fin k → ℕ} (hx : IsDescendingWave x)
    {a b c d : Fin k} (hab : (a : ℕ) + 1 = b) (hcd : (c : ℕ) + 1 = d) (hac : a ≤ c) :
    x d + x a ≤ x c + x b := by
  suffices h : ∀ n : ℕ, ∀ a b c d : Fin k,
      (a : ℕ) + 1 = b → (c : ℕ) + 1 = d → (a : ℕ) + n = c → x d + x a ≤ x c + x b by
    exact h ((c : ℕ) - (a : ℕ)) a b c d hab hcd (by omega)
  intro n
  induction n with
  | zero =>
    intro a b c d hab hcd h0
    have hac' : a = c := Fin.ext (by omega)
    have hbd' : b = d := Fin.ext (by omega)
    subst hac'
    subst hbd'
    omega
  | succ n ih =>
    intro a b c d hab hcd hstep
    let m : Fin k := ⟨(a : ℕ) + n, by omega⟩
    have hmc : (m : ℕ) + 1 = (c : ℕ) := by
      simp only [m]
      omega
    have h1 := ih a b m c hab hmc (by simp only [m])
    have h2 := hx.2 m c d hmc hcd
    omega

/-- Starting index of the `r`-th monochromatic block pair `(A_r, B_r)` of lengths
`(k - 1 - r, k - 1 - r)` in `Fin (k ^ 2 - k)`. -/
private def blockStart (k r : ℕ) : ℕ :=
  r * (2 * k - 1 - r)

/--
Recurrence for `blockStart`: advancing from pair `r` to pair `r + 1` adds `2 * (k - 1 - r)`.

- **Intuition**: pair `r` consists of a color-0 block of length `k - 1 - r` followed by a color-1
  block of length `k - 1 - r`, contributing `2 * (k - 1 - r)` elements.
- **Necessity of hypotheses**:
  - Without `r + 1 ≤ k`, natural-number subtraction `2 * k - 1 - r` truncates once `r ≥ 2 * k`.
-/
private lemma blockStart_succ {k r : ℕ} (hr : r + 1 ≤ k) :
    blockStart k (r + 1) = blockStart k r + 2 * (k - 1 - r) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [blockStart]
  have h1 : 2 * (r + 1 + t) - 1 - (r + 1) = r + 2 * t := by omega
  have h2 : 2 * (r + 1 + t) - 1 - r = r + 2 * t + 1 := by omega
  have h3 : r + 1 + t - 1 - r = t := by omega
  rw [h1, h2, h3]
  ring

/--
The `(k - 1)`-th pair boundary equals the total length `k ^ 2 - k`.

- **Intuition**: `∑_{r=0}^{k-2} 2 * (k - 1 - r) = (k - 1) * k = k ^ 2 - k`.
- **Necessity of hypotheses**:
  - Without `1 ≤ k`, at `k = 0` both sides are `0`, so it even holds at `k = 0`, though `k - 1`
    represents the top pair boundary only for `1 ≤ k`.
-/
private lemma blockStart_last {k : ℕ} (hk : 1 ≤ k) : blockStart k (k - 1) = k ^ 2 - k := by
  cases k with
  | zero => omega
  | succ m =>
    simp only [blockStart]
    have h1 : m + 1 - 1 = m := by omega
    have h2 : 2 * (m + 1) - 1 - m = m + 1 := by omega
    have h3 : (m + 1) ^ 2 = m * (m + 1) + (m + 1) := by ring
    rw [h1, h2]
    omega

/--
`blockStart k` is monotone on `[0, k - 1]`.

- **Intuition**: each step in `[0, k - 1]` adds a nonnegative block-pair length `2 * (k - 1 - r)`.
- **Necessity of hypotheses**:
  - Without `s ≤ k - 1`, `r * (2 * k - 1 - r)` turns downward once `r ≥ k` (e.g. for `k = 2`,
    `blockStart 2 2 = 2 > 0 = blockStart 2 3`).
-/
private lemma blockStart_mono {k r s : ℕ} (hrs : r ≤ s) (hs : s ≤ k - 1) :
    blockStart k r ≤ blockStart k s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  clear hrs
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hstep : blockStart k (r + d) ≤ blockStart k (r + d + 1) := by
      rw [blockStart_succ (by omega)]
      omega
    exact (ih (by omega)).trans hstep

/--
Every `m < k ^ 2 - k` lies strictly below some pair boundary `blockStart k (r + 1)`.

- **Intuition**: `m < k ^ 2 - k` forces `2 ≤ k`, so `r = k - 2` witnesses
  `m < blockStart k (k - 1)`.
- **Necessity of hypotheses**:
  - Without `m < k ^ 2 - k`, no `r` satisfies `m < blockStart k (r + 1)` since `blockStart k`
    never exceeds `k * (k - 1)`.
-/
private lemma exists_lt_blockStart_succ {k m : ℕ} (hm : m < k ^ 2 - k) :
    ∃ r, m < blockStart k (r + 1) := by
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k <;> simp_all
  refine ⟨k - 2, ?_⟩
  rw [show k - 2 + 1 = k - 1 by omega, blockStart_last (by omega)]
  exact hm

/-- The unique pair index `r < k - 1` such that `blockStart k r ≤ m < blockStart k (r + 1)`. -/
private noncomputable def pairIdx (k m : ℕ) (hm : m < k ^ 2 - k) : ℕ :=
  Nat.find (exists_lt_blockStart_succ hm)

/--
`pairIdx k m hm` is strictly less than `k - 1`.

- **Intuition**: `r = k - 2` already satisfies `m < blockStart k (k - 1) = k ^ 2 - k`, so the
  minimal witness `Nat.find` is at most `k - 2 < k - 1`.
- **Necessity of hypotheses**:
  - `hm : m < k ^ 2 - k` ensures `2 ≤ k` and `k - 2` is a valid witness.
-/
private lemma pairIdx_lt {k m : ℕ} (hm : m < k ^ 2 - k) : pairIdx k m hm < k - 1 := by
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k <;> simp_all
  have hle : pairIdx k m hm ≤ k - 2 := by
    apply Nat.find_min'
    rw [show k - 2 + 1 = k - 1 by omega, blockStart_last (by omega)]
    exact hm
  omega

/--
Lower boundary bound `blockStart k (pairIdx k m hm) ≤ m`.

- **Intuition**: if `pairIdx = 0` then `blockStart k 0 = 0 ≤ m`; if `pairIdx = r + 1`, minimality
  of `Nat.find` implies `¬ m < blockStart k (r + 1)`.
- **Necessity of hypotheses**: `hm` guarantees `pairIdx` is well-defined.
-/
private lemma blockStart_pairIdx_le {k m : ℕ} (hm : m < k ^ 2 - k) :
    blockStart k (pairIdx k m hm) ≤ m := by
  rcases h : pairIdx k m hm with _ | r
  · simp [blockStart]
  · have hlt : r < Nat.find (exists_lt_blockStart_succ hm) := by
      change r < pairIdx k m hm
      omega
    have hnot : ¬ m < blockStart k (r + 1) := Nat.find_min (exists_lt_blockStart_succ hm) hlt
    omega

/--
Upper boundary bound `m < blockStart k (pairIdx k m hm + 1)`.

- **Intuition**: direct specification of `Nat.find`.
- **Necessity of hypotheses**: `hm` guarantees `pairIdx` is well-defined.
-/
private lemma lt_blockStart_pairIdx_succ {k m : ℕ} (hm : m < k ^ 2 - k) :
    m < blockStart k (pairIdx k m hm + 1) :=
  Nat.find_spec (exists_lt_blockStart_succ hm)

/--
`pairIdx` is monotone in `m`: `u ≤ v` implies `pairIdx k u hu ≤ pairIdx k v hv`.

- **Intuition**: if `v < blockStart k (r + 1)` then `u ≤ v < blockStart k (r + 1)`, so the least
  such `r` for `u` is at most that for `v`.
- **Necessity of hypotheses**:
  - Without `u ≤ v`, `pairIdx` can strictly decrease (e.g. `k = 3`, `u = 4, v = 0`).
-/
private lemma pairIdx_mono {k u v : ℕ} (hu : u < k ^ 2 - k) (hv : v < k ^ 2 - k) (huv : u ≤ v) :
    pairIdx k u hu ≤ pairIdx k v hv :=
  Nat.find_min' (exists_lt_blockStart_succ hu) (lt_of_le_of_lt huv (lt_blockStart_pairIdx_succ hv))

/-- The Brown–Erdős–Freedman 2-coloring of `Fin (k ^ 2 - k)` using alternating monochromatic blocks
of decreasing lengths `k - 1, k - 1, k - 2, k - 2, ..., 1, 1`. -/
private noncomputable def lowerColoring (k : ℕ) : Fin (k ^ 2 - k) → Fin 2 :=
  fun m ↦ if m.1 < blockStart k (pairIdx k m.1 m.2) + (k - 1 - pairIdx k m.1 m.2) then 0 else 1

/--
Two same-color elements in the same block pair `r` have gap at most `k - 2 - r`, written
additively as `v + r + 2 ≤ u + k`.

- **Intuition**: each monochromatic half of pair `r` is a contiguous interval of length `k - 1 - r`,
  so the distance between any two elements in it is at most `(k - 1 - r) - 1 = k - 2 - r`.
- **Necessity of hypotheses**:
  - Without `lowerColoring k u = lowerColoring k v`, `u` could be in the color-0 half and `v` in
    the color-1 half of pair `r`, allowing gap up to `2 * (k - 1 - r) - 1`.
  - Without `pairIdx u = pairIdx v`, elements from distinct pairs can have much larger gap.
-/
private lemma lowerColoring_same_pair_gap {k : ℕ} {u v : Fin (k ^ 2 - k)}
    (hc : lowerColoring k u = lowerColoring k v) (hp : pairIdx k u.1 u.2 = pairIdx k v.1 v.2) :
    (v : ℕ) + pairIdx k u.1 u.2 + 2 ≤ (u : ℕ) + k := by
  have hk2 : 2 ≤ k := by
    have hu := u.isLt
    rcases k with _ | _ | k <;> simp_all
  set r := pairIdx k u.1 u.2
  have hr : r < k - 1 := pairIdx_lt u.2
  have hu_lo : blockStart k r ≤ u.1 := blockStart_pairIdx_le u.2
  have hv_hi : v.1 < blockStart k (r + 1) := hp ▸ lt_blockStart_pairIdx_succ v.2
  have hstep : blockStart k (r + 1) = blockStart k r + 2 * (k - 1 - r) :=
    blockStart_succ (by omega)
  dsimp only [lowerColoring] at hc
  rw [← hp] at hc
  change (if u.1 < blockStart k r + (k - 1 - r) then (0 : Fin 2) else 1) =
    (if v.1 < blockStart k r + (k - 1 - r) then 0 else 1) at hc
  by_cases hu0 : u.1 < blockStart k r + (k - 1 - r) <;>
    by_cases hv0 : v.1 < blockStart k r + (k - 1 - r)
  · omega
  · simp [hu0, hv0] at hc
  · simp [hu0, hv0] at hc
  · omega

/--
Two same-color elements in distinct block pairs `r < s` have gap at least `k - 1 - r`, written
additively as `u + k ≤ v + r + 1`.

- **Intuition**: for color `0`, jumping from pair `r` to pair `s ≥ r + 1` crosses the color-1 block
  of pair `r` (length `k - 1 - r`), giving gap `≥ k - r`. For color `1`, jumping from pair `r` to
  pair `s ≥ r + 1` crosses the color-0 block of pair `r + 1` (length `k - 2 - r`), giving gap
  `≥ k - 1 - r`.
- **Necessity of hypotheses**:
  - Without `lowerColoring k u = lowerColoring k v`, the last element of color-1 in pair `r` and
    the first element of color-0 in pair `r + 1` are adjacent (gap `1`).
  - Without `pairIdx u < pairIdx v`, adjacent elements in the same block have gap `1`.
-/
private lemma lowerColoring_cross_pair_gap {k : ℕ} {u v : Fin (k ^ 2 - k)}
    (hc : lowerColoring k u = lowerColoring k v) (hp : pairIdx k u.1 u.2 < pairIdx k v.1 v.2) :
    (u : ℕ) + k ≤ (v : ℕ) + pairIdx k u.1 u.2 + 1 := by
  have hk2 : 2 ≤ k := by
    have hu := u.isLt
    rcases k with _ | _ | k <;> simp_all
  set r := pairIdx k u.1 u.2
  set s := pairIdx k v.1 v.2
  have hr : r < k - 1 := pairIdx_lt u.2
  have hs : s < k - 1 := pairIdx_lt v.2
  have hu_hi : u.1 < blockStart k (r + 1) := lt_blockStart_pairIdx_succ u.2
  have hv_lo : blockStart k s ≤ v.1 := blockStart_pairIdx_le v.2
  have hstep_r : blockStart k (r + 1) = blockStart k r + 2 * (k - 1 - r) :=
    blockStart_succ (by omega)
  have hmono : blockStart k (r + 1) ≤ blockStart k s :=
    blockStart_mono (by omega) (by omega)
  dsimp only [lowerColoring] at hc
  change (if u.1 < blockStart k r + (k - 1 - r) then (0 : Fin 2) else 1) =
    (if v.1 < blockStart k s + (k - 1 - s) then 0 else 1) at hc
  by_cases hu0 : u.1 < blockStart k r + (k - 1 - r) <;>
    by_cases hv0 : v.1 < blockStart k s + (k - 1 - s)
  · omega
  · simp [hu0, hv0] at hc
  · simp [hu0, hv0] at hc
  · rcases eq_or_lt_of_le (show r + 1 ≤ s by omega) with hrs_eq | hrs
    · rw [← hrs_eq] at hv0
      omega
    · have hmono2 : blockStart k (r + 2) ≤ blockStart k s :=
        blockStart_mono (by omega) (by omega)
      have hstep2 : blockStart k (r + 2) = blockStart k (r + 1) + 2 * (k - 1 - (r + 1)) :=
        blockStart_succ (by omega)
      omega

/--
No-re-exit lemma: if two consecutive terms `x i, x j` of a monochromatic descending wave under
`lowerColoring k` share the same pair index `r`, then every later term `x l` (`i ≤ l`) stays in
pair `r`.

- **Intuition**: if the wave ever left pair `r`, at its first exit step `x t → x (t + 1)` the gap
  would be `≥ k - 1 - r` by `lowerColoring_cross_pair_gap`, contradicting gap antitonicity against
  the earlier intra-block step `x i → x j` of gap `≤ k - 2 - r`.
- **Necessity of hypotheses**:
  - Without `IsDescendingWave`, a monochromatic sequence can take two elements in pair `r` and then
    jump across a wider gap into pair `r + 1` (e.g. `k = 3`, color 0 = `{0, 1, 4}`).
-/
private lemma lowerColoring_no_reexit {k : ℕ} {x : Fin k → Fin (k ^ 2 - k)} {γ : Fin 2}
    (hx : IsDescendingWave (fun i ↦ (x i : ℕ)))
    (hc : ∀ i, lowerColoring k (x i) = γ)
    {i j : Fin k} (hij : (i : ℕ) + 1 = j)
    (hp : pairIdx k (x i).1 (x i).2 = pairIdx k (x j).1 (x j).2) :
    ∀ l : Fin k, i ≤ l → pairIdx k (x l).1 (x l).2 = pairIdx k (x i).1 (x i).2 := by
  suffices h : ∀ n : ℕ, ∀ l : Fin k, (i : ℕ) + n = l →
      pairIdx k (x l).1 (x l).2 = pairIdx k (x i).1 (x i).2 by
    intro l hil
    exact h ((l : ℕ) - (i : ℕ)) l (by omega)
  intro n
  induction n with
  | zero =>
    intro l h0
    have hli : l = i := Fin.ext (by omega)
    subst hli
    rfl
  | succ n ih =>
    intro l hstep
    cases n with
    | zero =>
      have hlj : l = j := Fin.ext (by omega)
      subst hlj
      exact hp.symm
    | succ m =>
      let prev : Fin k := ⟨(i : ℕ) + (m + 1), by omega⟩
      have hprev_eq : pairIdx k (x prev).1 (x prev).2 = pairIdx k (x i).1 (x i).2 :=
        ih prev rfl
      have hprev_lt : prev < l := by
        simp only [Fin.lt_def, prev]
        omega
      have hxlt : (x prev : ℕ) < (x l : ℕ) := hx.1 hprev_lt
      have hmono : pairIdx k (x prev).1 (x prev).2 ≤ pairIdx k (x l).1 (x l).2 :=
        pairIdx_mono (x prev).2 (x l).2 (Nat.le_of_lt hxlt)
      by_contra hneq
      have hlt : pairIdx k (x prev).1 (x prev).2 < pairIdx k (x l).1 (x l).2 := by omega
      have hsame :=
        lowerColoring_same_pair_gap ((hc i).trans (hc j).symm) hp
      have hcross :=
        lowerColoring_cross_pair_gap ((hc prev).trans (hc l).symm) hlt
      have hanti :=
        isDescendingWave_gap_antitone hx hij (by simp only [prev]; omega)
          (show i ≤ prev by simp only [Fin.le_def, prev]; omega)
      omega

/--
`lowerColoring k` admits no monochromatic `k`-term descending wave for any `k ≥ 1`.

- **Intuition**: let `r_last < k - 1` be the pair index of `x (k - 1)` and `j₀` be the first index
  reaching `r_last`. By `lowerColoring_no_reexit`, `pairIdx (x ·)` is strictly increasing on
  `0 .. j₀`, forcing `j₀ ≤ r_last`. Meanwhile, all `k - j₀` elements `x j₀ < ⋯ < x (k - 1)` lie in
  the same monochromatic half-block of pair `r_last` (size `k - 1 - r_last`), forcing
  `k - j₀ ≤ k - 1 - r_last`. Adding the two inequalities yields `k ≤ k - 1`, contradiction.
- **Necessity of hypotheses**:
  - Without `1 ≤ k`, `Fin 0 → Fin 0` trivially gives a `0`-term descending wave.
-/
private lemma lowerColoring_no_descendingWave {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ (x : Fin k → Fin (k ^ 2 - k)) (γ : Fin 2),
      IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∀ i, lowerColoring k (x i) = γ := by
  classical
  rintro ⟨x, γ, hx, hc⟩
  let last : Fin k := ⟨k - 1, by omega⟩
  set r_last := pairIdx k (x last).1 (x last).2
  have hP : ∃ m : ℕ, ∃ hm : m < k, pairIdx k (x ⟨m, hm⟩).1 (x ⟨m, hm⟩).2 = r_last :=
    ⟨k - 1, by omega, rfl⟩
  set j₀ := Nat.find hP
  obtain ⟨hj₀_lt, hj₀_eq⟩ := Nat.find_spec hP
  change pairIdx k (x ⟨j₀, hj₀_lt⟩).1 (x ⟨j₀, hj₀_lt⟩).2 = r_last at hj₀_eq
  have hprefix : ∀ m : ℕ, (hm : m ≤ j₀) →
      m ≤ pairIdx k (x ⟨m, by omega⟩).1 (x ⟨m, by omega⟩).2 := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hlt_x : (x ⟨m, by omega⟩ : ℕ) < (x ⟨m + 1, by omega⟩ : ℕ) :=
        hx.1 (show (⟨m, by omega⟩ : Fin k) < ⟨m + 1, by omega⟩ by simp [Fin.lt_def])
      have hmono :=
        pairIdx_mono (x ⟨m, by omega⟩).2 (x ⟨m + 1, by omega⟩).2 (Nat.le_of_lt hlt_x)
      have hne : pairIdx k (x ⟨m, by omega⟩).1 (x ⟨m, by omega⟩).2 ≠
          pairIdx k (x ⟨m + 1, by omega⟩).1 (x ⟨m + 1, by omega⟩).2 := by
        intro heq
        have hstuck := lowerColoring_no_reexit hx hc
          (i := ⟨m, by omega⟩) (j := ⟨m + 1, by omega⟩) rfl heq last
          (show (⟨m, by omega⟩ : Fin k) ≤ last by simp only [Fin.le_def, last]; omega)
        have hmin := Nat.find_min hP (show m < j₀ by omega)
        exact hmin ⟨by omega, hstuck.symm⟩
      omega
  have hj₀_le : j₀ ≤ r_last := (hprefix j₀ le_rfl).trans_eq hj₀_eq
  have hstep_x : ∀ n : ℕ, (hn : j₀ + n < k) →
      (x ⟨j₀, hj₀_lt⟩ : ℕ) + n ≤ (x ⟨j₀ + n, hn⟩ : ℕ) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact le_rfl
    | succ n ih =>
      intro hn
      have hih := ih (by omega)
      have hlt_x : (x ⟨j₀ + n, by omega⟩ : ℕ) < (x ⟨j₀ + (n + 1), hn⟩ : ℕ) :=
        hx.1 (show (⟨j₀ + n, by omega⟩ : Fin k) < ⟨j₀ + (n + 1), hn⟩ by simp [Fin.lt_def])
      omega
  have hspan : (x ⟨j₀, hj₀_lt⟩ : ℕ) + (k - 1 - j₀) ≤ (x last : ℕ) := by
    have h := hstep_x (k - 1 - j₀) (by omega)
    have heq : (⟨j₀ + (k - 1 - j₀), by omega⟩ : Fin k) = last := by
      ext
      simp only [last]
      omega
    rwa [heq] at h
  have hsame :=
    lowerColoring_same_pair_gap ((hc ⟨j₀, hj₀_lt⟩).trans (hc last).symm) hj₀_eq
  rw [hj₀_eq] at hsame
  omega

/--
Upward closure of the feasible set defining `f k`: if every 2-coloring of `Fin m` yields a
monochromatic `k`-term descending wave and `m ≤ n`, then the same holds for `Fin n`.

- **Intuition**: restrict any 2-coloring of `Fin n` to `Fin m` via `Fin.castLE hmn`, extract a
  monochromatic `k`-wave, and lift its values back via `Fin.castLE hmn`.
- **Necessity of hypotheses**:
  - Without `m ≤ n`, `Fin m` does not embed into `Fin n` (e.g. `k = 2, m = 3, n = 2`).
-/
private lemma feasible_mono {k m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ c : Fin m → Fin 2, ∃ x : Fin k → Fin m,
      IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ) :
    ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n,
      IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ := by
  intro c
  obtain ⟨x, hx, γ, hcx⟩ := hm (fun i ↦ c (Fin.castLE hmn i))
  exact ⟨fun i ↦ Fin.castLE hmn (x i), hx, γ, hcx⟩

/--
Brown–Erdős–Freedman lower bound `k ^ 2 - k + 1 ≤ f k` for all `k ≥ 1`.

- **Intuition**: `waveLenBound_mem_feasible hk` shows the feasible set defining `f k` is nonempty,
  so `f k` itself belongs to the feasible set by `Nat.sInf_mem`. If `f k ≤ k ^ 2 - k`, then
  `feasible_mono` would force a monochromatic `k`-wave for `lowerColoring k`, contradicting
  `lowerColoring_no_descendingWave hk`.
- **Necessity of hypotheses**:
  - Without `1 ≤ k`, `f 0 = 0 < 1 = 0 ^ 2 - 0 + 1`.
-/
private lemma lower_bound_le_f {k : ℕ} (hk : 1 ≤ k) : k ^ 2 - k + 1 ≤ f k := by
  have hne : {n | ∀ c : Fin n → Fin 2, ∃ x : Fin k → Fin n,
      IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ}.Nonempty :=
    ⟨waveLenBound k, waveLenBound_mem_feasible hk⟩
  have hmem : ∀ c : Fin (f k) → Fin 2, ∃ x : Fin k → Fin (f k),
      IsDescendingWave (fun i ↦ (x i : ℕ)) ∧ ∃ γ, ∀ i, c (x i) = γ :=
    Nat.sInf_mem hne
  by_contra hlt
  have hle : f k ≤ k ^ 2 - k := by omega
  obtain ⟨x, hx, γ, hcx⟩ := feasible_mono hle hmem (lowerColoring k)
  exact lowerColoring_no_descendingWave hk ⟨x, γ, hx, hcx⟩

/-! ### Main Theorem -/

/-- Brown, Erdős, and Freedman [BEF90] proved $k^2-k+1\leq f(k) \leq \frac{k^3-4k+9}{3}$. -/
theorem erdos_781.variants.brown_erdos_freedman (k : ℕ) (hk : 1 ≤ k) :
    k ^ 2 - k + 1 ≤ f k ∧ (f k : ℚ) ≤ (k ^ 3 - 4 * k + 9) / 3 := by
  refine ⟨lower_bound_le_f hk, ?_⟩
  have hf : (f k : ℚ) ≤ (waveLenBound k : ℚ) := by
    exact_mod_cast f_le_waveLenBound hk
  exact hf.trans (waveLenBound_le_bef_upper k)

end Erdos781
