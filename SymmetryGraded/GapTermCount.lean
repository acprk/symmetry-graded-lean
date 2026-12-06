/-
  GapTermCount.lean

  Formal verification (Lean 4 + Mathlib) of the upper bound of

    Theorem "The term count is generically attained"
      `|T| ≤ ⌈(|S_A| − 1)/r⌉ + 1`

  of "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping", for every order
  `r` and every cardinality `|S_A|` (`TermCount.lean` proves the hyperplane part;
  `OrderSix.lean` has the bound only for `r = 6`, `|S_A| = 6t + 1`).  With no unproved
  placeholders:

  * `support_card_le`
        a polynomial of degree `< n` whose coefficients vanish off
        `{1} ∪ {k ≡ r − 1 (mod r)}` has at most `⌊n/r⌋ + 1` nonzero coefficients (`r ≥ 2`).
  * `floor_le_ceil`
        `⌊n/r⌋ ≤ ⌈(n − 1)/r⌉` for `r ≥ 2`.
  * `support_card_le_ceil`
        the same polynomial has at most `⌈(n − 1)/r⌉ + 1` nonzero coefficients.
  * `term_count`
        (Theorem, the bound)  for `A` of exact order `r ≥ 3` with `A² = τA − 1`, a finite
        `M_A`-stable region `T` on which `φ_A` is injective, and `P_A` the interpolant of the
        low digit of degree `< |T|`:  the number of nonzero coefficients of `P_A` is at most
        `⌈(|S_A| − 1)/r⌉ + 1`, where `S_A = φ_A(T)`.
  * `term_count_floor`
        the sharper form `⌊|S_A|/r⌋ + 1`.
-/
import Mathlib
import SymmetryGraded.Lattice
import SymmetryGraded.Interpolation
import SymmetryGraded.Isotypic

namespace GapTermCount

open Polynomial DigitLattice

variable {K : Type*} [Field K]

/-- A polynomial of degree `< n` supported on `{1} ∪ {k ≡ r − 1 (mod r)}` has at most
    `⌊n/r⌋ + 1` nonzero coefficients. -/
theorem support_card_le {r : ℕ} (hr : 2 ≤ r) (P : K[X]) {n : ℕ} (hdeg : P.degree < n)
    (hc : ∀ k, k ≠ 1 → k % r ≠ r - 1 → P.coeff k = 0) :
    P.support.card ≤ n / r + 1 := by
  have hsub : P.support ⊆ insert 1 ((Finset.range n).filter (fun k => k % r = r - 1)) := by
    intro k hk
    rw [mem_support_iff] at hk
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    by_cases h1 : k = 1
    · exact Or.inl h1
    · right
      refine ⟨?_, ?_⟩
      · by_contra hge
        have hnk : (n : WithBot ℕ) ≤ (k : WithBot ℕ) := by exact_mod_cast not_lt.mp hge
        exact hk (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg hnk))
      · by_contra h
        exact hk (hc k h1 h)
  have hcount : ((Finset.range n).filter (fun k => k % r = r - 1)).card = n / r := by
    rw [Isotypic.card_filter_mod_eq n r (r - 1) (by omega) (by omega)]
    have h : n + r - 1 - (r - 1) = n := by omega
    rw [h]
  calc P.support.card
      ≤ (insert 1 ((Finset.range n).filter (fun k => k % r = r - 1))).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.range n).filter (fun k => k % r = r - 1)).card + 1 :=
        Finset.card_insert_le _ _
    _ = n / r + 1 := by rw [hcount]

/-- `⌊n/r⌋ ≤ ⌈(n − 1)/r⌉` for `r ≥ 2`. -/
theorem floor_le_ceil {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    n / r ≤ ⌈((n : ℚ) - 1) / (r : ℚ)⌉₊ := by
  rcases Nat.eq_zero_or_pos (n / r) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have hlt : n / r - 1 < ⌈((n : ℚ) - 1) / (r : ℚ)⌉₊ := by
      rw [Nat.lt_ceil]
      have hr0 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
      have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
      have hq : ((n / r : ℕ) : ℚ) * (r : ℚ) ≤ (n : ℚ) := by
        exact_mod_cast Nat.div_mul_le_self n r
      have hcast : ((n / r - 1 : ℕ) : ℚ) = ((n / r : ℕ) : ℚ) - 1 := by
        rw [Nat.cast_sub hpos]; simp
      rw [hcast, lt_div_iff₀ hr0]
      nlinarith
    omega

/-- A polynomial of degree `< n` supported on `{1} ∪ {k ≡ r − 1 (mod r)}` has at most
    `⌈(n − 1)/r⌉ + 1` nonzero coefficients. -/
theorem support_card_le_ceil {r : ℕ} (hr : 2 ≤ r) (P : K[X]) {n : ℕ} (hdeg : P.degree < n)
    (hc : ∀ k, k ≠ 1 → k % r ≠ r - 1 → P.coeff k = 0) :
    P.support.card ≤ ⌈((n : ℚ) - 1) / (r : ℚ)⌉₊ + 1 :=
  le_trans (support_card_le hr P hdeg hc) (Nat.add_le_add_right (floor_le_ceil hr n) 1)

/-- The sharper form of the term count: at most `⌊|S_A|/r⌋ + 1` nonzero coefficients. -/
theorem term_count_floor [DecidableEq K] {A : K} {τ : ℤ} {r : ℕ} (hA : A ^ 2 = τ * A - 1)
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 3 ≤ r)
    (T : Finset (ℤ × ℤ)) (hT : ∀ v ∈ T, rot τ v ∈ T) (hcard : 2 ≤ T.card)
    (hinj : Set.InjOn (phi A) T) (P : K[X]) (hdeg : P.degree < T.card)
    (hinterp : ∀ v ∈ T, P.eval (phi A v) = (v.2 : K)) :
    P.support.card ≤ (T.image (phi A)).card / r + 1 := by
  rw [Finset.card_image_of_injOn hinj]
  exact support_card_le (by omega) P hdeg
    (Interpolation.order_r_support hA hAr hord hr T hT hcard hinj P hdeg hinterp).1

/-- **Theorem "The term count is generically attained", the bound.**  Let `A` have exact
    order `r ≥ 3`, let `T` be a finite `M_A`-stable region on which `φ_A` is injective, put
    `S_A = φ_A(T)`, and let `P_A` be the interpolant of the low digit, of degree `< |S_A|`.
    Then the number of nonzero coefficients of `P_A` is at most `⌈(|S_A| − 1)/r⌉ + 1`. -/
theorem term_count [DecidableEq K] {A : K} {τ : ℤ} {r : ℕ} (hA : A ^ 2 = τ * A - 1)
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 3 ≤ r)
    (T : Finset (ℤ × ℤ)) (hT : ∀ v ∈ T, rot τ v ∈ T) (hcard : 2 ≤ T.card)
    (hinj : Set.InjOn (phi A) T) (P : K[X]) (hdeg : P.degree < T.card)
    (hinterp : ∀ v ∈ T, P.eval (phi A v) = (v.2 : K)) :
    P.support.card ≤ ⌈(((T.image (phi A)).card : ℚ) - 1) / (r : ℚ)⌉₊ + 1 := by
  rw [Finset.card_image_of_injOn hinj]
  exact support_card_le_ceil (by omega) P hdeg
    (Interpolation.order_r_support hA hAr hord hr T hT hcard hinj P hdeg hinterp).1

end GapTermCount
