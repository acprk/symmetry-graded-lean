/-
  ClauseComposed.lean

  The closed-form clauses of

    Proposition "Cost of ComposedEval"   (`= 2√(D/(rd)) + O(log D)` multiplications,
                                          depth `⌈log₂(n'/d)⌉ + ⌈log₂ d⌉ + O(1)`)
    Lemma "Character grading is degree reduction"
                                         (the counted evaluation for every residue class,
                                          including `s ≡ 0 (mod r)`)

  of "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping", stated on the
  counted programs of `CountedCost.lean`.  No unproved placeholders.

  Corrections proved here (see the individual statements):
  * the depth of the orbit phase of the program is `ℓ_d`, not `⌈log₂ d⌉`; the two agree
    at powers of two, `ℓ_d ≤ 2⌈log₂ d⌉` always, and `ℓ_d − ⌈log₂ d⌉` is unbounded
    (`orbSteps_exceeds_clog`, `prop5_depth_not_clog`);
  * `s ≡ 0 (mod r)` needs no assembly product (`foldedEval`), so the count is one less.
-/
import Mathlib
import SymmetryGraded.ClauseBounds

namespace ClauseComposed

open BGVNoise CountedEval ClauseBounds Polynomial

universe u

variable {R : Type u} {V : Type u}

/-! ## 1. Proposition "Cost of ComposedEval": the closed form of the count -/

/-- `⌈n/d⌉`; the padded degree is `n' = d·⌈n/d⌉` and `deg C = n'/d = ⌈n/d⌉`. -/
def ceilDiv (n d : ℕ) : ℕ := (n + d - 1) / d

/-- `n ≤ n' = d⌈n/d⌉ < n + d` and `n'/d = ⌈n/d⌉`. -/
theorem ceilDiv_spec {n d : ℕ} (hd : 1 ≤ d) :
    n ≤ d * ceilDiv n d ∧ d * ceilDiv n d < n + d ∧ d * ceilDiv n d / d = ceilDiv n d := by
  refine ⟨le_mul_ceilDiv hd, ?_, Nat.mul_div_cancel_left _ hd⟩
  unfold ceilDiv
  have h := Nat.mul_div_le (n + d - 1) d
  omega

theorem ceilDiv_le_real {n d : ℕ} (hd : 1 ≤ d) : (ceilDiv n d : ℝ) ≤ (n : ℝ) / d + 1 := by
  have h1 : ((ceilDiv n d : ℕ) : ℝ) ≤ ((n + d - 1 : ℕ) : ℝ) / d := Nat.cast_div_le
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : ((n + d - 1 : ℕ) : ℝ) ≤ (n : ℝ) + d := by
    exact_mod_cast (by omega : n + d - 1 ≤ n + d)
  have h3 : ((n + d - 1 : ℕ) : ℝ) / d ≤ ((n : ℝ) + d) / d :=
    div_le_div_of_nonneg_right h2 hdpos.le
  have h4 : ((n : ℝ) + d) / d = n / d + 1 := by field_simp
  linarith

theorem le_ceilDiv_real {n d : ℕ} (hd : 1 ≤ d) : (n : ℝ) / d ≤ (ceilDiv n d : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdpos]
  have h : n ≤ ceilDiv n d * d := by
    rw [mul_comm]; exact le_mul_ceilDiv hd
  exact_mod_cast h

/-- `⌊log₂ d⌋ ≤ log₂ d`. -/
theorem nat_log_le_logb {d : ℕ} (hd : 1 ≤ d) : (Nat.log 2 d : ℝ) ≤ Real.logb 2 d := by
  have h := Nat.pow_log_le_self 2 (x := d) (by omega)
  have h' : (2 : ℝ) ^ (Nat.log 2 d) ≤ d := by exact_mod_cast h
  have h2 : Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 d)) ≤ Real.logb 2 d :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h'
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2

/-- `ℓ_d ≤ 2·log₂ d`. -/
theorem orbSteps_le_logb {d : ℕ} (hd : 1 ≤ d) :
    (Galois.orbSteps d : ℝ) ≤ 2 * Real.logb 2 d := by
  have h1 := (Galois.orbSteps_le_two_mul_log d hd).1
  have h2 : (Galois.orbSteps d : ℝ) ≤ 2 * (Nat.log 2 d : ℝ) := by exact_mod_cast h1
  have h3 := nat_log_le_logb hd
  linarith

/-- `ℓ_d ≤ 2⌈log₂ d⌉`. -/
theorem orbSteps_le_two_clog {d : ℕ} (hd : 1 ≤ d) :
    Galois.orbSteps d ≤ 2 * Nat.clog 2 d :=
  le_trans (Galois.orbSteps_le_two_mul_log d hd).1
    (Nat.mul_le_mul_left 2 (Nat.log_le_clog 2 d))

theorem sqrt_add_one_le {t : ℝ} (ht : 0 ≤ t) : Real.sqrt (t + 1) ≤ Real.sqrt t + 1 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t]

/-- The count of ComposedEval with the paper's parameters is
    `|𝒞| + PS(deg C) + ℓ_d + 1`. -/
theorem composedEval_mults_psCount (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ)
    {M : ℕ} (hM : 2 ≤ M) (d : ℕ) (c1 cc : R) (q : ℕ → R) (x : V) :
    (composedEval O c rec (kOf M) (gOf M) d c1 cc q x).mults =
      c.len + PSCount.psCount M + Galois.orbSteps d + 1 := by
  rw [composedEval_mults O c rec _ _ d c1 cc q x (gOf_ge_two hM), PSCount.psCount_def]
  omega

/-- **Proposition "Cost of ComposedEval", closed form of the count (upper bound).**
    Hypotheses, as in the paper's proof: `n ≤ D/r` (the paper has `n = D/r`), `d ≥ 1`,
    `n' = d⌈n/d⌉`, `deg C = n'/d = ⌈n/d⌉ ≥ 2`, `k = ⌈√(n'/d)⌉`, `g = ⌈(n'/d+1)/k⌉`.  The
    program uses at most
    `|𝒞| + 2√(D/(rd)) + log₂(√(D/(rd)) + 3) + 2·log₂ d + 4`
    non-scalar multiplications. -/
theorem prop5_count_closed (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) {n d : ℕ}
    (hd : 1 ≤ d) (hM : 2 ≤ ceilDiv n d) (c1 cc : R) (q : ℕ → R) (x : V) {D r : ℝ}
    (hn : (n : ℝ) ≤ D / r) :
    ((composedEval O c rec (kOf (ceilDiv n d)) (gOf (ceilDiv n d)) d c1 cc q x).mults : ℝ) ≤
      c.len + 2 * Real.sqrt (D / (r * d)) + Real.logb 2 (Real.sqrt (D / (r * d)) + 3) +
        2 * Real.logb 2 d + 4 := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : (n : ℝ) / d ≤ D / (r * d) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right hn hdpos.le
  have hM1 : (ceilDiv n d : ℝ) ≤ D / (r * d) + 1 := by
    have := ceilDiv_le_real (n := n) hd
    linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / d := by positivity
  have ht0 : 0 ≤ D / (r * d) := le_trans hn0 ht
  have h1 := PSCount.psCount_le (m := ceilDiv n d) (by omega)
  have h2 : Real.sqrt (ceilDiv n d) ≤ Real.sqrt (D / (r * d)) + 1 :=
    le_trans (Real.sqrt_le_sqrt hM1) (sqrt_add_one_le ht0)
  have h3 : Real.logb 2 (Real.sqrt (ceilDiv n d) + 2) ≤
      Real.logb 2 (Real.sqrt (D / (r * d)) + 3) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have h4 := orbSteps_le_logb hd
  rw [composedEval_mults_psCount O c rec hM]
  push_cast
  linarith

theorem logb_four_sqrt {D : ℝ} (hD : 1 ≤ D) :
    Real.logb 2 (4 * Real.sqrt D) = 2 + Real.logb 2 D / 2 := by
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by linarith)
  rw [Real.logb_mul (by norm_num) hs.ne']
  have h4 : Real.logb 2 4 = 2 := by
    have h : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [h4]
  congr 1
  simp only [Real.logb, Real.log_sqrt (by linarith : (0 : ℝ) ≤ D)]
  ring

/-- **Proposition "Cost of ComposedEval", the form `2√(D/(rd)) + O(log D)`.**  Under the
    hypotheses of `prop5_count_closed` and, in addition, `r ≥ 1` and `d ≤ D`, the program
    uses at most `2√(D/(rd)) + (5/2)·log₂ D + (|𝒞| + 6)` non-scalar multiplications
    (`|𝒞| = r − 1` for the sequential chain, `4` at `r = 6`). -/
theorem prop5_count_logD (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) {n d : ℕ}
    (hd : 1 ≤ d) (hM : 2 ≤ ceilDiv n d) (c1 cc : R) (q : ℕ → R) (x : V) {D r : ℝ}
    (hr : 1 ≤ r) (hn : (n : ℝ) ≤ D / r) (hdD : (d : ℝ) ≤ D) :
    ((composedEval O c rec (kOf (ceilDiv n d)) (gOf (ceilDiv n d)) d c1 cc q x).mults : ℝ) ≤
      2 * Real.sqrt (D / (r * d)) + 5 / 2 * Real.logb 2 D + (c.len + 6) := by
  have h := prop5_count_closed O c rec hd hM c1 cc q x hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD1 : 1 ≤ D := le_trans hd1 hdD
  have hrd : 1 ≤ r * (d : ℝ) := by nlinarith
  have ht : D / (r * d) ≤ D := div_le_self (by linarith) hrd
  have hs1 : Real.sqrt (D / (r * d)) ≤ Real.sqrt D := Real.sqrt_le_sqrt ht
  have hs2 : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD1
  have hs0 : 0 ≤ Real.sqrt (D / (r * d)) := Real.sqrt_nonneg _
  have h1 : Real.logb 2 (Real.sqrt (D / (r * d)) + 3) ≤ Real.logb 2 (4 * Real.sqrt D) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  rw [logb_four_sqrt hD1] at h1
  have h2 : Real.logb 2 d ≤ Real.logb 2 D :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) hdD
  linarith

/-- **Proposition "Cost of ComposedEval", closed form (lower bound).**  If
    `D/(rd) ≤ deg C + 1` (true when `n = D/r`, since `deg C = ⌈n/d⌉ ≥ n/d`), the program
    uses at least `|𝒞| + 2√(D/(rd)) − 1` non-scalar multiplications.  Together with
    `prop5_count_logD`: the count is `2√(D/(rd)) + O(log D)`. -/
theorem prop5_count_ge (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) {M : ℕ}
    (hM : 2 ≤ M) (d : ℕ) (c1 cc : R) (q : ℕ → R) (x : V) {D r : ℝ}
    (hlo : D / (r * d) ≤ (M : ℝ) + 1) :
    (c.len : ℝ) + 2 * Real.sqrt (D / (r * d)) - 1 ≤
      ((composedEval O c rec (kOf M) (gOf M) d c1 cc q x).mults : ℝ) := by
  have h1 := psCount_ge hM
  have h2 : Real.sqrt (D / (r * d)) ≤ Real.sqrt ((M : ℝ) + 1) := Real.sqrt_le_sqrt hlo
  have h3 : (0 : ℝ) ≤ Galois.orbSteps d := Nat.cast_nonneg _
  rw [composedEval_mults_psCount O c rec hM]
  push_cast
  linarith

/-! ## 2. Proposition "Cost of ComposedEval": the depth -/

section Depth
variable [CommRing R] (φ : R →+* R)

/-- **Proposition "Cost of ComposedEval", depth, closed form with `ℓ_d`.**  For any chain
    reaching `Y = x^r` at depth `δ` (`u` at depth `≤ δ + 2`), the balanced recipe,
    `k = kOf M`, `g = gOf M`, `M = deg C = n'/d ≥ 2`, `d ≥ 1`:
    * the depth is exactly `δ + ⌈log₂ k⌉ + ⌈log₂ g⌉ + ℓ_d + 1`;
    * `⌈log₂(M+1)⌉ + ℓ_d + (δ+1) ≤ depth ≤ ⌈log₂ M⌉ + ℓ_d + (δ+2)`;
    * `ℓ_d ≤ 2⌈log₂ d⌉`, hence `depth ≤ ⌈log₂ M⌉ + 2⌈log₂ d⌉ + (δ+2)`. -/
theorem prop5_depth_closed {c : PowChain} {r s dY dU : ℕ} (hc : c.Reaches r s dY dU)
    (hdU : dU ≤ dY + 2) {M d : ℕ} (hM : 2 ≤ M) (hd : 1 ≤ d) (c1 cc : R) (q : ℕ → R)
    (x : DVal R) :
    ((composedEval (valOps φ) c bal (kOf M) (gOf M) d c1 cc q x).val).depth =
        x.depth + dY + Nat.clog 2 (kOf M) + Nat.clog 2 (gOf M) + Galois.orbSteps d + 1 ∧
      x.depth + Nat.clog 2 (M + 1) + Galois.orbSteps d + (dY + 1) ≤
        ((composedEval (valOps φ) c bal (kOf M) (gOf M) d c1 cc q x).val).depth ∧
      ((composedEval (valOps φ) c bal (kOf M) (gOf M) d c1 cc q x).val).depth ≤
        x.depth + Nat.clog 2 M + Galois.orbSteps d + (dY + 2) ∧
      Galois.orbSteps d ≤ 2 * Nat.clog 2 d ∧
      ((composedEval (valOps φ) c bal (kOf M) (gOf M) d c1 cc q x).val).depth ≤
        x.depth + Nat.clog 2 M + 2 * Nat.clog 2 d + (dY + 2) := by
  have hk := kOf_ge_two hM
  have hg := gOf_ge_two hM
  have ha : 1 ≤ Nat.clog 2 (kOf M) := Nat.clog_pos (by norm_num) hk
  have hb : 1 ≤ Nat.clog 2 (gOf M) := Nat.clog_pos (by norm_num) hg
  have h1 := clog_succ_le_clog_kOf_add_clog_gOf M
  have h2 := clog_kOf_add_clog_gOf_le hM
  have h3 := orbSteps_le_two_clog hd
  rw [composedEval_depth_bal φ hc hk hg hd (by omega) c1 cc q x]
  refine ⟨rfl, ?_, ?_, h3, ?_⟩ <;> omega

/-- **Proposition "Cost of ComposedEval", depth at `d = 2^ℓ`**: the paper's form
    `⌈log₂(n'/d)⌉ + ⌈log₂ d⌉ + O(1)` with explicit constants,
    `⌈log₂(M+1)⌉ + ⌈log₂ d⌉ + (δ+1) ≤ depth ≤ ⌈log₂ M⌉ + ⌈log₂ d⌉ + (δ+2)`. -/
theorem prop5_depth_two_pow {c : PowChain} {r s dY dU : ℕ} (hc : c.Reaches r s dY dU)
    (hdU : dU ≤ dY + 2) {M : ℕ} (hM : 2 ≤ M) (ℓ : ℕ) (c1 cc : R) (q : ℕ → R)
    (x : DVal R) :
    x.depth + Nat.clog 2 (M + 1) + Nat.clog 2 (2 ^ ℓ) + (dY + 1) ≤
        ((composedEval (valOps φ) c bal (kOf M) (gOf M) (2 ^ ℓ) c1 cc q x).val).depth ∧
      ((composedEval (valOps φ) c bal (kOf M) (gOf M) (2 ^ ℓ) c1 cc q x).val).depth ≤
        x.depth + Nat.clog 2 M + Nat.clog 2 (2 ^ ℓ) + (dY + 2) := by
  obtain ⟨-, h1, h2, -, -⟩ :=
    prop5_depth_closed φ hc hdU hM (Nat.one_le_two_pow (n := ℓ)) c1 cc q x
  rw [orbSteps_two_pow] at h1 h2
  rw [Nat.clog_pow 2 ℓ (by norm_num)]
  exact ⟨h1, h2⟩

end Depth

/-- `ℓ_{2^{j+1}−1} = 2j`. -/
theorem orbSteps_two_pow_pred (j : ℕ) : Galois.orbSteps (2 ^ (j + 1) - 1) = 2 * j := by
  induction j with
  | zero => simp [Galois.orbSteps]
  | succ j ih =>
      have hp : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
      have h1 : 1 ≤ 2 ^ (j + 1) - 1 := by
        have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
        have h3 := Nat.one_le_two_pow (n := j)
        omega
      have he : 2 ^ (j + 1 + 1) - 1 = 2 * (2 ^ (j + 1) - 1) + 1 := by omega
      rw [he, orbSteps_odd h1, orbSteps_even h1, ih]
      ring

/-- `ℓ_7 = 4 > 3 = ⌈log₂ 7⌉`. -/
theorem orbSteps_seven : Galois.orbSteps 7 = 4 ∧ Nat.clog 2 7 = 3 := by
  refine ⟨?_, by decide⟩
  have h := orbSteps_two_pow_pred 2
  norm_num at h
  exact h

/-- **`ℓ_d − ⌈log₂ d⌉` is unbounded.**  For every constant `cst` there is `d ≥ 1` with
    `ℓ_d > ⌈log₂ d⌉ + cst` (take `d = 2^{cst+3} − 1`). -/
theorem orbSteps_exceeds_clog (cst : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ Nat.clog 2 d + cst < Galois.orbSteps d := by
  refine ⟨2 ^ (cst + 2 + 1) - 1, ?_, ?_⟩
  · have h1 : 2 ^ (cst + 2 + 1) = 2 * 2 ^ (cst + 2) := by ring
    have h2 := Nat.one_le_two_pow (n := cst + 2)
    omega
  · rw [orbSteps_two_pow_pred]
    have h1 : Nat.clog 2 (2 ^ (cst + 2 + 1) - 1) ≤ Nat.clog 2 (2 ^ (cst + 2 + 1)) :=
      Nat.clog_mono_right 2 (Nat.sub_le _ _)
    rw [Nat.clog_pow 2 _ (by norm_num)] at h1
    omega

/-- **The depth of the program is not `⌈log₂(n'/d)⌉ + ⌈log₂ d⌉ + O(1)` for general `d`.**
    For every constant `cst` there is a slot degree `d` such that, for every chain,
    every `M = deg C ≥ 2` and every input, the depth of the balanced composed program
    exceeds `⌈log₂ M⌉ + ⌈log₂ d⌉ + cst`.  The paper's depth formula holds with `ℓ_d` in
    place of `⌈log₂ d⌉` (`prop5_depth_closed`), and as written at powers of two
    (`prop5_depth_two_pow`). -/
theorem prop5_depth_not_clog [CommRing R] (φ : R →+* R) (cst : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ (c : PowChain) (r s dY dU : ℕ), c.Reaches r s dY dU → dU ≤ dY + 2 →
      ∀ (M : ℕ), 2 ≤ M → ∀ (c1 cc : R) (q : ℕ → R) (x : DVal R),
        x.depth + Nat.clog 2 M + Nat.clog 2 d + cst <
          ((composedEval (valOps φ) c bal (kOf M) (gOf M) d c1 cc q x).val).depth := by
  obtain ⟨d, hd, h⟩ := orbSteps_exceeds_clog cst
  refine ⟨d, hd, fun c r s dY dU hc hdU M hM c1 cc q x => ?_⟩
  obtain ⟨-, h1, -, -, -⟩ := prop5_depth_closed φ hc hdU hM hd c1 cc q x
  have h2 : Nat.clog 2 M ≤ Nat.clog 2 (M + 1) := Nat.clog_mono_right 2 (by omega)
  omega

/-- **Proposition "Cost of ComposedEval", assembled** (with Lemma "Correctness").  Let
    `P = c₁X + X^{r−1}Q(X^r)`, `c·Orb_d(C) = Q + Γ·H`, `n' = d⌈n/d⌉`,
    `deg C ≤ n'/d = ⌈n/d⌉ ≥ 2`, `k = ⌈√(n'/d)⌉`, `g = ⌈(n'/d+1)/k⌉`, `n ≤ D/r`, `r ≥ 1`,
    `1 ≤ d ≤ D`.  For every `x` with `x^r` Frobenius-fixed and `Γ(x^r) = 0`, one program
    returns `P(x)` with at most `2√(D/(rd)) + (5/2)log₂ D + (|𝒞| + 6)` non-scalar
    multiplications and exactly `ℓ_d` automorphisms. -/
theorem prop5_assembled [CommRing R] (φ : R →+* R) {c : PowChain} {r dY dU : ℕ}
    (hc : c.Reaches r (r - 1) dY dU) {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {n d : ℕ}
    (hd : 1 ≤ d) (hM : 2 ≤ ceilDiv n d) {c1 cc : R} {P Q Γ H Cp : R[X]}
    (hP : P = C c1 * X + X ^ (r - 1) * expand R r Q)
    (hcoset : C cc * Galois.orbProd (mapRingHom φ) d Cp = Q + Γ * H)
    (hdeg : Cp.natDegree ≤ ceilDiv n d) (x : DVal R) (hx : φ (x.v ^ r) = x.v ^ r)
    (hΓ : Γ.eval (x.v ^ r) = 0) {D : ℝ} (hr : (1 : ℝ) ≤ r) (hn : (n : ℝ) ≤ D / r)
    (hdD : (d : ℝ) ≤ D) :
    ((composedEval (valOps φ) c rec (kOf (ceilDiv n d)) (gOf (ceilDiv n d)) d c1 cc
        Cp.coeff x).val).v = P.eval x.v ∧
      ((composedEval (valOps φ) c rec (kOf (ceilDiv n d)) (gOf (ceilDiv n d)) d c1 cc
        Cp.coeff x).mults : ℝ) ≤
        2 * Real.sqrt (D / (r * d)) + 5 / 2 * Real.logb 2 D + (c.len + 6) ∧
      (composedEval (valOps φ) c rec (kOf (ceilDiv n d)) (gOf (ceilDiv n d)) d c1 cc
        Cp.coeff x).auts = Galois.orbSteps d := by
  obtain ⟨h1, -, h3⟩ := composedEval_correct φ hc hrec (kOf_ge_two hM) (gOf_ge_two hM) hP
    hcoset (lt_of_le_of_lt hdeg (lt_kOf_mul_gOf _)) x hx hΓ
  exact ⟨h1, prop5_count_logD _ c rec hd hM c1 cc _ x hr hn hdD, h3⟩

/-! ## 3. Lemma "Character grading is degree reduction": every residue class -/

/-- The folded evaluation for the class `s ≡ 0`: `P = Q(X^r)`.  Power chain to
    `Y = x^r`, then Paterson–Stockmeyer on `Q` at `Y`; there is no assembly product. -/
def foldedEval (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g : ℕ) (q : ℕ → R)
    (x : V) : Counted V := do
  let regs ← runChain O x c.steps [x]
  psEval O rec k g q (regs.getD c.iY x)

/-- Count of the folded evaluation: `|𝒞| + ((k−2) + ⌈log₂ g⌉ + (g−1))`. -/
theorem foldedEval_mults (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g : ℕ)
    (q : ℕ → R) (x : V) (hg : 2 ≤ g) :
    (foldedEval O c rec k g q x).mults = c.len + ((k - 2) + Nat.clog 2 g + (g - 1)) := by
  simp only [foldedEval, Counted.bind_mults, runChain_mults, psEval_mults O rec k g q _ hg,
    PowChain.len]

theorem foldedEval_auts (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g : ℕ)
    (q : ℕ → R) (x : V) : (foldedEval O c rec k g q x).auts = 0 := by
  simp only [foldedEval, Counted.bind_auts, runChain_auts, psEval_auts]

/-- Value of the folded evaluation: `Q(x^r)`, i.e. `P(x)` for `P = Q(X^r)`. -/
theorem foldedEval_eval [CommRing R] (φ : R →+* R) {c : PowChain} {r dY : ℕ}
    (hY : (chainSem c.steps).getD c.iY (1, 0) = (r, dY)) {rec : ℕ → ℕ × ℕ}
    (hrec : ValidRec rec) {k g : ℕ} (hk : 2 ≤ k) (hg : 1 ≤ g) (Q : R[X])
    (hQ : Q.natDegree < k * g) (x : DVal R) :
    ((foldedEval (valOps φ) c rec k g Q.coeff x).val).v = (expand R r Q).eval x.v := by
  have hYv := (runChain_get φ x c.steps c.iY).1
  simp only [hY] at hYv
  simp only [foldedEval, Counted.bind_val]
  rw [psEval_val_poly φ hrec hk hg Q hQ, hYv, expand_eval]

/-- The sequential chain reaches `Y = x^r` for every `r ≥ 1`. -/
theorem seqChain_reachesY {r : ℕ} (hr : 1 ≤ r) :
    (chainSem (seqChain r).steps).getD (seqChain r).iY (1, 0) = (r, r - 1) := by
  have h := chainSem_seq_getD (n := r - 1) (i := r - 1) le_rfl
  simp only [seqChain]
  rw [h]
  congr 1
  omega

/-- **Lemma "Character grading is degree reduction", evaluation for the class
    `s ≡ 0 (mod r)`.**  For `P = Q(X^r)`, the sequential chain, a valid recipe and PS
    parameters `k ≥ 2`, `g ≥ 2` with `natDegree Q < k·g`, the folded program returns
    `P(x)` in exactly `(r−1) + ((k−2) + ⌈log₂ g⌉ + (g−1))` non-scalar multiplications
    (one less than the classes `s ≢ 0`: no assembly product) and no automorphism. -/
theorem isotypic_eval_zero [CommRing R] (φ : R →+* R) {r : ℕ} (hr : 1 ≤ r)
    {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g)
    {P Q : R[X]} (hP : P = expand R r Q) (hQ : Q.natDegree < k * g) (x : DVal R) :
    ((foldedEval (valOps φ) (seqChain r) rec k g Q.coeff x).val).v = P.eval x.v ∧
      (foldedEval (valOps φ) (seqChain r) rec k g Q.coeff x).mults =
        (r - 1) + ((k - 2) + Nat.clog 2 g + (g - 1)) ∧
      (foldedEval (valOps φ) (seqChain r) rec k g Q.coeff x).auts = 0 := by
  refine ⟨?_, ?_, foldedEval_auts _ _ _ _ _ _ _⟩
  · rw [foldedEval_eval φ (seqChain_reachesY hr) hrec hk (by omega) Q hQ x, hP]
  · rw [foldedEval_mults _ _ _ _ _ _ _ hg, seqChain_len]

/-- The evaluator of Lemma "Character grading is degree reduction" for an arbitrary
    character exponent `s`: the folded program when `s ≡ 0 (mod r)`, the factored program
    with assembly power `x^{s mod r}` otherwise. -/
def isotypicEval [Zero R] (O : Ops R V) (rec : ℕ → ℕ × ℕ) (r s k g : ℕ) (q : ℕ → R)
    (x : V) : Counted V :=
  if s % r = 0 then foldedEval O (seqChain r) rec k g q x
  else factoredEval O (seqChainAt r (s % r)) rec k g 0 q x

/-- **Lemma "Character grading is degree reduction", evaluation, every residue class.**
    For `P = X^{s mod r}·Q(X^r)`, `r ≥ 1`, any `s`, a valid recipe and PS parameters
    `k ≥ 2`, `g ≥ 2` with `natDegree Q < k·g`: the program `isotypicEval` returns `P(x)`,
    uses at most `(r−1) + ((k−2) + ⌈log₂ g⌉ + (g−1)) + 1` non-scalar multiplications
    (exactly one less when `s ≡ 0`), and no automorphism. -/
theorem isotypic_eval_all [CommRing R] (φ : R →+* R) {r : ℕ} (hr : 1 ≤ r) (s : ℕ)
    {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g)
    {P Q : R[X]} (hP : P = X ^ (s % r) * expand R r Q) (hQ : Q.natDegree < k * g)
    (x : DVal R) :
    ((isotypicEval (valOps φ) rec r s k g Q.coeff x).val).v = P.eval x.v ∧
      (isotypicEval (valOps φ) rec r s k g Q.coeff x).mults ≤
        (r - 1) + ((k - 2) + Nat.clog 2 g + (g - 1)) + 1 ∧
      (s % r = 0 → (isotypicEval (valOps φ) rec r s k g Q.coeff x).mults =
        (r - 1) + ((k - 2) + Nat.clog 2 g + (g - 1))) ∧
      (s % r ≠ 0 → (isotypicEval (valOps φ) rec r s k g Q.coeff x).mults =
        (r - 1) + ((k - 2) + Nat.clog 2 g + (g - 1)) + 1) ∧
      (isotypicEval (valOps φ) rec r s k g Q.coeff x).auts = 0 := by
  by_cases h0 : s % r = 0
  · have hP' : P = expand R r Q := by rw [hP, h0, pow_zero, one_mul]
    obtain ⟨h1, h2, h3⟩ := isotypic_eval_zero φ hr hrec hk hg hP' hQ x
    simp only [isotypicEval, if_pos h0]
    exact ⟨h1, by omega, fun _ => h2, fun h => absurd h0 h, h3⟩
  · have hsr : s % r < r := Nat.mod_lt _ (by omega)
    obtain ⟨h1, h2⟩ := isotypic_eval φ (seqChainAt_reaches (by omega) hsr) hrec hk hg hP hQ x
    rw [seqChainAt_len] at h2
    simp only [isotypicEval, if_neg h0]
    exact ⟨h1, by omega, fun h => absurd h h0, fun _ => h2,
      factoredEval_auts _ _ _ _ _ _ _ _⟩

/-- **Lemma "Character grading is degree reduction", in full.**  Over a field, let
    `σ_A P = A^s P` (that is `P(AX) = A^s·P(X)`) with `A` of exact order `r`, `s`
    arbitrary.  Put `Q = residueQuot r (s mod r) P`, `D = deg P`, `m = max (deg Q) 2`.
    Then
    1. `P = X^{s mod r}·Q(X^r)`;
    2. `deg Q ≤ D / r`;
    3. the program `isotypicEval` with `k = kOf m`, `g = gOf m` returns `P(x)`;
    4. it uses at most `(r−1) + 2√B + log₂(√B + 2) + 2` non-scalar multiplications with
       `B = max (D/r) 2`, i.e. `2√(D/r) + O(r + log D)`, for every residue class of `s`,
       including `s ≡ 0 (mod r)`. -/
theorem lemma9_full {K : Type u} [Field K] (φ : K →+* K) {A : K} {r : ℕ} (hAr : A ^ r = 1)
    (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) (s : ℕ) (P : K[X])
    (hcov : P.comp (C A * X) = C (A ^ s) * P) {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec)
    (x : DVal K) :
    P = X ^ (s % r) * expand K r (residueQuot r (s % r) P) ∧
      (residueQuot r (s % r) P).natDegree ≤ P.natDegree / r ∧
      ((isotypicEval (valOps φ) rec r s
          (kOf (max (residueQuot r (s % r) P).natDegree 2))
          (gOf (max (residueQuot r (s % r) P).natDegree 2))
          (residueQuot r (s % r) P).coeff x).val).v = P.eval x.v ∧
      ((isotypicEval (valOps φ) rec r s
          (kOf (max (residueQuot r (s % r) P).natDegree 2))
          (gOf (max (residueQuot r (s % r) P).natDegree 2))
          (residueQuot r (s % r) P).coeff x).mults : ℝ) ≤
        ((r : ℝ) - 1) + 2 * Real.sqrt (max ((P.natDegree : ℝ) / r) 2) +
          Real.logb 2 (Real.sqrt (max ((P.natDegree : ℝ) / r) 2) + 2) + 2 := by
  obtain ⟨hfac, hdeg⟩ := isotypic_factor hAr hord hr s P hcov
  have hm : 2 ≤ max (residueQuot r (s % r) P).natDegree 2 := le_max_right _ _
  have hQ : (residueQuot r (s % r) P).natDegree <
      kOf (max (residueQuot r (s % r) P).natDegree 2) *
        gOf (max (residueQuot r (s % r) P).natDegree 2) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_kOf_mul_gOf _)
  obtain ⟨h1, h2, -, -, -⟩ := isotypic_eval_all φ hr s hrec (kOf_ge_two hm) (gOf_ge_two hm)
    hfac hQ x
  refine ⟨hfac, hdeg, h1, ?_⟩
  have h3 : ((max (residueQuot r (s % r) P).natDegree 2 : ℕ) : ℝ) ≤
      max ((P.natDegree : ℝ) / r) 2 := by
    rw [Nat.cast_max]
    refine max_le_max ?_ (by norm_num)
    exact le_trans (by exact_mod_cast hdeg) Nat.cast_div_le
  have h4 := foldedCount_le (r - 1) hm h3
  have h5 : ((isotypicEval (valOps φ) rec r s
      (kOf (max (residueQuot r (s % r) P).natDegree 2))
      (gOf (max (residueQuot r (s % r) P).natDegree 2))
      (residueQuot r (s % r) P).coeff x).mults : ℝ) ≤
      (foldedCount (r - 1) (max (residueQuot r (s % r) P).natDegree 2) : ℝ) := by
    exact_mod_cast h2
  rw [Nat.cast_sub hr, Nat.cast_one] at h4
  linarith

end ClauseComposed
