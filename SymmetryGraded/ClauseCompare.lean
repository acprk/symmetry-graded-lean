/-
  ClauseCompare.lean

  The comparison clauses of

    Theorem "Factored order-r evaluation"            ("a factor √r below the generic")
    Proposition "Order-six evaluation cost"          ("√6 over generic, √(3/2) beyond
                                                       order four; on the box closure the
                                                       leading term of order four, ρ = 4")
    Proposition "The evaluator spends ρ"             ("the gain is √ρ")
    Proposition "Depth of the factored evaluation"   ("= ⌈log₂ deg Q⌉ + O(1)", and the
                                                       comparison with generic PS)

  of "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping", stated on the
  counted programs `CountedEval.factoredEval` and `ClauseBounds.genericEval` (generic
  Paterson–Stockmeyer on `P` itself, same `psEval`, same parameter rule `kOf`/`gOf`).
  No unproved placeholders.

  Each comparison is given in two forms:
  * explicit two-sided inequalities between the two counts, valid for every size;
  * the limit of the ratio of the two counts (`Filter.Tendsto … (𝓝 √r)`), which is the
    exact meaning of "a factor √r in the leading term".
-/
import Mathlib
import SymmetryGraded.ClauseBounds

namespace ClauseCompare

open BGVNoise CountedEval ClauseBounds Filter Topology Polynomial

universe u

variable {R : Type u} {V : Type u}

/-! ## 1. Numbers: the gain `√ρ` -/

/-- Leading terms: `2√T = √ρ · 2√(T/ρ)`. -/
theorem leading_gain {T ρ : ℝ} (hρ : 0 < ρ) :
    2 * Real.sqrt T = Real.sqrt ρ * (2 * Real.sqrt (T / ρ)) := by
  have h : T = ρ * (T / ρ) := by field_simp
  conv_lhs => rw [h, Real.sqrt_mul hρ.le]
  ring

/-- The ratio of the leading term at `ρ = 1` to the leading term at `ρ` is `√ρ`. -/
theorem leading_gain_div {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) :
    2 * Real.sqrt (T / 1) / (2 * Real.sqrt (T / ρ)) = Real.sqrt ρ := by
  have h1 : 0 < Real.sqrt (T / ρ) := Real.sqrt_pos.mpr (div_pos hT hρ)
  rw [div_one, leading_gain (T := T) hρ]
  field_simp

/-- Gain at least `√ρ`, up to the lower-order terms:
    `√ρ·(C − (|𝒞| + log₂(√(T/ρ)+2) + 2)) ≤ G + 2`. -/
theorem gain_ge {len m T : ℕ} {ρ : ℝ} (hm : 2 ≤ m) (hT : 3 ≤ T) (hρ : 0 < ρ)
    (hdeg : (m : ℝ) ≤ T / ρ) :
    Real.sqrt ρ * ((foldedCount len m : ℝ) -
        (len + Real.logb 2 (Real.sqrt ((T : ℝ) / ρ) + 2) + 2)) ≤ (genericCount T : ℝ) + 2 := by
  have h1 := foldedCount_le len hm hdeg
  have h2 := genericCount_ge hT
  have h3 := leading_gain (T := (T : ℝ)) hρ
  have h4 : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg _
  have h5 : Real.sqrt ρ * ((foldedCount len m : ℝ) -
      (len + Real.logb 2 (Real.sqrt ((T : ℝ) / ρ) + 2) + 2)) ≤
      Real.sqrt ρ * (2 * Real.sqrt ((T : ℝ) / ρ)) :=
    mul_le_mul_of_nonneg_left (by linarith) h4
  linarith

/-- Gain at most `√ρ`, up to the lower-order terms:
    `G ≤ √ρ·(C − |𝒞| + 2) + log₂(√T+2) + 1`. -/
theorem gain_le {len m T : ℕ} {ρ : ℝ} (hm : 2 ≤ m) (hT : 2 ≤ T) (hρ : 0 < ρ)
    (hdeg : (T : ℝ) / ρ ≤ m + 2) :
    (genericCount T : ℝ) ≤ Real.sqrt ρ * ((foldedCount len m : ℝ) - len + 2) +
      Real.logb 2 (Real.sqrt T + 2) + 1 := by
  have h1 := foldedCount_ge len hm hdeg
  have h2 := genericCount_le hT
  have h3 := leading_gain (T := (T : ℝ)) hρ
  have h4 : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg _
  have h5 : Real.sqrt ρ * (2 * Real.sqrt ((T : ℝ) / ρ)) ≤
      Real.sqrt ρ * ((foldedCount len m : ℝ) - len + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) h4
  linarith

/-- **Limit of the gain (numbers).**  Along any family with `|T| → ∞`,
    `deg Q ≤ |Ω|/r ≤ deg Q + 2`, `|Ω| ≤ r|T|` and `ρ = r|T|/|Ω| → ρ∞ > 0`, the ratio
    generic count / factored count tends to `√ρ∞`. -/
theorem count_ratio_tendsto {ι : Type*} {l : Filter ι} (len : ℕ) {r : ℝ} (hr : 0 < r)
    {T m : ι → ℕ} {Ω : ι → ℝ} {ρ' : ℝ} (hρ : 0 < ρ')
    (hT : Tendsto (fun i => (T i : ℝ)) l atTop) (hm : ∀ i, 2 ≤ m i) (hΩ : ∀ i, 0 < Ω i)
    (hΩT : ∀ i, Ω i ≤ r * T i) (hup : ∀ i, (m i : ℝ) ≤ Ω i / r)
    (hlo : ∀ i, Ω i / r ≤ m i + 2)
    (hlim : Tendsto (fun i => PSCount.rho r (T i) (Ω i)) l (𝓝 ρ')) :
    Tendsto (fun i => (genericCount (T i) : ℝ) / (foldedCount len (m i) : ℝ)) l
      (𝓝 (Real.sqrt ρ')) := by
  refine tendsto_ratio_sqrt (B₁ := fun i => (T i : ℝ)) (B₂ := fun i => Ω i / r)
    (K := (len : ℝ) + 2) hρ hT (Eventually.of_forall (fun i => div_pos (hΩ i) hr))
    (Eventually.of_forall (fun i => ?_)) (hlim.congr (fun i => ?_)) ?_
    (Eventually.of_forall (fun i => ?_))
  · rw [div_le_iff₀ hr]
    have := hΩT i
    linarith
  · have h1 := (hΩ i).ne'
    unfold PSCount.rho
    field_simp
  · filter_upwards [hT.eventually_ge_atTop 3] with i hi
    have h3 : 3 ≤ T i := by exact_mod_cast hi
    have h4 := genericCount_abs h3
    have h5 : (0 : ℝ) ≤ len := Nat.cast_nonneg len
    linarith
  · have h4 := foldedCount_abs len (hm i) (hup i) (hlo i)
    linarith

/-! ## 2. Proposition "The evaluator spends ρ": the gain is `√ρ` -/

/-- **Proposition "The evaluator spends ρ", the gain clause, explicit form.**
    Let the factored program run on the closure `Ω` (`deg Q = m ≤ |Ω|/r`) and the generic
    program on `T` (degree `|T| − 1`), and let `ρ = r|T|/|Ω|`.  Then
    * `√ρ · (C − (|𝒞| + log₂(√(|T|/ρ)+2) + 2)) ≤ G + 2`, and
    * if moreover `|Ω|/r ≤ m + 2` (the paper's `deg Q = ⌈(|Ω|−1)/r⌉ − 1`), then
      `G ≤ √ρ · (C − |𝒞| + 2) + log₂(√|T|+2) + 1`,
    where `C`, `G` are the numbers of non-scalar multiplications of the two programs.
    So `G = √ρ·C` up to an additive `O(√ρ·(|𝒞| + log |T|))`. -/
theorem evaluator_gain_sqrt_rho (O : Ops R V) (c : PowChain) (rec rec' : ℕ → ℕ × ℕ)
    {m T : ℕ} (hm : 2 ≤ m) (hT : 3 ≤ T) (c1 : R) (q q' : ℕ → R) (x x' : V) {r Ω : ℝ}
    (hr : 0 < r) (hΩ : 0 < Ω) (hdeg : (m : ℝ) ≤ Ω / r) :
    Real.sqrt (PSCount.rho r T Ω) *
        (((factoredEval O c rec (kOf m) (gOf m) c1 q x).mults : ℝ) -
          (c.len + Real.logb 2 (Real.sqrt ((T : ℝ) / PSCount.rho r T Ω) + 2) + 2)) ≤
        ((genericEval O rec' (T - 1) q' x').mults : ℝ) + 2 ∧
      (Ω / r ≤ m + 2 →
        ((genericEval O rec' (T - 1) q' x').mults : ℝ) ≤
          Real.sqrt (PSCount.rho r T Ω) *
            (((factoredEval O c rec (kOf m) (gOf m) c1 q x).mults : ℝ) - c.len + 2) +
          Real.logb 2 (Real.sqrt T + 2) + 1) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hρ : 0 < PSCount.rho r T Ω := div_pos (mul_pos hr hTpos) hΩ
  have e := PSCount.div_r_eq_div_rho hr hTpos hΩ
  rw [factoredEval_mults_folded O c rec hm, genericEval_mults_card O rec' hT]
  rw [e] at hdeg
  refine ⟨gain_ge hm hT hρ hdeg, fun h => ?_⟩
  rw [e] at h
  exact gain_le hm (by omega) hρ h

/-- **Proposition "The evaluator spends ρ", the gain clause, limit form.**  Along any
    family of instances with `|T| → ∞`, `deg Q ≤ |Ω|/r ≤ deg Q + 2`, `|Ω| ≤ r|T|` and
    effective order `ρ = r|T|/|Ω| → ρ∞ > 0`:
    (multiplications of generic PS on `T`) / (multiplications of the factored program
    on `Ω`) `→ √ρ∞`. -/
theorem evaluator_gain_tendsto {ι : Type*} {l : Filter ι} (O : Ops R V) (c : PowChain)
    (rec rec' : ℕ → ℕ × ℕ) (c1 : R) (q q' : ι → ℕ → R) (x x' : ι → V) {r : ℝ} (hr : 0 < r)
    {T m : ι → ℕ} {Ω : ι → ℝ} {ρ' : ℝ} (hρ : 0 < ρ')
    (hT : Tendsto (fun i => (T i : ℝ)) l atTop) (hm : ∀ i, 2 ≤ m i) (hΩ : ∀ i, 0 < Ω i)
    (hΩT : ∀ i, Ω i ≤ r * T i) (hup : ∀ i, (m i : ℝ) ≤ Ω i / r)
    (hlo : ∀ i, Ω i / r ≤ m i + 2)
    (hlim : Tendsto (fun i => PSCount.rho r (T i) (Ω i)) l (𝓝 ρ')) :
    Tendsto (fun i => ((genericEval O rec' (T i - 1) (q' i) (x' i)).mults : ℝ) /
        ((factoredEval O c rec (kOf (m i)) (gOf (m i)) c1 (q i) (x i)).mults : ℝ)) l
      (𝓝 (Real.sqrt ρ')) := by
  refine (count_ratio_tendsto c.len hr hρ hT hm hΩ hΩT hup hlo hlim).congr' ?_
  filter_upwards [hT.eventually_ge_atTop 3] with i hi
  have h3 : 3 ≤ T i := by exact_mod_cast hi
  rw [genericEval_mults_card O rec' h3, factoredEval_mults_folded O c rec (hm i)]

/-- The paper's "`+ O(1)`" in Proposition "The evaluator spends ρ" is not attainable by
    this evaluator: for every constant `c` there is a degree `m = deg Q ≥ 2` at which the
    factored program (any chain, any recipe) uses more than `2√(m+2) + c`
    multiplications, while `|Ω|/r ≤ m + 2`.  The additive term is `Θ(log)`. -/
theorem evaluator_additive_term_unbounded (cst : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) (c1 : R)
      (q : ℕ → R) (x : V) (B : ℝ), B ≤ (m : ℝ) + 2 →
      2 * Real.sqrt B + cst <
        ((factoredEval O c rec (kOf m) (gOf m) c1 q x).mults : ℝ) := by
  obtain ⟨m, hm, h⟩ := psCount_additive_unbounded cst
  refine ⟨m, hm, fun O c rec c1 q x B hB => ?_⟩
  rw [factoredEval_mults_folded O c rec hm]
  have h1 : Real.sqrt B ≤ Real.sqrt ((m : ℝ) + 2) := Real.sqrt_le_sqrt hB
  have h2 : (0 : ℝ) ≤ c.len := Nat.cast_nonneg _
  unfold foldedCount
  push_cast
  linarith

/-! ## 3. Theorem "Factored order-r evaluation": a factor `√r` below generic -/

/-- `deg (c₁X + X^{r−1}Q(X^r)) ≤ r(deg Q + 1) − 1`. -/
theorem natDegree_folded_le [CommRing R] {r : ℕ} (hr : 2 ≤ r) (c1 : R) (Q : R[X]) :
    (C c1 * X + X ^ (r - 1) * expand R r Q).natDegree ≤ r * (Q.natDegree + 1) - 1 := by
  have hmul : r * (Q.natDegree + 1) = Q.natDegree * r + r := by ring
  apply natDegree_add_le_of_degree_le
  · refine le_trans (natDegree_C_mul_le c1 X) (le_trans natDegree_X_le ?_)
    omega
  · refine le_trans natDegree_mul_le ?_
    have h1 : (X ^ (r - 1) : R[X]).natDegree ≤ r - 1 := natDegree_X_pow_le _
    have h2 : (expand R r Q).natDegree = Q.natDegree * r := natDegree_expand r Q
    omega

section Thm9
variable [CommRing R] (φ : R →+* R)

/-- **Factored versus generic, on the same polynomial, any chain.**  Let
    `P = c₁X + X^{r−1}Q(X^r)`, `deg Q = m ≥ 2`, and let `N ≥ r(m+1)` (so `deg P ≤ N − 1`;
    `N = |S_A|`).  With a chain reaching `x^r` and `x^{r−1}`:
    1. the factored program (parameters `kOf m`, `gOf m`) returns `P(x)`;
    2. generic Paterson–Stockmeyer for degree `N − 1` (parameters `kOf (N−1)`,
       `gOf (N−1)`) returns `P(x)`;
    3. `√r · (C − (|𝒞| + log₂(√(N/r)+2) + 2)) ≤ G + 2`;
    4. if `N ≤ r(m+2)` then `G ≤ √r · (C − |𝒞| + 2) + log₂(√N+2) + 1`,
    where `C`, `G` are the multiplication counts of the two programs. -/
theorem factored_vs_generic {c : PowChain} {r dY dU : ℕ} (hc : c.Reaches r (r - 1) dY dU)
    (hr : 2 ≤ r) {rec rec' : ℕ → ℕ × ℕ} (hrec : ValidRec rec) (hrec' : ValidRec rec')
    (c1 : R) (Q : R[X]) (hm : 2 ≤ Q.natDegree) {N : ℕ} (hN : r * (Q.natDegree + 1) ≤ N)
    (x : DVal R) :
    ((factoredEval (valOps φ) c rec (kOf Q.natDegree) (gOf Q.natDegree) c1 Q.coeff x).val).v =
        (C c1 * X + X ^ (r - 1) * expand R r Q).eval x.v ∧
      ((genericEval (valOps φ) rec' (N - 1)
          (C c1 * X + X ^ (r - 1) * expand R r Q).coeff x).val).v =
        (C c1 * X + X ^ (r - 1) * expand R r Q).eval x.v ∧
      Real.sqrt r *
          (((factoredEval (valOps φ) c rec (kOf Q.natDegree) (gOf Q.natDegree) c1 Q.coeff
              x).mults : ℝ) -
            (c.len + Real.logb 2 (Real.sqrt ((N : ℝ) / r) + 2) + 2)) ≤
        ((genericEval (valOps φ) rec' (N - 1)
          (C c1 * X + X ^ (r - 1) * expand R r Q).coeff x).mults : ℝ) + 2 ∧
      (N ≤ r * (Q.natDegree + 2) →
        ((genericEval (valOps φ) rec' (N - 1)
          (C c1 * X + X ^ (r - 1) * expand R r Q).coeff x).mults : ℝ) ≤
          Real.sqrt r *
            (((factoredEval (valOps φ) c rec (kOf Q.natDegree) (gOf Q.natDegree) c1 Q.coeff
              x).mults : ℝ) - c.len + 2) +
          Real.logb 2 (Real.sqrt N + 2) + 1) := by
  have hk := kOf_ge_two hm
  have hg := gOf_ge_two hm
  have h6 : 2 * 3 ≤ r * (Q.natDegree + 1) := Nat.mul_le_mul hr (by omega)
  have hN3 : 3 ≤ N := by omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hmul : r * (Q.natDegree + 1) = Q.natDegree * r + r := by ring
  have hdeg : (Q.natDegree : ℝ) ≤ (N : ℝ) / r := by
    rw [le_div_iff₀ hrpos]
    have : Q.natDegree * r ≤ N := by omega
    exact_mod_cast this
  refine ⟨factoredEval_eval φ hc hrec hk (by omega) c1 Q (lt_kOf_mul_gOf _) x,
    genericEval_eval φ hrec' (by omega) _
      (le_trans (natDegree_folded_le hr c1 Q) (by omega)) x, ?_, ?_⟩
  · rw [factoredEval_mults_folded _ c rec hm, genericEval_mults_card _ rec' hN3]
    exact gain_ge hm hN3 hrpos hdeg
  · intro hN2
    rw [factoredEval_mults_folded _ c rec hm, genericEval_mults_card _ rec' hN3]
    refine gain_le hm (by omega) hrpos ?_
    rw [div_le_iff₀ hrpos]
    have : N ≤ (Q.natDegree + 2) * r := by rw [mul_comm]; exact hN2
    exact_mod_cast this

/-- **Theorem "Factored order-r evaluation", comparison clause, explicit form**
    (sequential chain, `|𝒞| = r − 1`, every `r ≥ 2`).  For `P = c₁X + X^{r−1}Q(X^r)`,
    `deg Q = m ≥ 2`, `|S_A| = N ≥ r(m+1)`: both programs return `P(x)`, and their
    multiplication counts `C_r` (factored) and `G` (generic PS at degree `N − 1`) satisfy
    `√r·(C_r − ((r−1) + log₂(√(N/r)+2) + 2)) ≤ G + 2`, and, when `N ≤ r(m+2)`,
    `G ≤ √r·(C_r − (r−1) + 2) + log₂(√N+2) + 1`. -/
theorem thm9_factor_sqrt_r {r : ℕ} (hr : 2 ≤ r) {rec rec' : ℕ → ℕ × ℕ}
    (hrec : ValidRec rec) (hrec' : ValidRec rec') (c1 : R) (Q : R[X])
    (hm : 2 ≤ Q.natDegree) {N : ℕ} (hN : r * (Q.natDegree + 1) ≤ N) (x : DVal R) :
    ((factoredEval (valOps φ) (seqChain r) rec (kOf Q.natDegree) (gOf Q.natDegree) c1
        Q.coeff x).val).v = (C c1 * X + X ^ (r - 1) * expand R r Q).eval x.v ∧
      ((genericEval (valOps φ) rec' (N - 1)
          (C c1 * X + X ^ (r - 1) * expand R r Q).coeff x).val).v =
        (C c1 * X + X ^ (r - 1) * expand R r Q).eval x.v ∧
      Real.sqrt r *
          (((factoredEval (valOps φ) (seqChain r) rec (kOf Q.natDegree) (gOf Q.natDegree) c1
              Q.coeff x).mults : ℝ) -
            ((r : ℝ) - 1 + Real.logb 2 (Real.sqrt ((N : ℝ) / r) + 2) + 2)) ≤
        ((genericEval (valOps φ) rec' (N - 1)
          (C c1 * X + X ^ (r - 1) * expand R r Q).coeff x).mults : ℝ) + 2 ∧
      (N ≤ r * (Q.natDegree + 2) →
        ((genericEval (valOps φ) rec' (N - 1)
          (C c1 * X + X ^ (r - 1) * expand R r Q).coeff x).mults : ℝ) ≤
          Real.sqrt r *
            (((factoredEval (valOps φ) (seqChain r) rec (kOf Q.natDegree) (gOf Q.natDegree)
              c1 Q.coeff x).mults : ℝ) - ((r : ℝ) - 1) + 2) +
          Real.logb 2 (Real.sqrt N + 2) + 1) := by
  have h := factored_vs_generic φ (seqChain_reaches hr) hr hrec hrec' c1 Q hm hN x
  rw [seqChain_len, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h
  exact h

end Thm9

/-- **Theorem "Factored order-r evaluation", comparison clause, limit form: "a factor
    `√r` below the generic".**  Fix `r ≥ 2` and a chain.  Along any family of instances
    with `|S_A| = N → ∞` and `r·deg Q ≤ N ≤ r·(deg Q + 2)`,
    (multiplications of generic PS at degree `N − 1`) / (multiplications of the factored
    program) `→ √r`. -/
theorem thm9_ratio_tendsto {ι : Type*} {l : Filter ι} (O : Ops R V) (c : PowChain)
    (rec rec' : ℕ → ℕ × ℕ) (c1 : R) (q q' : ι → ℕ → R) (x x' : ι → V) {r : ℕ} (hr : 2 ≤ r)
    {N m : ι → ℕ} (hN : Tendsto (fun i => (N i : ℝ)) l atTop) (hm : ∀ i, 2 ≤ m i)
    (hup : ∀ i, r * m i ≤ N i) (hlo : ∀ i, N i ≤ r * (m i + 2)) :
    Tendsto (fun i => ((genericEval O rec' (N i - 1) (q' i) (x' i)).mults : ℝ) /
        ((factoredEval O c rec (kOf (m i)) (gOf (m i)) c1 (q i) (x i)).mults : ℝ)) l
      (𝓝 (Real.sqrt r)) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hNpos : ∀ i, (0 : ℝ) < N i := by
    intro i
    have h1 : 2 * 2 ≤ r * m i := Nat.mul_le_mul hr (hm i)
    have h2 := hup i
    exact_mod_cast (by omega : 0 < N i)
  refine evaluator_gain_tendsto O c rec rec' c1 q q' x x' (r := (r : ℝ))
    (Ω := fun i => (N i : ℝ)) hrpos hrpos hN hm hNpos (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (tendsto_const_nhds.congr (fun i => (PSCount.rho_stable (hNpos i)).symm))
  · have h1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have h2 := (hNpos i).le
    nlinarith
  · rw [le_div_iff₀ hrpos]
    have : m i * r ≤ N i := by rw [mul_comm]; exact hup i
    exact_mod_cast this
  · rw [div_le_iff₀ hrpos]
    have : N i ≤ (m i + 2) * r := by rw [mul_comm]; exact hlo i
    exact_mod_cast this

/-! ## 4. Proposition "Order-six evaluation cost": `√6`, `√(3/2)`, and the box closure -/

section Prop3
variable [CommRing R] (φ : R →+* R)

/-- **Proposition "Order-six evaluation cost", "a factor `√6` over generic evaluation",
    explicit form.**  With the chain `𝒞₆` (`|𝒞₆| = 4`), `P = c₁X + X⁵Q(X⁶)`,
    `deg Q = m ≥ 2`, `|S_A| = N ≥ 6(m+1)`: both programs return `P(x)`,
    `√6·(C₆ − (4 + log₂(√(N/6)+2) + 2)) ≤ G + 2`, and, when `N ≤ 6(m+2)`,
    `G ≤ √6·(C₆ − 2) + log₂(√N+2) + 1`. -/
theorem prop3_sqrt_six {rec rec' : ℕ → ℕ × ℕ} (hrec : ValidRec rec) (hrec' : ValidRec rec')
    (c1 : R) (Q : R[X]) (hm : 2 ≤ Q.natDegree) {N : ℕ} (hN : 6 * (Q.natDegree + 1) ≤ N)
    (x : DVal R) :
    ((factoredEval (valOps φ) chain6 rec (kOf Q.natDegree) (gOf Q.natDegree) c1
        Q.coeff x).val).v = (C c1 * X + X ^ 5 * expand R 6 Q).eval x.v ∧
      ((genericEval (valOps φ) rec' (N - 1)
          (C c1 * X + X ^ 5 * expand R 6 Q).coeff x).val).v =
        (C c1 * X + X ^ 5 * expand R 6 Q).eval x.v ∧
      Real.sqrt 6 *
          (((factoredEval (valOps φ) chain6 rec (kOf Q.natDegree) (gOf Q.natDegree) c1
              Q.coeff x).mults : ℝ) -
            (4 + Real.logb 2 (Real.sqrt ((N : ℝ) / 6) + 2) + 2)) ≤
        ((genericEval (valOps φ) rec' (N - 1)
          (C c1 * X + X ^ 5 * expand R 6 Q).coeff x).mults : ℝ) + 2 ∧
      (N ≤ 6 * (Q.natDegree + 2) →
        ((genericEval (valOps φ) rec' (N - 1)
          (C c1 * X + X ^ 5 * expand R 6 Q).coeff x).mults : ℝ) ≤
          Real.sqrt 6 *
            (((factoredEval (valOps φ) chain6 rec (kOf Q.natDegree) (gOf Q.natDegree)
              c1 Q.coeff x).mults : ℝ) - 4 + 2) +
          Real.logb 2 (Real.sqrt N + 2) + 1) := by
  have h := factored_vs_generic φ (r := 6) chain6_reaches (by norm_num) hrec hrec' c1 Q hm
    hN x
  simp only [chain6_len, Nat.cast_ofNat, Nat.reduceSub] at h
  exact h

end Prop3

/-- `2√(N/4) = √(3/2) · 2√(N/6)`. -/
theorem six_vs_four_leading (N : ℝ) :
    2 * Real.sqrt (N / 4) = Real.sqrt (3 / 2) * (2 * Real.sqrt (N / 6)) := by
  have h : N / 4 = 3 / 2 * (N / 6) := by ring
  rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  ring

/-- **Proposition "Order-six evaluation cost", "`√(3/2)` beyond order four", explicit
    form.**  On a region of `N` points stable under both orders, let `C₆` be the count of
    the order-six program (chain `𝒞₆`, `deg Q₆ = m₆`) and `C₄` that of the order-four
    program (chain `𝒞₄`, `deg Q₄ = m₄`).  Then
    * `6m₆ ≤ N ≤ 4(m₄+2) ⟹ √(3/2)·(C₆ − (4 + log₂(√(N/6)+2) + 2)) ≤ C₄ − 1`;
    * `4m₄ ≤ N ≤ 6(m₆+2) ⟹ C₄ − (3 + log₂(√(N/4)+2) + 2) ≤ √(3/2)·(C₆ − 2)`. -/
theorem prop3_six_vs_four (O : Ops R V) (rec rec' : ℕ → ℕ × ℕ) (c1 c1' : R)
    (q q' : ℕ → R) (x x' : V) {m4 m6 N : ℕ} (h4 : 2 ≤ m4) (h6 : 2 ≤ m6) :
    (6 * m6 ≤ N → N ≤ 4 * (m4 + 2) →
        Real.sqrt (3 / 2) *
            (((factoredEval O chain6 rec (kOf m6) (gOf m6) c1 q x).mults : ℝ) -
              (4 + Real.logb 2 (Real.sqrt ((N : ℝ) / 6) + 2) + 2)) ≤
          ((factoredEval O chain4 rec' (kOf m4) (gOf m4) c1' q' x').mults : ℝ) - 1) ∧
      (4 * m4 ≤ N → N ≤ 6 * (m6 + 2) →
        ((factoredEval O chain4 rec' (kOf m4) (gOf m4) c1' q' x').mults : ℝ) -
            (3 + Real.logb 2 (Real.sqrt ((N : ℝ) / 4) + 2) + 2) ≤
          Real.sqrt (3 / 2) *
            (((factoredEval O chain6 rec (kOf m6) (gOf m6) c1 q x).mults : ℝ) - 2)) := by
  rw [factoredEval_mults_folded O chain6 rec h6, factoredEval_mults_folded O chain4 rec' h4,
    chain6_len, chain4_len]
  have hs : 0 ≤ Real.sqrt (3 / 2 : ℝ) := Real.sqrt_nonneg _
  have hlead := six_vs_four_leading (N : ℝ)
  constructor
  · intro ha hb
    have hB6 : (m6 : ℝ) ≤ (N : ℝ) / 6 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : m6 * 6 ≤ N)
    have hB4 : (N : ℝ) / 4 ≤ (m4 : ℝ) + 2 := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : N ≤ (m4 + 2) * 4)
    have h1 := foldedCount_le 4 h6 hB6
    have h2 := foldedCount_ge 3 h4 hB4
    simp only [Nat.cast_ofNat] at h1 h2
    have h3 : Real.sqrt (3 / 2) * ((foldedCount 4 m6 : ℝ) -
        (4 + Real.logb 2 (Real.sqrt ((N : ℝ) / 6) + 2) + 2)) ≤
        Real.sqrt (3 / 2) * (2 * Real.sqrt ((N : ℝ) / 6)) :=
      mul_le_mul_of_nonneg_left (by linarith) hs
    linarith
  · intro ha hb
    have hB4 : (m4 : ℝ) ≤ (N : ℝ) / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : m4 * 4 ≤ N)
    have hB6 : (N : ℝ) / 6 ≤ (m6 : ℝ) + 2 := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : N ≤ (m6 + 2) * 6)
    have h1 := foldedCount_le 3 h4 hB4
    have h2 := foldedCount_ge 4 h6 hB6
    simp only [Nat.cast_ofNat] at h1 h2
    have h3 : Real.sqrt (3 / 2) * (2 * Real.sqrt ((N : ℝ) / 6)) ≤
        Real.sqrt (3 / 2) * ((foldedCount 4 m6 : ℝ) - 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hs
    linarith

/-- **Proposition "Order-six evaluation cost", "`√(3/2)` beyond order four", limit
    form.**  Along any family with `N → ∞`, `4m₄ ≤ N ≤ 4(m₄+2)`, `6m₆ ≤ N ≤ 6(m₆+2)`:
    (count of the order-four program) / (count of the order-six program) `→ √(3/2)`. -/
theorem prop3_six_vs_four_tendsto {ι : Type*} {l : Filter ι} (O : Ops R V)
    (rec rec' : ℕ → ℕ × ℕ) (c1 c1' : R) (q q' : ι → ℕ → R) (x x' : ι → V)
    {N m4 m6 : ι → ℕ} (hN : Tendsto (fun i => (N i : ℝ)) l atTop) (h4 : ∀ i, 2 ≤ m4 i)
    (h6 : ∀ i, 2 ≤ m6 i) (h4a : ∀ i, 4 * m4 i ≤ N i) (h4b : ∀ i, N i ≤ 4 * (m4 i + 2))
    (h6a : ∀ i, 6 * m6 i ≤ N i) (h6b : ∀ i, N i ≤ 6 * (m6 i + 2)) :
    Tendsto (fun i =>
        ((factoredEval O chain4 rec' (kOf (m4 i)) (gOf (m4 i)) c1' (q' i) (x' i)).mults : ℝ) /
        ((factoredEval O chain6 rec (kOf (m6 i)) (gOf (m6 i)) c1 (q i) (x i)).mults : ℝ)) l
      (𝓝 (Real.sqrt (3 / 2))) := by
  have key := tendsto_ratio_sqrt (l := l) (B₁ := fun i => (N i : ℝ) / 4)
    (B₂ := fun i => (N i : ℝ) / 6) (X₁ := fun i => (foldedCount 3 (m4 i) : ℝ))
    (X₂ := fun i => (foldedCount 4 (m6 i) : ℝ)) (σ := 3 / 2) (K := 6) (by norm_num)
    (hN.atTop_div_const (by norm_num)) ?_ (Eventually.of_forall (fun i => ?_)) ?_
    (Eventually.of_forall (fun i => ?_)) (Eventually.of_forall (fun i => ?_))
  · exact key.congr (fun i => by
      rw [factoredEval_mults_folded O chain4 rec' (h4 i),
        factoredEval_mults_folded O chain6 rec (h6 i), chain4_len, chain6_len])
  · filter_upwards [hN.eventually_gt_atTop 0] with i hi
    exact div_pos hi (by norm_num)
  · have : (0 : ℝ) ≤ N i := Nat.cast_nonneg _
    linarith
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with i hi
    rw [eq_div_iff (div_pos hi (by norm_num)).ne']
    ring
  · have hB1 : (m4 i : ℝ) ≤ (N i : ℝ) / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by have := h4a i; omega : m4 i * 4 ≤ N i)
    have hB2 : (N i : ℝ) / 4 ≤ (m4 i : ℝ) + 2 := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by have := h4b i; omega : N i ≤ (m4 i + 2) * 4)
    have h := foldedCount_abs 3 (h4 i) hB1 hB2
    simp only [Nat.cast_ofNat] at h
    linarith
  · have hB1 : (m6 i : ℝ) ≤ (N i : ℝ) / 6 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by have := h6a i; omega : m6 i * 6 ≤ N i)
    have hB2 : (N i : ℝ) / 6 ≤ (m6 i : ℝ) + 2 := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by have := h6b i; omega : N i ≤ (m6 i + 2) * 6)
    have h := foldedCount_abs 4 (h6 i) hB1 hB2
    simp only [Nat.cast_ofNat] at h
    linarith

/-! ### The box closure: the leading term of order four -/

/-- `|Ω_B|/6 = |T_B|/4 − 1/12` for the box `T_B` and its order-six closure `Ω_B`.
    (The paper's proof writes `|Ω|/6 = (2B+1)²/4`; the two differ by `1/12`.) -/
theorem closure_div_six (B : ℕ) :
    ((DigitLattice.closure B).card : ℝ) / 6 = ((DigitLattice.box B).card : ℝ) / 4 - 1 / 12 := by
  rw [DigitLattice.card_box, DigitLattice.card_closure]
  push_cast
  ring

/-- The order-four leading term on the box: `2√(|T_B|/4) = 2B + 1`. -/
theorem box_leading (B : ℕ) :
    2 * Real.sqrt (((DigitLattice.box B).card : ℝ) / 4) = 2 * B + 1 := by
  rw [DigitLattice.card_box]
  push_cast
  have h : (2 * (B : ℝ) + 1) ^ 2 / 4 = ((2 * (B : ℝ) + 1) / 2) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by positivity)]
  ring

/-- **Proposition "Order-six evaluation cost", box closure: "the leading term is that of
    order four".**  The order-six leading term `2√(|Ω_B|/6)` on the closure is strictly
    below the order-four leading term `2√(|T_B|/4) = 2B+1` on the box, and within
    `1/(3(2B+1))` of it. -/
theorem closure_leading (B : ℕ) :
    2 * Real.sqrt (((DigitLattice.closure B).card : ℝ) / 6) < 2 * B + 1 ∧
      2 * (B : ℝ) + 1 - 1 / (3 * (2 * (B : ℝ) + 1)) ≤
        2 * Real.sqrt (((DigitLattice.closure B).card : ℝ) / 6) := by
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hΩ : ((DigitLattice.closure B).card : ℝ) / 6 = (2 * (B : ℝ) + 1) ^ 2 / 4 - 1 / 12 := by
    rw [closure_div_six, DigitLattice.card_box]
    push_cast
    ring
  rw [hΩ]
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 * (B : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hy]
  have hy1 : 1 ≤ y := by rw [hy]; linarith
  constructor
  · have h1 : Real.sqrt (y ^ 2 / 4 - 1 / 12) < Real.sqrt ((y / 2) ^ 2) :=
      Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    rw [Real.sqrt_sq (by linarith)] at h1
    linarith
  · obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / (3 * y) := ⟨_, rfl⟩
    rw [← hw]
    have hw1 : w * y = 1 / 3 := by rw [hw]; field_simp
    have hw0 : 0 < w := by rw [hw]; exact div_pos one_pos (by linarith)
    have hw2 : w ≤ 1 / 3 := by nlinarith
    have hw3 : w ^ 2 ≤ 1 / 9 := by nlinarith
    have hz : 0 ≤ (y - w) / 2 := by linarith
    have h1 : Real.sqrt (((y - w) / 2) ^ 2) ≤ Real.sqrt (y ^ 2 / 4 - 1 / 12) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq hz] at h1
    linarith

/-- **Count on the box closure.**  If `deg Q = m ≤ |Ω_B|/6`, the order-six program uses at
    most `4 + 2√(|T_B|/4) + log₂(√(|T_B|/4)+2) + 2` multiplications: the order-four bound
    on the box `T_B` with the chain constant `4` in place of `3`. -/
theorem prop3_closure_count (O : Ops R V) (rec : ℕ → ℕ × ℕ) (c1 : R) (q : ℕ → R) (x : V)
    {m : ℕ} (hm : 2 ≤ m) (B : ℕ) (hdeg : 6 * m ≤ (DigitLattice.closure B).card) :
    ((factoredEval O chain6 rec (kOf m) (gOf m) c1 q x).mults : ℝ) ≤
      4 + 2 * Real.sqrt (((DigitLattice.box B).card : ℝ) / 4) +
        Real.logb 2 (Real.sqrt (((DigitLattice.box B).card : ℝ) / 4) + 2) + 2 := by
  rw [factoredEval_mults_folded O chain6 rec hm, chain6_len]
  have h1 : (m : ℝ) ≤ ((DigitLattice.closure B).card : ℝ) / 6 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : m * 6 ≤ (DigitLattice.closure B).card)
  have h2 : (m : ℝ) ≤ ((DigitLattice.box B).card : ℝ) / 4 := by
    have := closure_div_six B
    linarith
  have h3 := foldedCount_le 4 hm h2
  simp only [Nat.cast_ofNat] at h3
  exact h3

/-- **"`ρ = 4`" on the box closure, as a limit**: the effective order
    `ρ_B = 6|T_B|/|Ω_B| = 4 + 2/(6B²+6B+1)` is `> 4` for every `B` and tends to `4`. -/
theorem tendsto_rho_box_closure :
    Tendsto (fun B : ℕ =>
      PSCount.rho 6 ((DigitLattice.box B).card) ((DigitLattice.closure B).card)) atTop
      (𝓝 4) := by
  have h1 : Tendsto (fun B : ℕ => 6 * (B : ℝ) ^ 2 + 6 * B + 1) atTop atTop := by
    refine tendsto_atTop_mono (fun B => ?_) tendsto_natCast_atTop_atTop
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    nlinarith
  have h2 : Tendsto (fun B : ℕ => (2 : ℝ) / (6 * (B : ℝ) ^ 2 + 6 * B + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 := h2.const_add 4
  rw [add_zero] at h3
  exact h3.congr (fun B => (PSCount.rho_box_closure B).symm)

/-- **Order six on the closure versus order four on the box, limit form.**  Along the
    boxes `T_B`, with `4m₄ ≤ |T_B| ≤ 4(m₄+2)` and `6m₆ ≤ |Ω_B| ≤ 6(m₆+2)`:
    (count of the order-four program on the box) / (count of the order-six program on
    the closure) `→ 1`. -/
theorem prop3_closure_vs_four_tendsto (O : Ops R V) (rec rec' : ℕ → ℕ × ℕ) (c1 c1' : R)
    (q q' : ℕ → ℕ → R) (x x' : ℕ → V) {m4 m6 : ℕ → ℕ} (h4 : ∀ B, 2 ≤ m4 B)
    (h6 : ∀ B, 2 ≤ m6 B) (h4a : ∀ B : ℕ, 4 * m4 B ≤ (DigitLattice.box B).card)
    (h4b : ∀ B : ℕ, (DigitLattice.box B).card ≤ 4 * (m4 B + 2))
    (h6a : ∀ B : ℕ, 6 * m6 B ≤ (DigitLattice.closure B).card)
    (h6b : ∀ B : ℕ, (DigitLattice.closure B).card ≤ 6 * (m6 B + 2)) :
    Tendsto (fun B : ℕ =>
        ((factoredEval O chain4 rec' (kOf (m4 B)) (gOf (m4 B)) c1' (q' B) (x' B)).mults : ℝ) /
        ((factoredEval O chain6 rec (kOf (m6 B)) (gOf (m6 B)) c1 (q B) (x B)).mults : ℝ))
      atTop (𝓝 1) := by
  have hT : Tendsto (fun B : ℕ => ((DigitLattice.box B).card : ℝ) / 4) atTop atTop := by
    refine Tendsto.atTop_div_const (by norm_num) ?_
    refine tendsto_atTop_mono (fun B => ?_) tendsto_natCast_atTop_atTop
    rw [DigitLattice.card_box]
    push_cast
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    nlinarith
  have hΩpos : ∀ B : ℕ, (0 : ℝ) < ((DigitLattice.closure B).card : ℝ) / 6 := by
    intro B
    rw [DigitLattice.card_closure]
    push_cast
    have : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    positivity
  have hlim : Tendsto (fun B : ℕ => ((DigitLattice.box B).card : ℝ) / 4 /
      (((DigitLattice.closure B).card : ℝ) / 6)) atTop (𝓝 1) := by
    have h := tendsto_rho_box_closure.div_const 4
    rw [show (4 : ℝ) / 4 = 1 by norm_num] at h
    refine h.congr (fun B => ?_)
    unfold PSCount.rho
    ring
  have key := tendsto_ratio_sqrt (B₁ := fun B : ℕ => ((DigitLattice.box B).card : ℝ) / 4)
    (B₂ := fun B : ℕ => ((DigitLattice.closure B).card : ℝ) / 6)
    (X₁ := fun B => (foldedCount 3 (m4 B) : ℝ)) (X₂ := fun B => (foldedCount 4 (m6 B) : ℝ))
    (σ := 1) (K := 6) one_pos hT (Eventually.of_forall hΩpos)
    (Eventually.of_forall (fun B => ?_)) hlim
    (Eventually.of_forall (fun B => ?_)) (Eventually.of_forall (fun B => ?_))
  · rw [Real.sqrt_one] at key
    exact key.congr (fun B => by
      rw [factoredEval_mults_folded O chain4 rec' (h4 B),
        factoredEval_mults_folded O chain6 rec (h6 B), chain4_len, chain6_len])
  · have := closure_div_six B
    linarith
  · have hB1 : (m4 B : ℝ) ≤ ((DigitLattice.box B).card : ℝ) / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by have := h4a B; omega : m4 B * 4 ≤ (DigitLattice.box B).card)
    have hB2 : ((DigitLattice.box B).card : ℝ) / 4 ≤ (m4 B : ℝ) + 2 := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by have := h4b B; omega : (DigitLattice.box B).card ≤ (m4 B + 2) * 4)
    have h := foldedCount_abs 3 (h4 B) hB1 hB2
    simp only [Nat.cast_ofNat] at h
    linarith
  · have hB1 : (m6 B : ℝ) ≤ ((DigitLattice.closure B).card : ℝ) / 6 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by have := h6a B; omega : m6 B * 6 ≤ (DigitLattice.closure B).card)
    have hB2 : ((DigitLattice.closure B).card : ℝ) / 6 ≤ (m6 B : ℝ) + 2 := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast
        (by have := h6b B; omega : (DigitLattice.closure B).card ≤ (m6 B + 2) * 6)
    have h := foldedCount_abs 4 (h6 B) hB1 hB2
    simp only [Nat.cast_ofNat] at h
    linarith

/-! ## 5. Proposition "Depth of the factored evaluation" -/

/-- `⌈log₂(ab)⌉ ≤ ⌈log₂ a⌉ + ⌈log₂ b⌉`. -/
theorem clog_mul_le (a b : ℕ) : Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) a) (Nat.le_pow_clog (by norm_num) b)

/-- `⌊log₂ r⌋ + ⌈log₂ n⌉ ≤ ⌈log₂(rn)⌉`. -/
theorem log_add_clog_le {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    Nat.log 2 r + Nat.clog 2 n ≤ Nat.clog 2 (r * n) := by
  have hX : r * n ≤ 2 ^ Nat.clog 2 (r * n) := Nat.le_pow_clog (by norm_num) _
  have hL : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hLX : Nat.log 2 r ≤ Nat.clog 2 (r * n) := by
    by_contra h
    rw [not_le] at h
    have h1 : 2 ^ Nat.clog 2 (r * n) < 2 ^ Nat.log 2 r :=
      Nat.pow_lt_pow_right (by norm_num) h
    have h2 : r * 1 ≤ r * n := Nat.mul_le_mul_left r hn
    omega
  have h3 : Nat.clog 2 n ≤ Nat.clog 2 (r * n) - Nat.log 2 r := by
    apply Nat.clog_le_of_le_pow
    have h4 : 2 ^ Nat.log 2 r * n ≤
        2 ^ Nat.log 2 r * 2 ^ (Nat.clog 2 (r * n) - Nat.log 2 r) := by
      rw [← pow_add, Nat.add_sub_of_le hLX]
      exact le_trans (Nat.mul_le_mul_right n hL) hX
    exact Nat.le_of_mul_le_mul_left h4 (Nat.two_pow_pos _)
  omega

/-- **The recursion depth of generic PS versus the recursion depth of PS on `Q`.**  For
    `D` with `r(m+1) − 1 ≤ D ≤ r(m+1)` (the degree of `P`, or one more):
    `⌊log₂ r⌋ + d_Q − 1 ≤ d_P ≤ ⌈log₂ r⌉ + d_Q + 1`, where
    `d_Q = ⌈log₂ k⌉ + ⌈log₂ g⌉` at degree `m` and `d_P` the same at degree `D`.
    This is "the filter trades `log₂ r` levels of the recursion". -/
theorem generic_vs_folded_psdepth {r m D : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m)
    (h1 : r * (m + 1) ≤ D + 1) (h2 : D ≤ r * (m + 1)) :
    Nat.log 2 r + (Nat.clog 2 (kOf m) + Nat.clog 2 (gOf m)) ≤
        Nat.clog 2 (kOf D) + Nat.clog 2 (gOf D) + 1 ∧
      Nat.clog 2 (kOf D) + Nat.clog 2 (gOf D) ≤
        Nat.clog 2 r + (Nat.clog 2 (kOf m) + Nat.clog 2 (gOf m)) + 1 := by
  have h0 : 1 * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right _ hr
  have hD : 2 ≤ D := by omega
  have a1 := clog_succ_le_clog_kOf_add_clog_gOf D
  have a2 := clog_kOf_add_clog_gOf_le hD
  have b2 := clog_kOf_add_clog_gOf_le hm
  have c1 : Nat.clog 2 (r * (m + 1)) ≤ Nat.clog 2 (D + 1) := Nat.clog_mono_right 2 h1
  have c2 : Nat.clog 2 D ≤ Nat.clog 2 (r * (m + 1)) := Nat.clog_mono_right 2 h2
  have d1 := log_add_clog_le hr (n := m + 1) (by omega)
  have d2 := clog_mul_le r (m + 1)
  have e1 : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (by omega)
  have b1 := clog_succ_le_clog_kOf_add_clog_gOf m
  constructor <;> omega

section Prop9
variable [CommRing R] (φ : R →+* R)

/-- **Proposition "Depth of the factored evaluation", closed form.**  For any chain
    reaching `Y = x^r` at depth `δ` (and `u` at depth `≤ δ + 2`), with the balanced
    recipe and `k = kOf m`, `g = gOf m`, `m = deg Q ≥ 2`, the depth
    `δ + ⌈log₂ k⌉ + ⌈log₂ g⌉ + 1` of the program satisfies
    `δ + ⌈log₂(m+1)⌉ + 1 ≤ depth ≤ δ + ⌈log₂ m⌉ + 2`. -/
theorem prop9_depth_closed {c : PowChain} {r s dY dU : ℕ} (hc : c.Reaches r s dY dU)
    (hdU : dU ≤ dY + 2) {m : ℕ} (hm : 2 ≤ m) (c1 : R) (q : ℕ → R) (x : DVal R) :
    ((factoredEval (valOps φ) c bal (kOf m) (gOf m) c1 q x).val).depth =
        x.depth + dY + Nat.clog 2 (kOf m) + Nat.clog 2 (gOf m) + 1 ∧
      x.depth + dY + Nat.clog 2 (m + 1) + 1 ≤
        ((factoredEval (valOps φ) c bal (kOf m) (gOf m) c1 q x).val).depth ∧
      ((factoredEval (valOps φ) c bal (kOf m) (gOf m) c1 q x).val).depth ≤
        x.depth + dY + Nat.clog 2 m + 2 := by
  have hk := kOf_ge_two hm
  have hg := gOf_ge_two hm
  have ha : 1 ≤ Nat.clog 2 (kOf m) := Nat.clog_pos (by norm_num) hk
  have hb : 1 ≤ Nat.clog 2 (gOf m) := Nat.clog_pos (by norm_num) hg
  have h1 := clog_succ_le_clog_kOf_add_clog_gOf m
  have h2 := clog_kOf_add_clog_gOf_le hm
  rw [factoredEval_depth_bal φ hc hk hg (by omega) c1 q x]
  refine ⟨rfl, ?_, ?_⟩ <;> omega

/-- Proposition "Depth of the factored evaluation" at `r = 4` (`δ₄ = 2`):
    `⌈log₂(m+1)⌉ + 3 ≤ depth ≤ ⌈log₂ m⌉ + 4`. -/
theorem prop9_depth_four {m : ℕ} (hm : 2 ≤ m) (c1 : R) (q : ℕ → R) (x : DVal R) :
    x.depth + Nat.clog 2 (m + 1) + 3 ≤
        ((factoredEval (valOps φ) chain4 bal (kOf m) (gOf m) c1 q x).val).depth ∧
      ((factoredEval (valOps φ) chain4 bal (kOf m) (gOf m) c1 q x).val).depth ≤
        x.depth + Nat.clog 2 m + 4 := by
  obtain ⟨-, h1, h2⟩ := prop9_depth_closed φ chain4_reaches (by omega) hm c1 q x
  constructor <;> omega

/-- Proposition "Depth of the factored evaluation" at `r = 6` (`δ₆ = 3`):
    `⌈log₂(m+1)⌉ + 4 ≤ depth ≤ ⌈log₂ m⌉ + 5`. -/
theorem prop9_depth_six {m : ℕ} (hm : 2 ≤ m) (c1 : R) (q : ℕ → R) (x : DVal R) :
    x.depth + Nat.clog 2 (m + 1) + 4 ≤
        ((factoredEval (valOps φ) chain6 bal (kOf m) (gOf m) c1 q x).val).depth ∧
      ((factoredEval (valOps φ) chain6 bal (kOf m) (gOf m) c1 q x).val).depth ≤
        x.depth + Nat.clog 2 m + 5 := by
  obtain ⟨-, h1, h2⟩ := prop9_depth_closed φ chain6_reaches (by omega) hm c1 q x
  constructor <;> omega

/-- Depth of generic PS at degree `D ≥ 2` (balanced recipe):
    `⌈log₂(D+1)⌉ ≤ depth ≤ ⌈log₂ D⌉ + 1`  (the paper's `⌈log₂ deg P_A⌉ + O(1)`). -/
theorem generic_depth_closed {D : ℕ} (hD : 2 ≤ D) (q : ℕ → R) (x : DVal R) :
    x.depth + Nat.clog 2 (D + 1) ≤ ((genericEval (valOps φ) bal D q x).val).depth ∧
      ((genericEval (valOps φ) bal D q x).val).depth ≤ x.depth + Nat.clog 2 D + 1 := by
  have h1 := clog_succ_le_clog_kOf_add_clog_gOf D
  have h2 := clog_kOf_add_clog_gOf_le hD
  rw [genericEval_depth_bal φ hD q x]
  constructor <;> omega

/-- **Proposition "Depth of the factored evaluation", comparison with generic PS,
    `r = 4`.**  For `deg Q = m ≥ 2` and `D ∈ {4(m+1) − 1, 4(m+1)}` (the degree of `P_A`,
    or `|S_A| − 1`): the factored program is at least as deep as generic PS and at most
    two levels deeper. -/
theorem prop9_vs_generic_four {m D : ℕ} (hm : 2 ≤ m) (h1 : 4 * (m + 1) ≤ D + 1)
    (h2 : D ≤ 4 * (m + 1)) (c1 : R) (q q' : ℕ → R) (x : DVal R) :
    ((genericEval (valOps φ) bal D q' x).val).depth ≤
        ((factoredEval (valOps φ) chain4 bal (kOf m) (gOf m) c1 q x).val).depth ∧
      ((factoredEval (valOps φ) chain4 bal (kOf m) (gOf m) c1 q x).val).depth ≤
        ((genericEval (valOps φ) bal D q' x).val).depth + 2 := by
  have hD : 2 ≤ D := by omega
  have hk := kOf_ge_two hm
  have hg := gOf_ge_two hm
  obtain ⟨p1, p2⟩ := generic_vs_folded_psdepth (r := 4) (by norm_num) hm h1 h2
  have l4 : Nat.log 2 4 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have c4 : Nat.clog 2 4 = 2 := by decide
  rw [l4] at p1
  rw [c4] at p2
  rw [genericEval_depth_bal φ hD q' x,
    factoredEval_depth_bal φ chain4_reaches hk hg (by omega) c1 q x]
  constructor <;> omega

/-- **Proposition "Depth of the factored evaluation", comparison with generic PS,
    `r = 6`.**  For `deg Q = m ≥ 2` and `D ∈ {6(m+1) − 1, 6(m+1)}`: the factored program
    is at least as deep as generic PS and at most three levels deeper. -/
theorem prop9_vs_generic_six {m D : ℕ} (hm : 2 ≤ m) (h1 : 6 * (m + 1) ≤ D + 1)
    (h2 : D ≤ 6 * (m + 1)) (c1 : R) (q q' : ℕ → R) (x : DVal R) :
    ((genericEval (valOps φ) bal D q' x).val).depth ≤
        ((factoredEval (valOps φ) chain6 bal (kOf m) (gOf m) c1 q x).val).depth ∧
      ((factoredEval (valOps φ) chain6 bal (kOf m) (gOf m) c1 q x).val).depth ≤
        ((genericEval (valOps φ) bal D q' x).val).depth + 3 := by
  have hD : 2 ≤ D := by omega
  have hk := kOf_ge_two hm
  have hg := gOf_ge_two hm
  obtain ⟨p1, p2⟩ := generic_vs_folded_psdepth (r := 6) (by norm_num) hm h1 h2
  have l6 : Nat.log 2 6 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have c6 : Nat.clog 2 6 = 3 := by decide
  rw [l6] at p1
  rw [c6] at p2
  rw [genericEval_depth_bal φ hD q' x,
    factoredEval_depth_bal φ chain6_reaches hk hg (by omega) c1 q x]
  constructor <;> omega

end Prop9

end ClauseCompare
