/-
  CountedCost.lean

  Counted, value-carrying programs for the evaluation statements of

    "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping",

  built on `CountedEval.lean` (the counting monad `Counted`, the interface `Ops`, the
  interpretation `valOps φ` on ring elements with depth, the programs `runChain`,
  `psEval`, `orbit`).  For each program the value, the number of non-scalar
  multiplications, the number of automorphisms and (where stated) the depth are proved
  about the same object.  No unproved placeholders.

  * `factoredEval`  — power chain, Paterson–Stockmeyer on `Q`, assembly:
        `c₁·x + u·Q(Y)` with `Y = x^r`, `u = x^s`.
      `factoredEval_val`, `factoredEval_eval`, `factoredEval_mults`, `factoredEval_auts`,
      `factoredEval_depth_bal`.
  * `factored_order_r`        (Theorem "Factored order-r evaluation", every `r ≥ 2`,
                               sequential chain: `(r−1) + PS + 1` products)
  * `factored_order_four`, `factored_order_six`
                              (Theorem 9 at `r = 4`; Proposition "Order-six evaluation
                               cost": `C₆ = 4 + PS(deg Q) + 1`), with `k = ⌈√deg Q⌉`,
                               `g = ⌈(deg Q + 1)/k⌉` and the depth of Proposition
                               "Depth of the factored evaluation".
  * `factoredEval_mults_le_real`, `evaluator_spends_rho`
                              (Proposition "The evaluator spends ρ") the count of the
                               program is `≤ |𝒞| + 2√(|T|/ρ) + log₂(√(|T|/ρ) + 2) + 2`.
  * `composedEval`  — Algorithm 2 (power chain, PS on `C`, orbit product, assembly).
      `composedEval_val`, `composedEval_mults`, `composedEval_auts`,
      `composedEval_depth_bal`, `composedEval_correct` (Proposition "Cost of
      ComposedEval" together with Lemma "Correctness"), `composedEval_two_pow`,
      `composedEval_depth_vs_L_comp`.
  * `residueQuot`, `residue_class_factor`, `isotypic_factor`, `isotypic_eval`
                              (Lemma "Character grading is degree reduction")
                               `supp P ⊆ {k ≡ s (mod r)} ⟹ P = X^s·Q(X^r)`,
                               `deg Q ≤ deg P / r`, and its counted evaluation.
-/
import Mathlib
import SymmetryGraded.CountedEval
import SymmetryGraded.PSCount
import SymmetryGraded.OrderR

namespace CountedEval

open Polynomial

universe u

variable {R : Type u} {V : Type u}

/-! ## 1. The factored evaluation `c₁·x + x^s·Q(x^r)` -/

/-- The factored evaluation (Appendix "The folded evaluation", stages 1–3):
    1. the power chain `c`, giving `Y` (register `c.iY`) and `u` (register `c.iU`);
    2. Paterson–Stockmeyer with parameters `(k, g)` on the coefficients `q`, at `Y`;
    3. assembly `u · Q(Y) + c₁ · x`, one product. -/
def factoredEval (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g : ℕ) (c1 : R)
    (q : ℕ → R) (x : V) : Counted V := do
  let regs ← runChain O x c.steps [x]
  let Qv ← psEval O rec k g q (regs.getD c.iY x)
  let p ← cmul O (regs.getD c.iU x) Qv
  pure (O.add (O.smul c1 x) p)

/-- **Count of the factored evaluation**: `|𝒞| + ((k−2) + ⌈log₂ g⌉ + (g−1)) + 1`
    non-scalar multiplications, for every interpretation. -/
theorem factoredEval_mults (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g : ℕ)
    (c1 : R) (q : ℕ → R) (x : V) (hg : 2 ≤ g) :
    (factoredEval O c rec k g c1 q x).mults =
      c.len + ((k - 2) + Nat.clog 2 g + (g - 1)) + 1 := by
  simp only [factoredEval, Counted.bind_mults, Counted.pure_mults, cmul_mults,
    runChain_mults, psEval_mults O rec k g q _ hg, PowChain.len]
  omega

/-- The factored evaluation uses no automorphism. -/
theorem factoredEval_auts (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g : ℕ)
    (c1 : R) (q : ℕ → R) (x : V) :
    (factoredEval O c rec k g c1 q x).auts = 0 := by
  simp only [factoredEval, Counted.bind_auts, Counted.pure_auts, cmul_auts,
    runChain_auts, psEval_auts]

section FactoredVal
variable [CommRing R] (φ : R →+* R)

/-- **Value of the factored evaluation**: `c₁·x + x^s · Σ_{e<kg} q_e (x^r)^e`. -/
theorem factoredEval_val {c : PowChain} {r s dY dU : ℕ} (hc : c.Reaches r s dY dU)
    {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ} (hk : 2 ≤ k) (hg : 1 ≤ g)
    (c1 : R) (q : ℕ → R) (x : DVal R) :
    ((factoredEval (valOps φ) c rec k g c1 q x).val).v =
      c1 * x.v + x.v ^ s * ∑ e ∈ Finset.range (k * g), q e * (x.v ^ r) ^ e := by
  obtain ⟨hY, hU⟩ := hc
  have hYv := (runChain_get φ x c.steps c.iY).1
  have hUv := (runChain_get φ x c.steps c.iU).1
  simp only [hY] at hYv
  simp only [hU] at hUv
  simp only [factoredEval, Counted.bind_val, Counted.pure_val, cmul_val, valOps_add,
    valOps_smul, valOps_mul]
  rw [psEval_val φ hrec hk hg, hYv, hUv]

/-- **Value on polynomials**: if `natDegree Q < k·g` the program returns `P(x)` for
    `P = c₁·X + X^s·Q(X^r)`. -/
theorem factoredEval_eval {c : PowChain} {r s dY dU : ℕ} (hc : c.Reaches r s dY dU)
    {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ} (hk : 2 ≤ k) (hg : 1 ≤ g)
    (c1 : R) (Q : R[X]) (hQ : Q.natDegree < k * g) (x : DVal R) :
    ((factoredEval (valOps φ) c rec k g c1 Q.coeff x).val).v =
      (C c1 * X + X ^ s * expand R r Q).eval x.v := by
  rw [factoredEval_val φ hc hrec hk hg, eval_add, eval_mul, eval_C, eval_X, eval_mul,
    eval_pow, eval_X, expand_eval, eval_eq_sum_range' hQ]

/-- **Depth of the factored evaluation, balanced recipe**: exactly
    `δ_Y + ⌈log₂ k⌉ + ⌈log₂ g⌉ + 1` above the input, where `δ_Y` is the depth of `Y` in
    the chain (and `u` is not deeper than `Q(Y)`). -/
theorem factoredEval_depth_bal {c : PowChain} {r s dY dU : ℕ} (hc : c.Reaches r s dY dU)
    {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g) (hdU : dU ≤ dY + Nat.clog 2 k + Nat.clog 2 g)
    (c1 : R) (q : ℕ → R) (x : DVal R) :
    ((factoredEval (valOps φ) c bal k g c1 q x).val).depth =
      x.depth + dY + Nat.clog 2 k + Nat.clog 2 g + 1 := by
  obtain ⟨hY, hU⟩ := hc
  have hYd := (runChain_get φ x c.steps c.iY).2
  have hUd := (runChain_get φ x c.steps c.iU).2
  simp only [hY] at hYd
  simp only [hU] at hUd
  simp only [factoredEval, Counted.bind_val, Counted.pure_val, cmul_val, valOps_add,
    valOps_smul, valOps_mul]
  rw [psEval_depth_bal φ hk hg, hYd, hUd]
  omega

end FactoredVal

/-! ### The paper's parameters `k = ⌈√m⌉`, `g = ⌈(m+1)/k⌉` -/

theorem kOf_ge_two {m : ℕ} (hm : 2 ≤ m) : 2 ≤ BGVNoise.kOf m := by
  unfold BGVNoise.kOf
  have : 0 < Nat.sqrt (m - 1) := Nat.sqrt_pos.mpr (by omega)
  omega

theorem gOf_ge_two {m : ℕ} (hm : 2 ≤ m) : 2 ≤ BGVNoise.gOf m := by
  by_contra h
  have h1 := (BGVNoise.gOf_spec m).1
  have h2 := BGVNoise.kOf_pred_sq_lt (degC := m) (by omega)
  have hk := kOf_ge_two hm
  have h3 : BGVNoise.kOf m - 1 ≤ (BGVNoise.kOf m - 1) ^ 2 :=
    Nat.le_self_pow (by norm_num) _
  have h4 : BGVNoise.kOf m * BGVNoise.gOf m ≤ BGVNoise.kOf m * 1 :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem lt_kOf_mul_gOf (m : ℕ) : m < BGVNoise.kOf m * BGVNoise.gOf m := by
  have := (BGVNoise.gOf_spec m).1
  omega

/-- With the paper's parameters the count of the program is `|𝒞| + PS(m) + 1`, where
    `PS(m) = PSCount.psCount m` is the expression of `PSCount.lean`. -/
theorem factoredEval_mults_kOf (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) {m : ℕ}
    (hm : 2 ≤ m) (c1 : R) (q : ℕ → R) (x : V) :
    (factoredEval O c rec (BGVNoise.kOf m) (BGVNoise.gOf m) c1 q x).mults =
      c.len + PSCount.psCount m + 1 := by
  rw [factoredEval_mults O c rec _ _ c1 q x (gOf_ge_two hm)]
  rfl

/-! ### Theorem "Factored order-r evaluation" -/

/-- Register `i ≤ n` of the sequential chain holds `x^{i+1}` at depth `i`. -/
theorem chainSem_seq_getD {n i : ℕ} (hi : i ≤ n) :
    (chainSem ((List.range n).map (fun i => (i, 0)))).getD i (1, 0) = (i + 1, i) := by
  rw [chainSem_seq]
  have h : i < ((List.range (n + 1)).map (fun i => (i + 1, i))).length := by
    simp; omega
  rw [List.getD_eq_getElem _ _ h]
  simp

/-- The sequential chain with the assembly power `u = x^s`, `1 ≤ s < r`. -/
def seqChainAt (r s : ℕ) : PowChain :=
  ⟨(List.range (r - 1)).map (fun i => (i, 0)), r - 1, s - 1⟩

theorem seqChainAt_len (r s : ℕ) : (seqChainAt r s).len = r - 1 := by
  simp [seqChainAt, PowChain.len]

theorem seqChainAt_reaches {r s : ℕ} (hs : 1 ≤ s) (hsr : s < r) :
    (seqChainAt r s).Reaches r s (r - 1) (s - 1) := by
  constructor
  · have h := chainSem_seq_getD (n := r - 1) (i := r - 1) le_rfl
    simp only [seqChainAt]
    rw [h]
    congr 1
    omega
  · have h := chainSem_seq_getD (n := r - 1) (i := s - 1) (by omega)
    simp only [seqChainAt]
    rw [h]
    congr 1
    omega

section Theorem9
variable [CommRing R] (φ : R →+* R)

/-- **Theorem "Factored order-r evaluation", every `r ≥ 2`.**  With the sequential
    chain `x², …, x^r`, a valid baby-step recipe, PS parameters `k ≥ 2`, `g ≥ 2` and
    `natDegree Q < k·g`, one program
    * returns `P(x)` for `P = c₁·X + X^{r−1}·Q(X^r)`,
    * uses exactly `(r − 1) + ((k − 2) + ⌈log₂ g⌉ + (g − 1)) + 1` non-scalar
      multiplications (power chain, Paterson–Stockmeyer, assembly),
    * uses no automorphism. -/
theorem factored_order_r {r : ℕ} (hr : 2 ≤ r) {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec)
    {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g) (c1 : R) (Q : R[X]) (hQ : Q.natDegree < k * g)
    (x : DVal R) :
    ((factoredEval (valOps φ) (seqChain r) rec k g c1 Q.coeff x).val).v =
        (C c1 * X + X ^ (r - 1) * expand R r Q).eval x.v ∧
      (factoredEval (valOps φ) (seqChain r) rec k g c1 Q.coeff x).mults =
        (r - 1) + ((k - 2) + Nat.clog 2 g + (g - 1)) + 1 ∧
      (factoredEval (valOps φ) (seqChain r) rec k g c1 Q.coeff x).auts = 0 := by
  refine ⟨factoredEval_eval φ (seqChain_reaches hr) hrec hk (by omega) c1 Q hQ x, ?_,
    factoredEval_auts _ _ _ _ _ _ _ _⟩
  rw [factoredEval_mults _ _ _ _ _ _ _ _ hg, seqChain_len]

/-- **Theorem "Factored order-r evaluation" and Proposition "Depth of the factored
    evaluation" at `r = 4`**, with the paper's parameters `k = ⌈√deg Q⌉`,
    `g = ⌈(deg Q + 1)/k⌉` (`deg Q ≥ 2`), the chain `𝒞₄` and the balanced recipe:
    value `P(x)`, `P = c₁X + X³Q(X⁴)`; count `C₄ = 3 + PS(deg Q) + 1 =
    PSCount.factoredCount 4 (deg Q)`; depth `δ₄ + ⌈log₂ k⌉ + ⌈log₂ g⌉ + 1`, `δ₄ = 2`. -/
theorem factored_order_four (c1 : R) (Q : R[X]) (hm : 2 ≤ Q.natDegree) (x : DVal R) :
    ((factoredEval (valOps φ) chain4 bal (BGVNoise.kOf Q.natDegree)
        (BGVNoise.gOf Q.natDegree) c1 Q.coeff x).val).v =
        (C c1 * X + X ^ 3 * expand R 4 Q).eval x.v ∧
      (factoredEval (valOps φ) chain4 bal (BGVNoise.kOf Q.natDegree)
        (BGVNoise.gOf Q.natDegree) c1 Q.coeff x).mults =
        PSCount.factoredCount 4 Q.natDegree ∧
      ((factoredEval (valOps φ) chain4 bal (BGVNoise.kOf Q.natDegree)
        (BGVNoise.gOf Q.natDegree) c1 Q.coeff x).val).depth =
        x.depth + 2 + Nat.clog 2 (BGVNoise.kOf Q.natDegree) +
          Nat.clog 2 (BGVNoise.gOf Q.natDegree) + 1 := by
  have hk := kOf_ge_two hm
  have hg := gOf_ge_two hm
  refine ⟨factoredEval_eval φ chain4_reaches validRec_bal hk (by omega) c1 Q
      (lt_kOf_mul_gOf _) x, ?_, ?_⟩
  · rw [factoredEval_mults_kOf _ _ _ hm]
    rfl
  · exact factoredEval_depth_bal φ chain4_reaches hk hg (by omega) c1 _ x

/-- **Proposition "Order-six evaluation cost"** (and Theorem 9, Proposition 9 at
    `r = 6`), with `k = ⌈√deg Q⌉`, `g = ⌈(deg Q + 1)/k⌉` (`deg Q ≥ 2`), the chain `𝒞₆`
    and the balanced recipe: value `P(x)`, `P = c₁X + X⁵Q(X⁶)`; count
    `C₆ = 4 + PS(deg Q) + 1 = PSCount.factoredCount 6 (deg Q)`; depth
    `δ₆ + ⌈log₂ k⌉ + ⌈log₂ g⌉ + 1`, `δ₆ = 3`. -/
theorem factored_order_six (c1 : R) (Q : R[X]) (hm : 2 ≤ Q.natDegree) (x : DVal R) :
    ((factoredEval (valOps φ) chain6 bal (BGVNoise.kOf Q.natDegree)
        (BGVNoise.gOf Q.natDegree) c1 Q.coeff x).val).v =
        (C c1 * X + X ^ 5 * expand R 6 Q).eval x.v ∧
      (factoredEval (valOps φ) chain6 bal (BGVNoise.kOf Q.natDegree)
        (BGVNoise.gOf Q.natDegree) c1 Q.coeff x).mults =
        4 + PSCount.psCount Q.natDegree + 1 ∧
      (factoredEval (valOps φ) chain6 bal (BGVNoise.kOf Q.natDegree)
        (BGVNoise.gOf Q.natDegree) c1 Q.coeff x).mults =
        PSCount.factoredCount 6 Q.natDegree ∧
      ((factoredEval (valOps φ) chain6 bal (BGVNoise.kOf Q.natDegree)
        (BGVNoise.gOf Q.natDegree) c1 Q.coeff x).val).depth =
        x.depth + 3 + Nat.clog 2 (BGVNoise.kOf Q.natDegree) +
          Nat.clog 2 (BGVNoise.gOf Q.natDegree) + 1 := by
  have hk := kOf_ge_two hm
  have hg := gOf_ge_two hm
  refine ⟨factoredEval_eval φ chain6_reaches validRec_bal hk (by omega) c1 Q
      (lt_kOf_mul_gOf _) x, ?_, ?_, ?_⟩
  · rw [factoredEval_mults_kOf _ _ _ hm]
    rfl
  · rw [factoredEval_mults_kOf _ _ _ hm]
    rfl
  · exact factoredEval_depth_bal φ chain6_reaches hk hg (by omega) c1 _ x

end Theorem9

/-! ### Real bounds: Theorem 9 (second form), Proposition "The evaluator spends ρ" -/

/-- If `deg Q = m ≤ B` then the count of the factored program with the paper's
    parameters is at most `|𝒞| + 2√B + log₂(√B + 2) + 2`. -/
theorem factoredEval_mults_le_real (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) {m : ℕ}
    (hm : 2 ≤ m) (c1 : R) (q : ℕ → R) (x : V) {B : ℝ} (hB : (m : ℝ) ≤ B) :
    ((factoredEval O c rec (BGVNoise.kOf m) (BGVNoise.gOf m) c1 q x).mults : ℝ) ≤
      c.len + 2 * Real.sqrt B + Real.logb 2 (Real.sqrt B + 2) + 2 := by
  rw [factoredEval_mults_kOf O c rec hm]
  have h1 := PSCount.psCount_le (m := m) (by omega)
  have h2 : Real.sqrt m ≤ Real.sqrt B := Real.sqrt_le_sqrt hB
  have h3 : Real.logb 2 (Real.sqrt m + 2) ≤ Real.logb 2 (Real.sqrt B + 2) := by
    apply Real.logb_le_logb_of_le (by norm_num)
    · have := Real.sqrt_nonneg (m : ℝ); linarith
    · linarith
  push_cast
  linarith

/-- **Proposition "The evaluator spends ρ".**  If `deg Q = m ≤ |Ω|/r` (with `m ≥ 2`),
    the factored program with the paper's PS parameters uses at most
    `|𝒞| + 2√(|T|/ρ) + log₂(√(|T|/ρ) + 2) + 2` non-scalar multiplications, where
    `ρ = r|T|/|Ω|` is the effective order.  The additive term is logarithmic, not
    constant: it contains the `⌈log₂ g⌉` giant-step squarings. -/
theorem evaluator_spends_rho (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) {m : ℕ}
    (hm : 2 ≤ m) (c1 : R) (q : ℕ → R) (x : V) {r T Ω : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hΩ : 0 < Ω) (hdeg : (m : ℝ) ≤ Ω / r) :
    ((factoredEval O c rec (BGVNoise.kOf m) (BGVNoise.gOf m) c1 q x).mults : ℝ) ≤
      c.len + 2 * Real.sqrt (T / PSCount.rho r T Ω) +
        Real.logb 2 (Real.sqrt (T / PSCount.rho r T Ω) + 2) + 2 := by
  rw [← PSCount.div_r_eq_div_rho hr hT hΩ]
  exact factoredEval_mults_le_real O c rec hm c1 q x hdeg

/-! ## 2. The composed evaluation (Algorithm 2) -/

/-- **ComposedEval** (Algorithm 2) as one counted program:
    Phase 1 the power chain; Phases 2–4 Paterson–Stockmeyer on `C` with parameters
    `(k, g)`; Phase 5 the orbit product of length `d`; Phase 6 the assembly
    `c · Mul(o, u) + c₁ · x`. -/
def composedEval (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g d : ℕ) (c1 cc : R)
    (q : ℕ → R) (x : V) : Counted V := do
  let regs ← runChain O x c.steps [x]
  let Cv ← psEval O rec k g q (regs.getD c.iY x)
  let o ← orbit O Cv d
  let p ← cmul O o (regs.getD c.iU x)
  pure (O.add (O.smul cc p) (O.smul c1 x))

/-- **Count of ComposedEval**: the phase sum
    `|𝒞| + (k−2) + ⌈log₂ g⌉ + (g−1) + ℓ_d + 1` with `ℓ_d = Galois.orbSteps d`. -/
theorem composedEval_mults (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g d : ℕ)
    (c1 cc : R) (q : ℕ → R) (x : V) (hg : 2 ≤ g) :
    (composedEval O c rec k g d c1 cc q x).mults =
      c.len + (k - 2) + Nat.clog 2 g + (g - 1) + Galois.orbSteps d + 1 := by
  simp only [composedEval, Counted.bind_mults, Counted.pure_mults, cmul_mults,
    runChain_mults, psEval_mults O rec k g q _ hg, orbit_mults, PowChain.len]
  omega

/-- ComposedEval uses `ℓ_d` automorphisms. -/
theorem composedEval_auts (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g d : ℕ)
    (c1 cc : R) (q : ℕ → R) (x : V) :
    (composedEval O c rec k g d c1 cc q x).auts = Galois.orbSteps d := by
  simp only [composedEval, Counted.bind_auts, Counted.pure_auts, cmul_auts,
    runChain_auts, psEval_auts, orbit_auts]
  omega

section ComposedVal
variable [CommRing R] (φ : R →+* R)

/-- **Value of ComposedEval**:
    `c₁·x + x^s·(c·∏_{i<d} φⁱ(Σ_{e<kg} q_e (x^r)^e))`. -/
theorem composedEval_val {c : PowChain} {r s dY dU : ℕ} (hc : c.Reaches r s dY dU)
    {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ} (hk : 2 ≤ k) (hg : 1 ≤ g) (d : ℕ)
    (c1 cc : R) (q : ℕ → R) (x : DVal R) :
    ((composedEval (valOps φ) c rec k g d c1 cc q x).val).v =
      c1 * x.v + x.v ^ s *
        (cc * Galois.orbProd φ d (∑ e ∈ Finset.range (k * g), q e * (x.v ^ r) ^ e)) := by
  obtain ⟨hY, hU⟩ := hc
  have hYv := (runChain_get φ x c.steps c.iY).1
  have hUv := (runChain_get φ x c.steps c.iU).1
  simp only [hY] at hYv
  simp only [hU] at hUv
  simp only [composedEval, Counted.bind_val, Counted.pure_val, cmul_val, valOps_add,
    valOps_smul, valOps_mul]
  rw [orbit_val, psEval_val φ hrec hk hg, hYv, hUv]
  ring

/-- **Depth of ComposedEval, balanced recipe**: exactly
    `δ_Y + ⌈log₂ k⌉ + ⌈log₂ g⌉ + ℓ_d + 1` above the input. -/
theorem composedEval_depth_bal {c : PowChain} {r s dY dU : ℕ} (hc : c.Reaches r s dY dU)
    {k g d : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g) (hd : 1 ≤ d)
    (hdU : dU ≤ dY + Nat.clog 2 k + Nat.clog 2 g + Galois.orbSteps d)
    (c1 cc : R) (q : ℕ → R) (x : DVal R) :
    ((composedEval (valOps φ) c bal k g d c1 cc q x).val).depth =
      x.depth + dY + Nat.clog 2 k + Nat.clog 2 g + Galois.orbSteps d + 1 := by
  obtain ⟨hY, hU⟩ := hc
  have hYd := (runChain_get φ x c.steps c.iY).2
  have hUd := (runChain_get φ x c.steps c.iU).2
  simp only [hY] at hYd
  simp only [hU] at hUd
  simp only [composedEval, Counted.bind_val, Counted.pure_val, cmul_val, valOps_add,
    valOps_smul, valOps_mul]
  rw [orbit_depth φ _ hd, psEval_depth_bal φ hk hg, hYd, hUd]
  omega

/-- **Proposition "Cost of ComposedEval" with Lemma "Correctness".**  Let
    `P = c₁X + X^{r−1}Q(X^r)` and `c·Orb_d(C) = Q + Γ·H` (the coset relation), with
    `natDegree C < k·g`.  For every `x` with `x^r` Frobenius-fixed and `Γ(x^r) = 0`,
    one program
    * returns `P(x)`,
    * uses exactly `|𝒞| + (k−2) + ⌈log₂ g⌉ + (g−1) + ℓ_d + 1` non-scalar
      multiplications,
    * uses exactly `ℓ_d` automorphisms,
    where `ℓ_d = Galois.orbSteps d` satisfies `ℓ_d + 1 = ⌊log₂ d⌋ + wt(d)`
    (`orbSteps_add_one`) and `ℓ_{2^ℓ} = ℓ` (`orbSteps_two_pow`). -/
theorem composedEval_correct {c : PowChain} {r dY dU : ℕ}
    (hc : c.Reaches r (r - 1) dY dU) {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ}
    (hk : 2 ≤ k) (hg : 2 ≤ g) {c1 cc : R} {d : ℕ} {P Q Γ H Cp : R[X]}
    (hP : P = C c1 * X + X ^ (r - 1) * expand R r Q)
    (hcoset : C cc * Galois.orbProd (mapRingHom φ) d Cp = Q + Γ * H)
    (hdeg : Cp.natDegree < k * g) (x : DVal R) (hx : φ (x.v ^ r) = x.v ^ r)
    (hΓ : Γ.eval (x.v ^ r) = 0) :
    ((composedEval (valOps φ) c rec k g d c1 cc Cp.coeff x).val).v = P.eval x.v ∧
      (composedEval (valOps φ) c rec k g d c1 cc Cp.coeff x).mults =
        c.len + (k - 2) + Nat.clog 2 g + (g - 1) + Galois.orbSteps d + 1 ∧
      (composedEval (valOps φ) c rec k g d c1 cc Cp.coeff x).auts = Galois.orbSteps d := by
  refine ⟨?_, composedEval_mults _ _ _ _ _ _ _ _ _ _ hg, composedEval_auts _ _ _ _ _ _ _ _ _ _⟩
  rw [composedEval_val φ hc hrec hk (by omega), Galois.composed_correct φ hP hcoset hx hΓ,
    eval_eq_sum_range' hdeg]

/-- **ComposedEval at `d = 2^ℓ`, `r = 6`** (chain `𝒞₆`, balanced recipe): value `P(x)`,
    exactly `4 + (k−2) + ⌈log₂ g⌉ + (g−1) + ℓ + 1` non-scalar multiplications, exactly
    `ℓ = ⌈log₂ d⌉` automorphisms, and depth `δ₆ + ⌈log₂ k⌉ + ⌈log₂ g⌉ + ⌈log₂ d⌉ + 1`. -/
theorem composedEval_two_pow {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g) {c1 cc : R} {ℓ : ℕ}
    {P Q Γ H Cp : R[X]} (hP : P = C c1 * X + X ^ 5 * expand R 6 Q)
    (hcoset : C cc * Galois.orbProd (mapRingHom φ) (2 ^ ℓ) Cp = Q + Γ * H)
    (hdeg : Cp.natDegree < k * g) (x : DVal R) (hx : φ (x.v ^ 6) = x.v ^ 6)
    (hΓ : Γ.eval (x.v ^ 6) = 0) :
    ((composedEval (valOps φ) chain6 bal k g (2 ^ ℓ) c1 cc Cp.coeff x).val).v = P.eval x.v ∧
      (composedEval (valOps φ) chain6 bal k g (2 ^ ℓ) c1 cc Cp.coeff x).mults =
        4 + (k - 2) + Nat.clog 2 g + (g - 1) + ℓ + 1 ∧
      (composedEval (valOps φ) chain6 bal k g (2 ^ ℓ) c1 cc Cp.coeff x).auts = ℓ ∧
      Nat.clog 2 (2 ^ ℓ) = ℓ ∧
      ((composedEval (valOps φ) chain6 bal k g (2 ^ ℓ) c1 cc Cp.coeff x).val).depth =
        x.depth + 3 + Nat.clog 2 k + Nat.clog 2 g + ℓ + 1 := by
  obtain ⟨h1, h2, h3⟩ := composedEval_correct φ chain6_reaches validRec_bal hk hg hP hcoset
    hdeg x hx hΓ
  rw [orbSteps_two_pow] at h2 h3
  refine ⟨h1, h2, h3, Nat.clog_pow 2 ℓ (by norm_num), ?_⟩
  rw [composedEval_depth_bal φ chain6_reaches hk hg Nat.one_le_two_pow (by omega),
    orbSteps_two_pow]

/-- The depth of the balanced composed program at `d = 2^ℓ`, `r = 6`, is one less than
    the level count `L_comp = δ_r + ⌈log₂ k⌉ + ⌈log₂ g⌉ + 1 + ⌈log₂ d⌉ + 1` of the paper's
    noise appendix (`BGVNoise.NoiseModel.L_comp'`): Phases 2–4 consume
    `⌈log₂ k⌉ + ⌈log₂ g⌉` levels, not `⌈log₂ k⌉ + ⌈log₂ g⌉ + 1`. -/
theorem composedEval_depth_vs_L_comp {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g) (ℓ : ℕ)
    (c1 cc : R) (q : ℕ → R) (x : DVal R) :
    ((composedEval (valOps φ) chain6 bal k g (2 ^ ℓ) c1 cc q x).val).depth + 1 =
      x.depth + BGVNoise.NoiseModel.L_comp' 6 k g (2 ^ ℓ) := by
  rw [composedEval_depth_bal φ chain6_reaches hk hg Nat.one_le_two_pow (by omega),
    orbSteps_two_pow]
  unfold BGVNoise.NoiseModel.L_comp'
  rw [Nat.clog_pow 2 ℓ (by norm_num), BGVNoise.NoiseModel.deltaR_six]
  omega

end ComposedVal

/-! ## 3. Lemma "Character grading is degree reduction" -/

/-- The quotient `Q = Σ_j c_{rj+s} Y^j` of a polynomial supported on the residue class
    `s` modulo `r`. -/
noncomputable def residueQuot [CommRing R] (r s : ℕ) (P : R[X]) : R[X] :=
  ∑ j ∈ Finset.range (P.natDegree / r + 1), C (P.coeff (r * j + s)) * X ^ j

theorem residueQuot_coeff [CommRing R] {r : ℕ} (hr : 0 < r) (s : ℕ) (P : R[X]) (j : ℕ) :
    (residueQuot r s P).coeff j = P.coeff (r * j + s) := by
  unfold residueQuot
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hj : j < P.natDegree / r + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [Finset.sum_eq_zero]
    · symm
      apply coeff_eq_zero_of_natDegree_lt
      have h1 := Nat.lt_mul_div_succ P.natDegree hr
      have h2 : r * (P.natDegree / r + 1) ≤ r * j := Nat.mul_le_mul_left r (by omega)
      omega
    · intro b hb
      rw [Finset.mem_range] at hb
      rw [if_neg (by omega), mul_zero]

/-- **Lemma "Character grading is degree reduction", polynomial form, general residue.**
    If every exponent in the support of `P` is `≡ s (mod r)` (`s < r`), then
    `P = X^s · Q(X^r)` for the explicit `Q = residueQuot r s P = Σ_j c_{rj+s} Y^j`, and
    `deg Q ≤ deg P / r`. -/
theorem residue_class_factor [CommRing R] {r s : ℕ} (hr : 0 < r) (hs : s < r) (P : R[X])
    (hsupp : ∀ k, P.coeff k ≠ 0 → k % r = s) :
    P = X ^ s * expand R r (residueQuot r s P) ∧
      (residueQuot r s P).natDegree ≤ P.natDegree / r := by
  constructor
  · ext n
    rw [coeff_X_pow_mul', coeff_expand hr, residueQuot_coeff hr]
    by_cases hn : n % r = s
    · have hle : s ≤ n := by
        have := Nat.mod_le n r; omega
      rw [if_pos hle]
      have hdiv : n - s = r * (n / r) := by
        have := Nat.div_add_mod n r; omega
      have hd : r ∣ n - s := ⟨n / r, hdiv⟩
      rw [if_pos hd, hdiv, Nat.mul_div_cancel_left _ hr]
      congr 1
      have := Nat.div_add_mod n r; omega
    · have hP : P.coeff n = 0 := by
        by_contra hne
        exact hn (hsupp n hne)
      rw [hP]
      split_ifs with hle hd
      · exfalso
        obtain ⟨m, hm⟩ := hd
        apply hn
        have hk : n = r * m + s := by omega
        rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
      · rfl
      · rfl
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [residueQuot_coeff hr]
    apply coeff_eq_zero_of_natDegree_lt
    have h1 := Nat.lt_mul_div_succ P.natDegree hr
    have h2 : r * (P.natDegree / r + 1) ≤ r * N := Nat.mul_le_mul_left r (by omega)
    omega

/-- **Lemma "Character grading is degree reduction".**  Over a field, if `σ_A P = A^s P`
    (that is, `P(AX) = A^s·P(X)`) with `A` of exact order `r`, then
    `P = X^{s mod r} · Q(X^r)` with `Q = residueQuot r (s mod r) P` and
    `deg Q ≤ deg P / r`. -/
theorem isotypic_factor {K : Type u} [Field K] {A : K} {r : ℕ} (hAr : A ^ r = 1)
    (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) (s : ℕ) (P : K[X])
    (hcov : P.comp (C A * X) = C (A ^ s) * P) :
    P = X ^ (s % r) * expand K r (residueQuot r (s % r) P) ∧
      (residueQuot r (s % r) P).natDegree ≤ P.natDegree / r := by
  apply residue_class_factor (by omega) (Nat.mod_lt _ (by omega))
  intro k hk
  by_contra hne
  apply hk
  refine OrderR.isotypic_support hAr hord hr s P.coeff ?_ k ?_
  · intro n
    have := congrArg (fun p => p.coeff n) hcov
    simp only [comp_C_mul_X_coeff, coeff_C_mul] at this
    rw [mul_comm, this]
  · exact hne

/-- **Lemma "Character grading is degree reduction", evaluation.**  For
    `P = X^s·Q(X^r)`, any power chain reaching `x^r` and `x^s`, a valid recipe and PS
    parameters `k ≥ 2`, `g ≥ 2` with `natDegree Q < k·g`, the factored program (with
    `c₁ = 0`) returns `P(x)` in `|𝒞| + ((k−2) + ⌈log₂ g⌉ + (g−1)) + 1` non-scalar
    multiplications. -/
theorem isotypic_eval [CommRing R] (φ : R →+* R) {c : PowChain} {r s dY dU : ℕ}
    (hc : c.Reaches r s dY dU) {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ}
    (hk : 2 ≤ k) (hg : 2 ≤ g) {P Q : R[X]} (hP : P = X ^ s * expand R r Q)
    (hQ : Q.natDegree < k * g) (x : DVal R) :
    ((factoredEval (valOps φ) c rec k g 0 Q.coeff x).val).v = P.eval x.v ∧
      (factoredEval (valOps φ) c rec k g 0 Q.coeff x).mults =
        c.len + ((k - 2) + Nat.clog 2 g + (g - 1)) + 1 := by
  refine ⟨?_, factoredEval_mults _ _ _ _ _ _ _ _ hg⟩
  rw [factoredEval_eval φ hc hrec hk (by omega) 0 Q hQ x, hP]
  simp

/-- **Lemma "Character grading is degree reduction", count.**  With the sequential
    chain (`1 ≤ s < r`), the paper's PS parameters for `m = deg Q ≥ 2`, and
    `deg Q ≤ D/r`, the program of `isotypic_eval` uses at most
    `(r − 1) + 2√(D/r) + log₂(√(D/r) + 2) + 2` non-scalar multiplications. -/
theorem isotypic_eval_count (O : Ops R V) (rec : ℕ → ℕ × ℕ) {r s m : ℕ} (hr : 1 ≤ r)
    (hm : 2 ≤ m) (c1 : R) (q : ℕ → R) (x : V) {D : ℝ} (hD : (m : ℝ) ≤ D / r) :
    ((factoredEval O (seqChainAt r s) rec (BGVNoise.kOf m) (BGVNoise.gOf m) c1 q x).mults : ℝ)
      ≤ (r - 1 : ℝ) + 2 * Real.sqrt (D / r) + Real.logb 2 (Real.sqrt (D / r) + 2) + 2 := by
  have h := factoredEval_mults_le_real O (seqChainAt r s) rec hm c1 q x hD
  rw [seqChainAt_len, Nat.cast_sub hr] at h
  simpa using h

end CountedEval
