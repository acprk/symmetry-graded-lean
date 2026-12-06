/-
  ClauseBounds.lean

  Tools for the comparison and asymptotic clauses of the evaluation statements of

    "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping".

  The counted programs are those of `CountedEval.lean` / `CountedCost.lean`.  This file
  adds, with no unproved placeholders:

  * `genericEval`            generic Paterson–Stockmeyer on `P` itself: the same `psEval`,
                             with the paper's parameters `k = ⌈√D⌉ = kOf D`,
                             `g = ⌈(D+1)/k⌉ = gOf D` for `D = deg P`, run at `x`.
      `genericEval_eval`, `genericEval_mults`, `genericEval_auts`, `genericEval_depth_bal`.
  * `genericCount N = psCount (N − 1)`   the generic count for a polynomial of degree
                             `N − 1` (`N = |S_A|`),
    `foldedCount len m = len + psCount m + 1`   the count of the factored program.
  * `psCount_ge`             `2√(m+1) − 2 ≤ psCount m`             (lower bound)
    `psCount_ge_log`         `2√(m+1) + log₂√m − 4 ≤ psCount m`    (the additive term is
                             logarithmic, not constant)
    `psCount_additive_unbounded`   for every `c` some `m` has `psCount m > 2√(m+2) + c`.
  * `genericCount_ge/le/abs`, `foldedCount_le/ge/abs`   two-sided explicit bounds.
  * `clog_kOf_add_clog_gOf_le`, `clog_succ_le_clog_kOf_add_clog_gOf`
                             `⌈log₂(m+1)⌉ ≤ ⌈log₂ k⌉ + ⌈log₂ g⌉ ≤ ⌈log₂ m⌉ + 1`.
  * `tendsto_ratio`, `tendsto_ratio_sqrt`   the limit of a ratio of two counts from
                             their two-sided bounds.
-/
import Mathlib
import SymmetryGraded.CountedCost

namespace ClauseBounds

open BGVNoise CountedEval Filter Topology Polynomial

universe u

variable {R : Type u} {V : Type u}

/-! ## 1. Lower bounds for the Paterson–Stockmeyer count -/

/-- AM–GM in the form used here: `t ≤ k·g ⟹ 2√t ≤ k + g`. -/
theorem two_sqrt_le_add {k g : ℕ} {t : ℝ} (h : t ≤ (k : ℝ) * g) :
    2 * Real.sqrt t ≤ k + g := by
  have h1 : Real.sqrt t ≤ ((k : ℝ) + g) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg ((k : ℝ) - g)]
  linarith

/-- `2√(t+1) ≤ 2√t + 1` for `t ≥ 1`. -/
theorem two_sqrt_succ_le {t : ℝ} (ht : 1 ≤ t) :
    2 * Real.sqrt (t + 1) ≤ 2 * Real.sqrt t + 1 := by
  have h1 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht
  have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
  have h3 : Real.sqrt (t + 1) ≤ Real.sqrt t + 1 / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  linarith

/-- `1 ≤ log₂(√B + 2)`. -/
theorem one_le_logb_sqrt_add_two (B : ℝ) : 1 ≤ Real.logb 2 (Real.sqrt B + 2) := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2)
    (by linarith [Real.sqrt_nonneg B] : (2 : ℝ) ≤ Real.sqrt B + 2)
  rwa [Real.logb_self_eq_one (by norm_num)] at h

/-- `2√(m+1) + ⌈log₂ g⌉ ≤ psCount m + 3`: the baby and giant parameters satisfy
    `k·g ≥ m + 1`, hence `k + g ≥ 2√(m+1)`. -/
theorem psCount_add_three_ge {m : ℕ} (hm : 2 ≤ m) :
    2 * Real.sqrt (m + 1) + Nat.clog 2 (gOf m) ≤ (PSCount.psCount m : ℝ) + 3 := by
  have he := PSCount.psCount_eq (kOf_ge_two hm)
  have hs := (gOf_spec m).1
  have h1 : ((m : ℝ) + 1) ≤ (kOf m : ℝ) * gOf m := by exact_mod_cast hs
  have h2 := two_sqrt_le_add h1
  have h3 : (PSCount.psCount m : ℝ) + 3 = kOf m + gOf m + Nat.clog 2 (gOf m) := by
    exact_mod_cast he
  linarith

/-- **Lower bound for the PS count**: `2√(m+1) − 2 ≤ psCount m` for `m ≥ 2`. -/
theorem psCount_ge {m : ℕ} (hm : 2 ≤ m) :
    2 * Real.sqrt (m + 1) - 2 ≤ (PSCount.psCount m : ℝ) := by
  have h := psCount_add_three_ge hm
  have hc : 1 ≤ Nat.clog 2 (gOf m) := Nat.clog_pos (by norm_num) (gOf_ge_two hm)
  have hc' : (1 : ℝ) ≤ Nat.clog 2 (gOf m) := by exact_mod_cast hc
  linarith

/-- `√m ≤ 2g`. -/
theorem sqrt_le_two_gOf (m : ℕ) : Real.sqrt m ≤ 2 * (gOf m : ℝ) := by
  have hs := (gOf_spec m).1
  have h1 : ((m : ℝ) + 1) ≤ (kOf m : ℝ) * gOf m := by exact_mod_cast hs
  have hk := PSCount.kOf_le_sqrt_add_one m
  have hs0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hsq : Real.sqrt m ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
  have hg0 : (0 : ℝ) ≤ gOf m := Nat.cast_nonneg _
  by_contra hcon
  rw [not_le] at hcon
  have h2 : (kOf m : ℝ) * gOf m ≤ (Real.sqrt m + 1) * gOf m :=
    mul_le_mul_of_nonneg_right hk hg0
  nlinarith [mul_pos (by linarith : (0 : ℝ) < Real.sqrt m + 1)
    (by linarith : (0 : ℝ) < Real.sqrt m - 2 * gOf m), sq_nonneg (Real.sqrt m - 1)]

/-- `log₂ n ≤ ⌈log₂ n⌉`. -/
theorem logb_le_clog {n : ℕ} (hn : 1 ≤ n) : Real.logb 2 n ≤ Nat.clog 2 n := by
  have h := Nat.le_pow_clog (b := 2) (by norm_num) n
  have h' : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n) := by exact_mod_cast h
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc Real.logb 2 n ≤ Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 n)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos h'
    _ = Nat.clog 2 n := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- **The additive term of the PS count is logarithmic**:
    `2√(m+1) + log₂√m − 4 ≤ psCount m` for `m ≥ 2`. -/
theorem psCount_ge_log {m : ℕ} (hm : 2 ≤ m) :
    2 * Real.sqrt (m + 1) + Real.logb 2 (Real.sqrt m) - 4 ≤ (PSCount.psCount m : ℝ) := by
  have h := psCount_add_three_ge hm
  have hg := gOf_ge_two hm
  have h1 := logb_le_clog (n := gOf m) (by omega)
  have h2 := sqrt_le_two_gOf m
  have hspos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  have hg0 : (gOf m : ℝ) ≠ 0 := by exact_mod_cast (by omega : gOf m ≠ 0)
  have h3 : Real.logb 2 (Real.sqrt m) ≤ Real.logb 2 (gOf m) + 1 := by
    have h4 : Real.logb 2 (Real.sqrt m) ≤ Real.logb 2 (2 * (gOf m : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) hspos h2
    rw [Real.logb_mul (by norm_num) hg0, Real.logb_self_eq_one (by norm_num)] at h4
    linarith
  linarith

/-- **No constant additive term.**  For every `c` there is a degree `m ≥ 2` with
    `psCount m > 2√(m+2) + c`.  Hence `2√(deg Q) + O(1)` is not a valid bound for the
    Paterson–Stockmeyer count with `⌈log₂ g⌉` giant-step squarings; the additive term is
    `Θ(log deg Q)`. -/
theorem psCount_additive_unbounded (c : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧ 2 * Real.sqrt ((m : ℝ) + 2) + c < (PSCount.psCount m : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (c + 5)
  have hpow : 2 ≤ 2 ^ (n + 1) := by
    have h1 := Nat.one_le_two_pow (n := n)
    have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    omega
  have hm : 2 ≤ (2 ^ (n + 1)) ^ 2 := by nlinarith
  refine ⟨(2 ^ (n + 1)) ^ 2, hm, ?_⟩
  have h := psCount_ge_log hm
  have hsqrt : Real.sqrt (((2 ^ (n + 1)) ^ 2 : ℕ) : ℝ) = 2 ^ (n + 1) := by
    push_cast
    exact Real.sqrt_sq (by positivity)
  have hlog : Real.logb 2 ((2 : ℝ) ^ (n + 1)) = (n : ℝ) + 1 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    push_cast; ring
  rw [hsqrt, hlog] at h
  have h0 : (0 : ℝ) ≤ (((2 ^ (n + 1)) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h5 := two_sqrt_succ_le (t := (((2 ^ (n + 1)) ^ 2 : ℕ) : ℝ) + 1) (by linarith)
  have h6 : (((2 ^ (n + 1)) ^ 2 : ℕ) : ℝ) + 2 = (((2 ^ (n + 1)) ^ 2 : ℕ) : ℝ) + 1 + 1 := by
    ring
  rw [h6]
  linarith

/-! ## 2. Generic Paterson–Stockmeyer on `P` -/

/-- **Generic Paterson–Stockmeyer** on a polynomial of degree at most `D`, evaluated at
    `x` itself: the program `psEval` with the paper's parameters `k = ⌈√D⌉`,
    `g = ⌈(D+1)/k⌉`.  This is the evaluator the factored one is compared against. -/
def genericEval (O : Ops R V) (rec : ℕ → ℕ × ℕ) (D : ℕ) (q : ℕ → R) (x : V) : Counted V :=
  psEval O rec (kOf D) (gOf D) q x

/-- The generic count for a polynomial of degree `N − 1` (`N = |S_A|` points). -/
def genericCount (N : ℕ) : ℕ := PSCount.psCount (N - 1)

/-- The count of the factored program: chain, PS on `Q` of degree `m`, assembly. -/
def foldedCount (len m : ℕ) : ℕ := len + PSCount.psCount m + 1

/-- The generic program uses exactly `psCount D` non-scalar multiplications. -/
theorem genericEval_mults (O : Ops R V) (rec : ℕ → ℕ × ℕ) {D : ℕ} (hD : 2 ≤ D)
    (q : ℕ → R) (x : V) :
    (genericEval O rec D q x).mults = PSCount.psCount D := by
  unfold genericEval
  rw [psEval_mults O rec _ _ q x (gOf_ge_two hD)]
  rfl

/-- On `N ≥ 3` points (degree `N − 1`) the generic program uses `genericCount N`. -/
theorem genericEval_mults_card (O : Ops R V) (rec : ℕ → ℕ × ℕ) {N : ℕ} (hN : 3 ≤ N)
    (q : ℕ → R) (x : V) :
    (genericEval O rec (N - 1) q x).mults = genericCount N :=
  genericEval_mults O rec (by omega) q x

/-- The generic program uses no automorphism. -/
theorem genericEval_auts (O : Ops R V) (rec : ℕ → ℕ × ℕ) (D : ℕ) (q : ℕ → R) (x : V) :
    (genericEval O rec D q x).auts = 0 :=
  psEval_auts O rec _ _ q x

/-- The factored program with the paper's parameters uses `foldedCount |𝒞| m`. -/
theorem factoredEval_mults_folded (O : Ops R V) (c : PowChain) (rec : ℕ → ℕ × ℕ) {m : ℕ}
    (hm : 2 ≤ m) (c1 : R) (q : ℕ → R) (x : V) :
    (factoredEval O c rec (kOf m) (gOf m) c1 q x).mults = foldedCount c.len m :=
  factoredEval_mults_kOf O c rec hm c1 q x

section GenericVal
variable [CommRing R] (φ : R →+* R)

/-- The generic program returns `P(x)` whenever `natDegree P ≤ D`. -/
theorem genericEval_eval {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {D : ℕ} (hD : 2 ≤ D)
    (P : R[X]) (hP : P.natDegree ≤ D) (x : DVal R) :
    ((genericEval (valOps φ) rec D P.coeff x).val).v = P.eval x.v :=
  psEval_val_poly φ hrec (kOf_ge_two hD) (by have := gOf_ge_two hD; omega) P
    (lt_of_le_of_lt hP (lt_kOf_mul_gOf D)) x

/-- Depth of the generic program, balanced recipe: `⌈log₂ k⌉ + ⌈log₂ g⌉` above `x`. -/
theorem genericEval_depth_bal {D : ℕ} (hD : 2 ≤ D) (q : ℕ → R) (x : DVal R) :
    ((genericEval (valOps φ) bal D q x).val).depth =
      x.depth + Nat.clog 2 (kOf D) + Nat.clog 2 (gOf D) :=
  psEval_depth_bal φ (kOf_ge_two hD) (gOf_ge_two hD) q x

end GenericVal

/-! ## 3. Two-sided bounds for the two counts -/

/-- `2√N − 2 ≤ genericCount N`. -/
theorem genericCount_ge {N : ℕ} (hN : 3 ≤ N) :
    2 * Real.sqrt N - 2 ≤ (genericCount N : ℝ) := by
  have h := psCount_ge (m := N - 1) (by omega)
  have h1 : ((N - 1 : ℕ) : ℝ) + 1 = N := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1] at h
  exact h

/-- `genericCount N ≤ 2√N + log₂(√N + 2) + 1`. -/
theorem genericCount_le {N : ℕ} (hN : 2 ≤ N) :
    (genericCount N : ℝ) ≤ 2 * Real.sqrt N + Real.logb 2 (Real.sqrt N + 2) + 1 := by
  have h := PSCount.psCount_le (m := N - 1) (by omega)
  have hle : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have h2 := Real.sqrt_le_sqrt hle
  have h3 : Real.logb 2 (Real.sqrt ((N - 1 : ℕ) : ℝ) + 2) ≤ Real.logb 2 (Real.sqrt N + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  unfold genericCount
  linarith

/-- `|genericCount N − 2√N| ≤ log₂(√N + 2) + 2`. -/
theorem genericCount_abs {N : ℕ} (hN : 3 ≤ N) :
    |(genericCount N : ℝ) - 2 * Real.sqrt N| ≤ Real.logb 2 (Real.sqrt N + 2) + 2 := by
  have h1 := genericCount_ge hN
  have h2 := genericCount_le (N := N) (by omega)
  have h3 := one_le_logb_sqrt_add_two (N : ℝ)
  rw [abs_le]
  constructor <;> linarith

/-- `foldedCount len m ≤ len + 2√B + log₂(√B + 2) + 2` when `m ≤ B`. -/
theorem foldedCount_le (len : ℕ) {m : ℕ} (hm : 2 ≤ m) {B : ℝ} (hB : (m : ℝ) ≤ B) :
    (foldedCount len m : ℝ) ≤ len + 2 * Real.sqrt B + Real.logb 2 (Real.sqrt B + 2) + 2 := by
  have h1 := PSCount.psCount_le (m := m) (by omega)
  have h2 : Real.sqrt m ≤ Real.sqrt B := Real.sqrt_le_sqrt hB
  have h3 : Real.logb 2 (Real.sqrt m + 2) ≤ Real.logb 2 (Real.sqrt B + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  unfold foldedCount
  push_cast
  linarith

/-- `len + 2√(m+1) − 1 ≤ foldedCount len m`. -/
theorem foldedCount_ge' (len : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (len : ℝ) + 2 * Real.sqrt (m + 1) - 1 ≤ foldedCount len m := by
  have h := psCount_ge hm
  unfold foldedCount
  push_cast
  linarith

/-- `len + 2√B − 2 ≤ foldedCount len m` when `B ≤ m + 2`. -/
theorem foldedCount_ge (len : ℕ) {m : ℕ} (hm : 2 ≤ m) {B : ℝ} (hB : B ≤ (m : ℝ) + 2) :
    (len : ℝ) + 2 * Real.sqrt B - 2 ≤ foldedCount len m := by
  have h1 := foldedCount_ge' len hm
  have h2 : Real.sqrt B ≤ Real.sqrt ((m : ℝ) + 1 + 1) := Real.sqrt_le_sqrt (by linarith)
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 := two_sqrt_succ_le (t := (m : ℝ) + 1) (by linarith)
  linarith

/-- `|foldedCount len m − 2√B| ≤ log₂(√B + 2) + len + 2` when `m ≤ B ≤ m + 2`. -/
theorem foldedCount_abs (len : ℕ) {m : ℕ} (hm : 2 ≤ m) {B : ℝ} (h1 : (m : ℝ) ≤ B)
    (h2 : B ≤ (m : ℝ) + 2) :
    |(foldedCount len m : ℝ) - 2 * Real.sqrt B| ≤
      Real.logb 2 (Real.sqrt B + 2) + len + 2 := by
  have h3 := foldedCount_le len hm h1
  have h4 := foldedCount_ge len hm h2
  have h5 := one_le_logb_sqrt_add_two B
  have h6 : (0 : ℝ) ≤ len := Nat.cast_nonneg len
  rw [abs_le]
  constructor <;> linarith

/-! ## 4. Depth: `⌈log₂(m+1)⌉ ≤ ⌈log₂ k⌉ + ⌈log₂ g⌉ ≤ ⌈log₂ m⌉ + 1` -/

/-- `⌈log₂ k⌉ + ⌈log₂ g⌉ ≤ ⌈log₂ m⌉ + 1` for `k = ⌈√m⌉`, `g = ⌈(m+1)/k⌉`, `m ≥ 2`.
    The constant `1` is attained (`m = 2, 4, 16`). -/
theorem clog_kOf_add_clog_gOf_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 (kOf m) + Nat.clog 2 (gOf m) ≤ Nat.clog 2 m + 1 := by
  have hk := kOf_ge_two hm
  have hg := gOf_ge_two hm
  have ha : 1 ≤ Nat.clog 2 (kOf m) := Nat.clog_pos (by norm_num) hk
  have hb : 1 ≤ Nat.clog 2 (gOf m) := Nat.clog_pos (by norm_num) hg
  have h1 := two_pow_pred_clog_lt (n := kOf m) hk
  have h2 := two_pow_pred_clog_lt (n := gOf m) hg
  have hspec := (gOf_spec m).2
  by_contra hcon
  rw [not_le] at hcon
  have h3 : m ≤ 2 ^ (Nat.clog 2 m) := Nat.le_pow_clog (by norm_num) m
  have h4 : 2 ^ (Nat.clog 2 m) ≤
      2 ^ (Nat.clog 2 (kOf m) - 1 + (Nat.clog 2 (gOf m) - 1)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at h4
  have h5 : (2 ^ (Nat.clog 2 (kOf m) - 1) + 1) * 2 ^ (Nat.clog 2 (gOf m) - 1) ≤
      kOf m * (gOf m - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h6 : 0 < 2 ^ (Nat.clog 2 (gOf m) - 1) := Nat.two_pow_pos _
  rw [Nat.add_mul, one_mul] at h5
  omega

theorem clog_instances :
    Nat.clog 2 (kOf 4) + Nat.clog 2 (gOf 4) = Nat.clog 2 4 + 1 ∧
      Nat.clog 2 (kOf 16) + Nat.clog 2 (gOf 16) = Nat.clog 2 16 + 1 := by
  have k4 : kOf 4 = 2 := by norm_num [kOf, Nat.sqrt]
  have g4 : gOf 4 = 3 := by rw [gOf, k4]
  have k16 : kOf 16 = 4 := by norm_num [kOf, Nat.sqrt]
  have g16 : gOf 16 = 5 := by rw [gOf, k16]
  rw [k4, g4, k16, g16]
  decide

/-- `⌈log₂(m+1)⌉ ≤ ⌈log₂ k⌉ + ⌈log₂ g⌉`, because `k·g ≥ m + 1`. -/
theorem clog_succ_le_clog_kOf_add_clog_gOf (m : ℕ) :
    Nat.clog 2 (m + 1) ≤ Nat.clog 2 (kOf m) + Nat.clog 2 (gOf m) := by
  apply Nat.clog_le_of_le_pow
  have h1 := (gOf_spec m).1
  have h2 : kOf m ≤ 2 ^ Nat.clog 2 (kOf m) := Nat.le_pow_clog (by norm_num) _
  have h3 : gOf m ≤ 2 ^ Nat.clog 2 (gOf m) := Nat.le_pow_clog (by norm_num) _
  rw [pow_add]
  exact le_trans h1 (Nat.mul_le_mul h2 h3)

/-! ## 5. Limits of ratios of counts -/

/-- `(log₂(√N + 2) + K) / (2√N) → 0` as `N → ∞`. -/
theorem tendsto_log_err {ι : Type*} {l : Filter ι} {N : ι → ℝ} (hN : Tendsto N l atTop)
    (K : ℝ) :
    Tendsto (fun i => (Real.logb 2 (Real.sqrt (N i) + 2) + K) / (2 * Real.sqrt (N i))) l
      (𝓝 0) := by
  have hs : Tendsto (fun i => Real.sqrt (N i)) l atTop := Real.tendsto_sqrt_atTop.comp hN
  have hy : Tendsto (fun i => Real.sqrt (N i) + 2) l atTop :=
    tendsto_atTop_add_const_right _ _ hs
  have h1 : Tendsto (fun i => Real.log (Real.sqrt (N i) + 2) ^ 1 /
      (1 * (Real.sqrt (N i) + 2) + (-2))) l (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp hy
  have h2 : Tendsto (fun i => K / Real.sqrt (N i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have h3 := (h1.const_mul (1 / (2 * Real.log 2))).add (h2.const_mul (1 / 2))
  simp only [mul_zero, add_zero] at h3
  refine h3.congr (fun i => ?_)
  simp only [Real.logb, pow_one, one_mul, add_neg_cancel_right]
  ring

/-- **Ratio lemma.**  If `|G − u| ≤ e` and `|C − u/s| ≤ e` eventually, with `u → ∞`,
    `e/u → 0` and `s → s₀ > 0`, then `G/C → s₀`. -/
theorem tendsto_ratio {ι : Type*} {l : Filter ι} {u e s G C : ι → ℝ} {s0 : ℝ}
    (hs0 : 0 < s0) (hu : Tendsto u l atTop) (he : Tendsto (fun i => e i / u i) l (𝓝 0))
    (hs : Tendsto s l (𝓝 s0)) (hG : ∀ᶠ i in l, |G i - u i| ≤ e i)
    (hC : ∀ᶠ i in l, |C i - u i / s i| ≤ e i) :
    Tendsto (fun i => G i / C i) l (𝓝 s0) := by
  have hupos : ∀ᶠ i in l, 0 < u i := hu.eventually_gt_atTop 0
  have hG1 : Tendsto (fun i => G i / u i - 1) l (𝓝 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [hG, hupos] with i h1 h2
    rw [Real.norm_eq_abs]
    have h3 : G i / u i - 1 = (G i - u i) / u i := by
      rw [sub_div, div_self h2.ne']
    rw [h3, abs_div, abs_of_pos h2]
    exact div_le_div_of_nonneg_right h1 h2.le
  have hG2 : Tendsto (fun i => G i / u i) l (𝓝 1) := by
    have h := hG1.add_const 1
    simpa using h
  have hC1 : Tendsto (fun i => C i / u i - 1 / s i) l (𝓝 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [hC, hupos] with i h1 h2
    rw [Real.norm_eq_abs]
    have h3 : C i / u i - 1 / s i = (C i - u i / s i) / u i := by
      rw [sub_div]
      congr 1
      rw [div_div, mul_comm, ← div_div, div_self h2.ne']
    rw [h3, abs_div, abs_of_pos h2]
    exact div_le_div_of_nonneg_right h1 h2.le
  have hs1 : Tendsto (fun i => 1 / s i) l (𝓝 (1 / s0)) :=
    tendsto_const_nhds.div hs hs0.ne'
  have hC2 : Tendsto (fun i => C i / u i) l (𝓝 (1 / s0)) := by
    have h := hC1.add hs1
    simpa using h
  have h := hG2.div hC2 (by positivity)
  have hlim : (1 : ℝ) / (1 / s0) = s0 := by field_simp
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [hupos] with i h2
  exact div_div_div_cancel_right₀ h2.ne' _ _

/-- **Ratio of two counts with square-root leading terms.**  If
    `|X₁ − 2√B₁| ≤ log₂(√B₁+2) + K` and `|X₂ − 2√B₂| ≤ log₂(√B₂+2) + K` eventually, with
    `0 < B₂ ≤ B₁`, `B₁ → ∞` and `B₁/B₂ → σ > 0`, then `X₁/X₂ → √σ`. -/
theorem tendsto_ratio_sqrt {ι : Type*} {l : Filter ι} {B₁ B₂ X₁ X₂ : ι → ℝ} {σ K : ℝ}
    (hσ : 0 < σ) (hB₁ : Tendsto B₁ l atTop) (hpos : ∀ᶠ i in l, 0 < B₂ i)
    (hle : ∀ᶠ i in l, B₂ i ≤ B₁ i) (hlim : Tendsto (fun i => B₁ i / B₂ i) l (𝓝 σ))
    (h₁ : ∀ᶠ i in l,
      |X₁ i - 2 * Real.sqrt (B₁ i)| ≤ Real.logb 2 (Real.sqrt (B₁ i) + 2) + K)
    (h₂ : ∀ᶠ i in l,
      |X₂ i - 2 * Real.sqrt (B₂ i)| ≤ Real.logb 2 (Real.sqrt (B₂ i) + 2) + K) :
    Tendsto (fun i => X₁ i / X₂ i) l (𝓝 (Real.sqrt σ)) := by
  have hs : Tendsto (fun i => Real.sqrt (B₁ i / B₂ i)) l (𝓝 (Real.sqrt σ)) :=
    (Real.continuous_sqrt.tendsto σ).comp hlim
  have hsq : Tendsto (fun i => Real.sqrt (B₁ i)) l atTop := Real.tendsto_sqrt_atTop.comp hB₁
  have hu : Tendsto (fun i => 2 * Real.sqrt (B₁ i)) l atTop :=
    hsq.const_mul_atTop (by norm_num)
  refine tendsto_ratio (Real.sqrt_pos.mpr hσ) hu (tendsto_log_err hB₁ K) hs h₁ ?_
  filter_upwards [h₂, hpos, hle, hB₁.eventually_gt_atTop 0] with i h2 hp hl hb
  have e : 2 * Real.sqrt (B₁ i) / Real.sqrt (B₁ i / B₂ i) = 2 * Real.sqrt (B₂ i) := by
    rw [Real.sqrt_div hb.le]
    have h1 : Real.sqrt (B₁ i) ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    have h2' : Real.sqrt (B₂ i) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    field_simp
  rw [e]
  refine le_trans h2 ?_
  have h3 : Real.logb 2 (Real.sqrt (B₂ i) + 2) ≤ Real.logb 2 (Real.sqrt (B₁ i) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by linarith [Real.sqrt_le_sqrt hl])
  linarith

end ClauseBounds
