/-
  AlgConstruction.lean

  Lemma "Correctness of Algorithm 6" (Appendix C.2) and Lemma "Correctness" of
  Algorithm 2, ComposedEval (Section 4.2), of
  "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping",
  with the two algorithms modelled as functions.

  `Doubling.lean` proves the algebraic identities behind the two lemmas
  (`construction_correct`, `composed_correct`) with the congruence
  `c·Orb_d(C) ≡ Q (mod Γ)` as a hypothesis and without an algorithm.  Here:

  Part 1, Algorithm 6 (the offline construction).  `R` is a commutative ring, `φ` a ring
  endomorphism (the Frobenius).
  * `folded`, `Gamma`            Phase 2: the folded support `{x^r : x ∈ S, x ≠ 0}` and the
                                 padded vanishing polynomial `Γ = ∏_{y ∈ S^(r) ∪ Z}(Y − y)`;
  * `cosetMember`, `search`      Phase 3: `F = Γ + c⁻¹Q` and the search for the first unit
                                 `c` of a candidate list whose `F` passes the test `accept`;
  * `construct`                  Phases 3–4: returns `(c, C)` with `C = factor F`;
  * `cosetMember_congr`          `c·F = Q + Γ·c`, i.e. `cF ≡ Q (mod Γ)`;
  * `construct_spec`, `construct_eq_none_iff`
                                 what a returned pair satisfies; failure means that no
                                 candidate is accepted;
  * `construct_congruence`       **on return, `c·Orb_d(C) ≡ Q (mod Γ)`** (derived);
  * `construct_correct`, `construct_correct_support`
                                 `Q(y) = c·∏_{i<d} φⁱ(C(y))` on every `φ`-fixed root `y`
                                 of `Γ`, in particular at `y = x^r` for `x ∈ S`, `x ≠ 0`.
  The test `accept` (Lemma "Norm criterion") and the factoring routine `factor` are
  parameters; their specification is the hypothesis
  `hfactor : accept F → Orb_d(factor F) = F`.  The interpolation of Phase 1 and the choice of
  the pad points are not modelled: `Q`, `S`, `Z` are inputs.

  Part 2, Algorithm 2 (ComposedEval) at plaintext level.  There is NO encryption layer: the
  program acts on ring elements, `Mul` is the ring product, `τ` is `φ`, and a counter records
  the products of two non-constant values and the applications of `φ`.  The program has the
  shape of `Noise.composedEval` (which carries noise and levels but no values).
  * `powerChain`                 Phase 1, `r ∈ {4, 6}`: `(x^r, x^{r-1})`;
  * `powTable`                   Phase 2: the baby-step table `Y^i`, built by a recipe;
  * `giantPow`                   Phase 3: `Z^{2^i}` by squaring, `Z = Y^k`;
  * `block`, `psRec`             Phase 4: block sums and the Paterson–Stockmeyer recursion;
  * `Galois.orbSchedule`         Phase 5: the orbit product by the binary schedule
                                 (for `d = 2^ℓ` this is the doubling loop, `orbSteps_two_pow`);
  * `composedEval`               Phases 1–6;
  * `composedEval_value`         its value is `c₁x + x^{r-1}·c·∏_{i<d}φⁱ(C(x^r))`;
  * `composedEval_count`         its counter is `(δ + (k−2) + (1 + (⌈log₂ g⌉ − 1)) + (g−1)
                                 + ℓ_d + 1, ℓ_d)` with `δ = 3, 4` at `r = 4, 6`;
  * `composedEval_eq_PA`         **Lemma "Correctness"**: under `c·Orb_d(C) ≡ Q (mod Γ)`
                                 the value is `P_A(x)` wherever `Γ(x^r) = 0`;
  * `pipeline_correct`           Algorithm 6 followed by Algorithm 2: for EVERY `x ∈ S`
                                 (including `x = 0`) the value is `P_A(x)`.
-/
import Mathlib
import SymmetryGraded.Doubling
import SymmetryGraded.NormSchedule

namespace AlgConstruction

open Polynomial

/-! ## Part 1. Algorithm 6: the offline construction -/
section Construction
variable {R : Type*} [CommRing R]

/-- The folded support `S^(r) = {x^r : x ∈ S, x ≠ 0}` (Algorithm 5, step 7). -/
def folded [DecidableEq R] (S : Finset R) (r : ℕ) : Finset R :=
  (S.filter (fun x => x ≠ 0)).image (fun x => x ^ r)

theorem pow_mem_folded [DecidableEq R] {S : Finset R} {x : R} (hx : x ∈ S) (hx0 : x ≠ 0)
    (r : ℕ) : x ^ r ∈ folded S r :=
  Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hx0⟩, rfl⟩

/-- Algorithm 6, Phase 2: the vanishing polynomial of the folded support `Sr`, padded by the
    points `Z`. -/
noncomputable def Gamma [DecidableEq R] (Sr Z : Finset R) : R[X] := ∏ y ∈ Sr ∪ Z, (X - C y)

theorem Gamma_monic [DecidableEq R] (Sr Z : Finset R) : (Gamma Sr Z).Monic :=
  monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a

theorem Gamma_eval_eq_zero [DecidableEq R] {Sr Z : Finset R} {y : R} (hy : y ∈ Sr ∪ Z) :
    (Gamma Sr Z).eval y = 0 := by
  unfold Gamma
  rw [eval_prod]
  exact Finset.prod_eq_zero hy (by simp)

/-- Algorithm 6, Phase 3, step 5: the coset member `F = Γ + c⁻¹ Q`. -/
noncomputable def cosetMember (Γ Q : R[X]) (c : Rˣ) : R[X] := Γ + C ((c⁻¹ : Rˣ) : R) * Q

/-- `c·F = Q + Γ·c`, that is `cF ≡ Q (mod Γ)`. -/
theorem cosetMember_congr (Γ Q : R[X]) (c : Rˣ) :
    C (c : R) * cosetMember Γ Q c = Q + Γ * C (c : R) := by
  unfold cosetMember
  rw [mul_add, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]
  ring

/-- Algorithm 6, Phase 3: the first candidate `c` whose coset member passes the test. -/
noncomputable def search (accept : R[X] → Bool) (Γ Q : R[X]) (cands : List Rˣ) : Option Rˣ :=
  cands.find? (fun c => accept (cosetMember Γ Q c))

/-- Algorithm 6, Phases 3–4: search the coset, then take the factor `C = factor F`.
    Returns `none` when no candidate is accepted (step 8, `fail`). -/
noncomputable def construct (accept : R[X] → Bool) (factor : R[X] → R[X]) (Γ Q : R[X])
    (cands : List Rˣ) : Option (Rˣ × R[X]) :=
  (search accept Γ Q cands).map (fun c => (c, factor (cosetMember Γ Q c)))

/-- A returned pair `(c, C)`: `c` is a candidate, its coset member is accepted, and `C` is the
    factor of that member. -/
theorem construct_spec {accept : R[X] → Bool} {factor : R[X] → R[X]} {Γ Q : R[X]}
    {cands : List Rˣ} {c : Rˣ} {Cp : R[X]}
    (h : construct accept factor Γ Q cands = some (c, Cp)) :
    c ∈ cands ∧ accept (cosetMember Γ Q c) = true ∧ Cp = factor (cosetMember Γ Q c) := by
  unfold construct at h
  cases hs : search accept Γ Q cands with
  | none =>
      rw [hs] at h
      simp at h
  | some c' =>
      rw [hs] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs' : cands.find? (fun c => accept (cosetMember Γ Q c)) = some c' := hs
      exact ⟨List.mem_of_find?_eq_some hs', List.find?_some (p := fun c => accept (cosetMember Γ Q c)) hs', rfl⟩

/-- The construction fails exactly when no candidate is accepted. -/
theorem construct_eq_none_iff {accept : R[X] → Bool} {factor : R[X] → R[X]} {Γ Q : R[X]}
    {cands : List Rˣ} :
    construct accept factor Γ Q cands = none ↔
      ∀ c ∈ cands, accept (cosetMember Γ Q c) = false := by
  unfold construct search
  simp

/-- **Lemma "Correctness of Algorithm 6", first clause: on return,
    `c·Orb_d(C) ≡ Q (mod Γ)`.**  The congruence is derived from the returned value; the
    only hypothesis is the specification of Phase 4 (an accepted `F` is the orbit product of
    its returned factor). -/
theorem construct_congruence (φ : R →+* R) (d : ℕ) {accept : R[X] → Bool}
    {factor : R[X] → R[X]}
    (hfactor : ∀ F, accept F = true → Galois.orbProd (mapRingHom φ) d (factor F) = F)
    {Γ Q : R[X]} {cands : List Rˣ} {c : Rˣ} {Cp : R[X]}
    (h : construct accept factor Γ Q cands = some (c, Cp)) :
    C (c : R) * Galois.orbProd (mapRingHom φ) d Cp = Q + Γ * C (c : R) := by
  obtain ⟨_, hacc, rfl⟩ := construct_spec h
  rw [hfactor _ hacc, cosetMember_congr]

/-- **Lemma "Correctness of Algorithm 6", second clause.**  For the returned `(c, C)` and
    every `φ`-fixed root `y` of `Γ`: `Q(y) = c·∏_{i<d} φⁱ(C(y))`. -/
theorem construct_correct (φ : R →+* R) (d : ℕ) {accept : R[X] → Bool}
    {factor : R[X] → R[X]}
    (hfactor : ∀ F, accept F = true → Galois.orbProd (mapRingHom φ) d (factor F) = F)
    {Γ Q : R[X]} {cands : List Rˣ} {c : Rˣ} {Cp : R[X]}
    (h : construct accept factor Γ Q cands = some (c, Cp)) {y : R} (hy : φ y = y)
    (hΓ : Γ.eval y = 0) :
    Q.eval y = (c : R) * Galois.orbProd φ d (Cp.eval y) :=
  Galois.construction_correct φ (construct_congruence φ d hfactor h) hy hΓ

/-- **Lemma "Correctness of Algorithm 6" on the support.**  With `Γ` the padded vanishing
    polynomial of the folded support of `S`, for every `φ`-fixed `x ∈ S` with `x ≠ 0`:
    `Q(x^r) = c·∏_{i<d} φⁱ(C(x^r))`.  (`x = 0` is excluded: `0` is not in the folded
    support.) -/
theorem construct_correct_support [DecidableEq R] (φ : R →+* R) (d r : ℕ)
    {accept : R[X] → Bool} {factor : R[X] → R[X]}
    (hfactor : ∀ F, accept F = true → Galois.orbProd (mapRingHom φ) d (factor F) = F)
    {S Z : Finset R} {Q : R[X]} {cands : List Rˣ} {c : Rˣ} {Cp : R[X]}
    (h : construct accept factor (Gamma (folded S r) Z) Q cands = some (c, Cp)) {x : R}
    (hx : x ∈ S) (hx0 : x ≠ 0) (hφx : φ x = x) :
    Q.eval (x ^ r) = (c : R) * Galois.orbProd φ d (Cp.eval (x ^ r)) :=
  construct_correct φ d hfactor h (by rw [map_pow, hφx])
    (Gamma_eval_eq_zero (Finset.mem_union_left _ (pow_mem_folded hx hx0 r)))

end Construction

/-! ## Part 2. Algorithm 2 (ComposedEval) on ring elements -/
section Program
variable {R : Type*} [CommRing R]

/-- Operation counter: (products of two non-constant values, applications of `φ`). -/
abbrev Cnt := ℕ × ℕ

/-- Phase 1, `r = 4`: `x² `, `Y = x⁴ = (x²)²`, `u = x³ = x²·x` (3 products). -/
def chain4 (x : R) : R × R × Cnt :=
  let x2 := x * x
  (x2 * x2, x2 * x, (3, 0))

/-- Phase 1, `r = 6`: `x²`, `x³`, `Y = x⁶ = (x³)²`, `u = x⁵ = x²·x³` (4 products). -/
def chain6 (x : R) : R × R × Cnt :=
  let x2 := x * x
  let x3 := x2 * x
  (x3 * x3, x2 * x3, (4, 0))

/-- Phase 1: the power chain, returning `(Y, u, count)`. -/
def powerChain (r : ℕ) (x : R) : R × R × Cnt := if r = 4 then chain4 x else chain6 x

/-- Products in the power chain. -/
def chainMuls (r : ℕ) : ℕ := if r = 4 then 3 else 4

theorem powerChain_Y {r : ℕ} (hr : r = 4 ∨ r = 6) (x : R) : (powerChain r x).1 = x ^ r := by
  rcases hr with rfl | rfl
  · simp only [powerChain, chain4, if_true]
    ring
  · simp only [powerChain, chain6, show ¬ (6 = 4) by decide, if_false]
    ring

theorem powerChain_u {r : ℕ} (hr : r = 4 ∨ r = 6) (x : R) :
    (powerChain r x).2.1 = x ^ (r - 1) := by
  rcases hr with rfl | rfl
  · simp only [powerChain, chain4, if_true]
    ring
  · simp only [powerChain, chain6, show ¬ (6 = 4) by decide, if_false]
    ring

theorem powerChain_cnt (r : ℕ) (x : R) : (powerChain r x).2.2 = (chainMuls r, 0) := by
  unfold powerChain chainMuls
  split_ifs <;> rfl

/-- Phase 2: the table `T` with `T 0 = 1`, `T 1 = Y` and, for `2 ≤ i ≤ n`,
    `T i = T (rec i).1 * T (rec i).2`, one product per entry; returns the table and the
    number of products.  The loop of Algorithm 2 is the recipe `i ↦ (i − 1, 1)`. -/
def powTable (rec : ℕ → ℕ × ℕ) (Y : R) : ℕ → (ℕ → R) × Cnt
  | 0 => (fun i => if i = 0 then 1 else Y, (0, 0))
  | 1 => (fun i => if i = 0 then 1 else Y, (0, 0))
  | n + 2 =>
      let P := powTable rec Y (n + 1)
      (Function.update P.1 (n + 2) (P.1 (rec (n + 2)).1 * P.1 (rec (n + 2)).2),
        (P.2.1 + 1, 0))

/-- A recipe is valid when it splits every `i ≥ 2` into two smaller positive-sum parts. -/
def ValidRecipe (rec : ℕ → ℕ × ℕ) : Prop :=
  ∀ i, 2 ≤ i → (rec i).1 < i ∧ (rec i).2 < i ∧ (rec i).1 + (rec i).2 = i

/-- The sequential recipe of Algorithm 2, Phase 2. -/
theorem validRecipe_seq : ValidRecipe (fun i => (i - 1, 1)) := by
  intro i hi
  refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega

/-- The balanced recipe `i ↦ (⌊i/2⌋, ⌈i/2⌉)`. -/
theorem validRecipe_bal : ValidRecipe (fun i => (i / 2, i - i / 2)) := by
  intro i hi
  refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega

theorem powTable_val {rec : ℕ → ℕ × ℕ} (hrec : ValidRecipe rec) (Y : R) :
    ∀ n i, i ≤ max n 1 → (powTable rec Y n).1 i = Y ^ i := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero =>
      intro i hi
      have : i = 0 ∨ i = 1 := by
        have : i ≤ 1 := by simpa using hi
        omega
      rcases this with rfl | rfl <;> simp [powTable]
  | one =>
      intro i hi
      have : i = 0 ∨ i = 1 := by
        have : i ≤ 1 := by simpa using hi
        omega
      rcases this with rfl | rfl <;> simp [powTable]
  | more n _ ih =>
      intro i hi
      have hi' : i ≤ n + 2 := by
        have := hi
        rw [max_eq_left (by omega)] at this
        exact this
      obtain ⟨h1, h2, h3⟩ := hrec (n + 2) (by omega)
      simp only [powTable]
      by_cases hin : i = n + 2
      · subst hin
        rw [Function.update_self, ih _ (le_max_of_le_left (by omega)),
          ih _ (le_max_of_le_left (by omega)), ← pow_add, h3]
      · rw [Function.update_of_ne hin]
        exact ih i (le_max_of_le_left (by omega))

theorem powTable_cnt (rec : ℕ → ℕ × ℕ) (Y : R) (n : ℕ) :
    (powTable rec Y n).2 = (n - 1, 0) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n _ ih =>
      simp only [powTable, ih]
      simp only [Prod.mk.injEq, and_true]
      omega

/-- Phase 3: `Z^{2^i}` by repeated squaring. -/
def giantPow (Z : R) : ℕ → R
  | 0 => Z
  | i + 1 => giantPow Z i * giantPow Z i

theorem giantPow_val (Z : R) (i : ℕ) : giantPow Z i = Z ^ 2 ^ i := by
  induction i with
  | zero => simp [giantPow]
  | succ i ih => rw [giantPow, ih, ← pow_add, ← two_mul, ← pow_succ']

/-- Phase 4, step 7: the block `C^{(j)} = Σ_{i<k} C_{jk+i}·T i` (products by constants). -/
def block (T : ℕ → R) (k : ℕ) (coeff : ℕ → R) (j : ℕ) : R :=
  ∑ i ∈ Finset.range k, coeff (j * k + i) * T i

/-- Phase 4, step 8: the Paterson–Stockmeyer recursion on `n` consecutive blocks starting at
    `off`: `PS(n, off) = PS(h, off) + Z^h·PS(n − h, off + h)`, `h = 2^{⌈log₂ n⌉ − 1}`, with
    `Zp i = Z^{2^i}`; returns the value and the number of products. -/
def psRec (Zp : ℕ → R) (blk : ℕ → R) (n off : ℕ) : R × Cnt :=
  if h : n ≤ 1 then (blk off, (0, 0)) else
    have hn : 1 < n := by omega
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hn
      simpa [Nat.pred_eq_sub_one] using this
    have hpos : 0 < 2 ^ (Nat.clog 2 n - 1) := by positivity
    let L := psRec Zp blk (2 ^ (Nat.clog 2 n - 1)) off
    let Rt := psRec Zp blk (n - 2 ^ (Nat.clog 2 n - 1)) (off + 2 ^ (Nat.clog 2 n - 1))
    (L.1 + Zp (Nat.clog 2 n - 1) * Rt.1, (L.2.1 + Rt.2.1 + 1, 0))
termination_by n
decreasing_by
  · exact hlt
  · omega

theorem sum_range_split (f : ℕ → R) {h n : ℕ} (hle : h ≤ n) :
    ∑ t ∈ Finset.range n, f t
      = ∑ t ∈ Finset.range h, f t + ∑ t ∈ Finset.range (n - h), f (h + t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left, Finset.sum_range_add]

theorem psRec_val (Zp : ℕ → R) (blk : ℕ → R) (Z : R) (hZ : ∀ i, Zp i = Z ^ 2 ^ i) :
    ∀ n off, 1 ≤ n → (psRec Zp blk n off).1 = ∑ t ∈ Finset.range n, blk (off + t) * Z ^ t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro off hn
      rcases Nat.lt_or_ge 1 n with h | h
      · rw [psRec, dif_neg (by omega)]
        have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
          have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
          simpa [Nat.pred_eq_sub_one] using this
        have hpos : 0 < 2 ^ (Nat.clog 2 n - 1) := by positivity
        simp only
        rw [ih _ hlt _ hpos, ih _ (by omega) _ (by omega), hZ,
          sum_range_split (fun t => blk (off + t) * Z ^ t) hlt.le, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [pow_add, add_assoc]
        ring
      · have : n = 1 := by omega
        subst this
        rw [psRec, dif_pos le_rfl]
        simp

theorem psRec_cnt (Zp : ℕ → R) (blk : ℕ → R) :
    ∀ n off, 1 ≤ n → (psRec Zp blk n off).2 = (n - 1, 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro off hn
      rcases Nat.lt_or_ge 1 n with h | h
      · rw [psRec, dif_neg (by omega)]
        have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
          have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
          simpa [Nat.pred_eq_sub_one] using this
        have hpos : 0 < 2 ^ (Nat.clog 2 n - 1) := by positivity
        simp only
        rw [ih _ hlt _ hpos, ih _ (by omega) _ (by omega)]
        simp only [Prod.mk.injEq, and_true]
        omega
      · have : n = 1 := by omega
        subst this
        rw [psRec, dif_pos le_rfl]

/-- Regrouping a polynomial sum into `g` blocks of `k` terms. -/
theorem sum_blocks (a : ℕ → R) (Y : R) (k g : ℕ) :
    ∑ t ∈ Finset.range g, (∑ i ∈ Finset.range k, a (t * k + i) * Y ^ i) * (Y ^ k) ^ t
      = ∑ n ∈ Finset.range (g * k), a n * Y ^ n := by
  induction g with
  | zero => simp
  | succ g ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add, ← pow_mul, mul_comm k g]
      ring

/-- Phases 2–4 compute `C(Y)`: for a valid recipe, `k, g ≥ 1` and `deg C < g·k`. -/
theorem psPhase_val {rec : ℕ → ℕ × ℕ} (hrec : ValidRecipe rec) (Y : R) {k g : ℕ}
    (hk : 1 ≤ k) (hg : 1 ≤ g) (Cp : R[X]) (hdeg : Cp.natDegree < g * k) :
    (psRec (giantPow ((powTable rec Y (k - 1)).1 (k - 1) * (powTable rec Y (k - 1)).1 1))
      (block (powTable rec Y (k - 1)).1 k Cp.coeff) g 0).1 = Cp.eval Y := by
  have hT := powTable_val hrec Y (k - 1)
  have hZ : (powTable rec Y (k - 1)).1 (k - 1) * (powTable rec Y (k - 1)).1 1 = Y ^ k := by
    rw [hT _ (le_max_left _ _), hT 1 (le_max_right _ _), ← pow_add]
    congr 1
    omega
  have hblk : ∀ j, block (powTable rec Y (k - 1)).1 k Cp.coeff j
      = ∑ i ∈ Finset.range k, Cp.coeff (j * k + i) * Y ^ i := by
    intro j
    unfold block
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [hT i (le_max_of_le_left (by omega))]
  rw [psRec_val _ _ (Y ^ k) (fun i => by rw [hZ, giantPow_val]) g 0 hg,
    eval_eq_sum_range' hdeg, ← sum_blocks]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [zero_add, hblk]

/-- **Algorithm 2 (ComposedEval) on ring elements.**  Inputs: the Frobenius `φ`, the recipe
    of the baby steps, `r`, `k`, `g`, `d`, the coefficients of `C`, the constants `c`, `c₁`
    and the input value `x`.  Output: `(value, (products, applications of φ))`. -/
def composedEval (φ : R →+* R) (rec : ℕ → ℕ × ℕ) (r k g d : ℕ) (coeff : ℕ → R)
    (c c1 x : R) : R × Cnt :=
  -- Phase 1: power chain
  let ch := powerChain r x
  let Y := ch.1
  let u := ch.2.1
  -- Phase 2: baby steps `Y^1, …, Y^{k−1}`
  let T := powTable rec Y (k - 1)
  -- Phase 3: `Z = Y^{k−1}·Y` and the squarings `Z^{2^i}`, `i < ⌈log₂ g⌉`
  let Z := T.1 (k - 1) * T.1 1
  let m := Nat.clog 2 g
  let Zp := giantPow Z
  -- Phase 4: block sums and the PS recursion on `g` blocks
  let blk := block T.1 k coeff
  let ps := psRec Zp blk g 0
  -- Phase 5: the Frobenius orbit product by the binary schedule
  let orb := Galois.orbSchedule φ ps.1 d
  -- Phase 6: assembly `c · (o · u) + c₁ · x`
  let out := c * (orb.1 * u) + c1 * x
  (out, ch.2.2 + T.2 + (1 + (m - 1), 0) + ps.2 + (orb.2.1, orb.2.2) + (1, 0))

/-- **The value computed by Phases 1–6.**  For `r ∈ {4, 6}`, a valid recipe, `k, g ≥ 1` and
    `deg C < g·k`:  `composedEval = c₁·x + x^{r−1}·(c·∏_{i<d} φⁱ(C(x^r)))`, for every slot
    degree `d` and every `x`. -/
theorem composedEval_value (φ : R →+* R) {rec : ℕ → ℕ × ℕ} (hrec : ValidRecipe rec)
    {r : ℕ} (hr : r = 4 ∨ r = 6) {k g : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g) (d : ℕ) (Cp : R[X])
    (hdeg : Cp.natDegree < g * k) (c c1 x : R) :
    (composedEval φ rec r k g d Cp.coeff c c1 x).1
      = c1 * x + x ^ (r - 1) * (c * Galois.orbProd φ d (Cp.eval (x ^ r))) := by
  simp only [composedEval]
  rw [powerChain_Y hr, powerChain_u hr, psPhase_val hrec (x ^ r) hk hg Cp hdeg,
    Galois.orbSchedule_fst]
  ring

/-- **The operation count of Phases 1–6**, on the same program:
    `δ + (k − 2) + (1 + (⌈log₂ g⌉ − 1)) + (g − 1) + ℓ_d + 1` products and `ℓ_d` applications
    of `φ`, with `δ = chainMuls r` and `ℓ_d = Galois.orbSteps d`. -/
theorem composedEval_count (φ : R →+* R) (rec : ℕ → ℕ × ℕ) (r k g d : ℕ) (coeff : ℕ → R)
    (c c1 x : R) (hg : 1 ≤ g) :
    (composedEval φ rec r k g d coeff c c1 x).2
      = (chainMuls r + (k - 2) + (1 + (Nat.clog 2 g - 1)) + (g - 1) + Galois.orbSteps d + 1,
          Galois.orbSteps d) := by
  simp only [composedEval, powerChain_cnt, powTable_cnt, psRec_cnt _ _ g 0 hg,
    Galois.orbSchedule_products, Galois.orbSchedule_automorphisms, Prod.mk_add_mk,
    Prod.mk.injEq]
  omega

/-- For `d = 2^ℓ` the binary schedule is the doubling loop of Algorithm 2: `ℓ = ⌈log₂ d⌉`
    products and applications of `φ`. -/
theorem orbSteps_two_pow (ℓ : ℕ) : Galois.orbSteps (2 ^ ℓ) = ℓ := by
  induction ℓ with
  | zero => simp [Galois.orbSteps]
  | succ ℓ ih =>
      have h2 : 2 ≤ 2 ^ (ℓ + 1) := by
        have : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
        rw [pow_succ]
        omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h2
      have he' : 2 ^ (ℓ + 1) = e + 2 := by omega
      have hpar : (e + 2) % 2 = 0 := by
        rw [← he', pow_succ]
        omega
      have hhalf : (e + 2) / 2 = 2 ^ ℓ := by
        rw [← he', pow_succ]
        omega
      rw [he', Galois.orbSteps, if_pos hpar, hhalf, ih]

/-- **Lemma "Correctness" (of Algorithm 2), plaintext level.**  If
    `P_A = c₁X + X^{r−1}Q(X^r)` and `c·Orb_d(C) ≡ Q (mod Γ)`, then for every `x` with
    `x^r` Frobenius-fixed and `Γ(x^r) = 0` the program returns `P_A(x)`.  No encryption
    layer: the statement is about the ring elements the ciphertexts would carry. -/
theorem composedEval_eq_PA (φ : R →+* R) {rec : ℕ → ℕ × ℕ} (hrec : ValidRecipe rec)
    {r : ℕ} (hr : r = 4 ∨ r = 6) {k g : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g) {d : ℕ}
    {c₁ c : R} {P Q Γ H Cp : R[X]} (hdeg : Cp.natDegree < g * k)
    (hP : P = C c₁ * X + X ^ (r - 1) * expand R r Q)
    (h : C c * Galois.orbProd (mapRingHom φ) d Cp = Q + Γ * H) {x : R}
    (hx : φ (x ^ r) = x ^ r) (hΓ : Γ.eval (x ^ r) = 0) :
    (composedEval φ rec r k g d Cp.coeff c c₁ x).1 = P.eval x := by
  rw [composedEval_value φ hrec hr hk hg d Cp hdeg, Galois.composed_correct φ hP h hx hΓ]

/-- **Algorithm 6 followed by Algorithm 2.**  Let `(c, C)` be returned by the construction
    for the padded vanishing polynomial of the folded support of `S`, and let
    `P_A = c₁X + X^{r−1}Q(X^r)`.  Then for EVERY Frobenius-fixed `x ∈ S`, the point `x = 0`
    included, ComposedEval returns `P_A(x)`. -/
theorem pipeline_correct [DecidableEq R] (φ : R →+* R) {rec : ℕ → ℕ × ℕ}
    (hrec : ValidRecipe rec) {r : ℕ} (hr : r = 4 ∨ r = 6) {k g : ℕ} (hk : 1 ≤ k)
    (hg : 1 ≤ g) {d : ℕ} {accept : R[X] → Bool} {factor : R[X] → R[X]}
    (hfactor : ∀ F, accept F = true → Galois.orbProd (mapRingHom φ) d (factor F) = F)
    {S Z : Finset R} {c₁ : R} {P Q : R[X]} {cands : List Rˣ} {c : Rˣ} {Cp : R[X]}
    (hP : P = C c₁ * X + X ^ (r - 1) * expand R r Q)
    (hcons : construct accept factor (Gamma (folded S r) Z) Q cands = some (c, Cp))
    (hdeg : Cp.natDegree < g * k) {x : R} (hx : x ∈ S) (hφx : φ x = x) :
    (composedEval φ rec r k g d Cp.coeff (c : R) c₁ x).1 = P.eval x := by
  by_cases hx0 : x = 0
  · have hr1 : r - 1 ≠ 0 := by
      rcases hr with rfl | rfl <;> decide
    rw [composedEval_value φ hrec hr hk hg d Cp hdeg, hP, hx0]
    simp [zero_pow hr1]
  · exact composedEval_eq_PA φ hrec hr hk hg hdeg hP (construct_congruence φ d hfactor hcons)
      (by rw [map_pow, hφx])
      (Gamma_eval_eq_zero (Finset.mem_union_left _ (pow_mem_folded hx hx0 r)))

end Program

end AlgConstruction
