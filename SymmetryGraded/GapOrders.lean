/-
  GapOrders.lean

  Formal verification (Lean 4 + Mathlib) of the steps of

    Corollary "Admissible radix orders"
    Theorem   "Classification of admissible orders by stable region"  (the clause
              "no order r = 5 or r ≥ 7 stabilises any finite region spanning ℤ²")

  of "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping" that
  `RadixCeiling.lean` and `Conjugacy.lean` take as hypotheses.  With no unproved
  placeholders:

  (a) Corollary "Admissible radix orders", uniqueness.

  * `intertwine_of_span`
        an intertwining relation `φ_A(M v) = A·φ_A(v)` that holds on a region spanning
        `ℤ²` holds on all of `ℤ²`.
  * `sq_eq_trace_det`, `charpoly_eval_eq_zero`
        (Cayley–Hamilton step)  the intertwining makes `A` a root of the characteristic
        polynomial of `M` read in the field: `A² = tr(M)·A − det(M)`.
  * `intertwiner_classification`
        if moreover `M` has finite order and `ord A ≥ 3`, then `det M = 1`, `M ≠ ±I`,
        `tr M ∈ {−1, 0, 1}` and `A² = tr(M)·A − 1`: derived, not assumed.
  * `trace_of_order`, `trace_eq_tau`
        the trace is determined by the radix: `ord A = 3, 4, 6` gives `tr M = −1, 0, 1`,
        and `tr M = τ` for the `τ ∈ {−1, 0, 1}` with `A² = τA − 1`.
  * `conj_MA_of_intertwine`, `conj_of_intertwine`
        every finite-order intertwiner of `A` is `GL₂(ℤ)`-conjugate to the companion matrix
        `M_A = MA τ` of this `A`, and any two of them are conjugate.
  * `corollary1`
        the corollary over `ZMod p`, in one piece.

  (b) Theorem "Classification by stable region", the clause on orders `5` and `≥ 7`.

  * `eq_one_of_fix`
        an integer matrix fixing two linearly independent vectors is the identity.
  * `exists_pow_eq_one_of_stable`
        an integer matrix mapping a finite set that contains two linearly independent
        vectors onto itself has finite order (it permutes the set, and is determined by
        its action on it).
  * `exists_indep_of_span`
        a finite set spanning `ℤ²` contains two linearly independent vectors.
  * `orderOf_mem_of_stable`, `no_order_five_or_ge_seven_of_stable`,
    `orderOf_mem_of_rot_stable`, `no_order_five_or_ge_seven_of_rot_stable`
        a radix whose intertwining matrix (in particular its companion matrix `M_A`)
        stabilises a finite spanning region has order in `{1, 2, 3, 4, 6}`; no finite-order
        hypothesis on the matrix is taken.
-/
import Mathlib
import SymmetryGraded.Lattice
import SymmetryGraded.Crystallographic
import SymmetryGraded.Conjugacy
import SymmetryGraded.RadixCeiling

namespace GapOrders

open DigitLattice Crystallographic RadixCeiling

/-! ## 0. The action in coordinates -/

theorem act_apply (M : M2) (v : ℤ × ℤ) :
    act M v = (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) := by
  simp [act, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ## 1. Intertwining on a spanning region -/
section Span
variable {R : Type*} [CommRing R]

/-- An intertwining relation that holds on a set spanning `ℤ²` holds everywhere: both sides
    are additive in `v`. -/
theorem intertwine_of_span (A : R) (M : M2) (T : Set (ℤ × ℤ))
    (hint : ∀ v ∈ T, phi A (act M v) = A * phi A v)
    (hspan : Submodule.span ℤ T = ⊤) : ∀ v, phi A (act M v) = A * phi A v := by
  intro v
  have hv : v ∈ Submodule.span ℤ T := by rw [hspan]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx => exact hint x hx
  | zero => simp [act_apply, phi]
  | add x y _ _ hx hy =>
      simp only [act_apply, phi, Prod.fst_add, Prod.snd_add] at hx hy ⊢
      push_cast at hx hy ⊢
      linear_combination hx + hy
  | smul c x _ hx =>
      simp only [act_apply, phi, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx ⊢
      push_cast at hx ⊢
      linear_combination (c : R) * hx

/-- (Cayley–Hamilton step.)  If `φ_A ∘ M = A · φ_A`, then `(A, 1)` is a left eigenvector of
    `M` with eigenvalue `A`, so `A` is a root of the characteristic polynomial of `M`:
    `A² = tr(M)·A − det(M)`. -/
theorem sq_eq_trace_det (A : R) (M : M2)
    (hint : ∀ v, phi A (act M v) = A * phi A v) :
    A ^ 2 = (M.trace : R) * A - (M.det : R) := by
  have h1 := hint (1, 0)
  have h2 := hint (0, 1)
  rw [act_apply] at h1 h2
  simp only [phi] at h1 h2
  push_cast at h1 h2
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  push_cast
  linear_combination (-(M 0 1 : R)) * h1 + ((M 0 0 : R) - A) * h2

/-- The same statement with Mathlib's characteristic polynomial: `χ_M(A) = 0`, where `M` is
    read with entries in `R`. -/
theorem charpoly_eval_eq_zero [Nontrivial R] (A : R) (M : M2)
    (hint : ∀ v, phi A (act M v) = A * phi A v) :
    ((M.map (Int.castRingHom R)).charpoly).eval A = 0 := by
  have h := sq_eq_trace_det A M hint
  rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h
  push_cast at h
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.map_apply, Int.coe_castRingHom, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  linear_combination h

end Span

/-! ## 2. Corollary "Admissible radix orders": the intertwiner is determined -/
section Uniqueness
variable {K : Type*} [Field K]

/-- **`det M = 1`, `M ≠ ±I`, `tr M ∈ {−1, 0, 1}` and `A² = tr(M)·A − 1`, derived.**  Let `A`
    have order `≥ 3` and let `M ∈ M₂(ℤ)` of finite order satisfy `φ_A ∘ M = A · φ_A`. -/
theorem intertwiner_classification (A : K) (M : M2)
    (hint : ∀ v, phi A (act M v) = A * phi A v) {s : ℕ} (hs : 1 ≤ s) (hM : M ^ s = 1)
    (h3 : 3 ≤ orderOf A) :
    M.det = 1 ∧ M ≠ 1 ∧ M ≠ -1 ∧ (M.trace = -1 ∨ M.trace = 0 ∨ M.trace = 1) ∧
      A ^ 2 = (M.trace : K) * A - 1 := by
  have hdvd : ∀ {t : ℕ}, M ^ t = 1 → orderOf A ∣ t :=
    fun h => orderOf_dvd_of_intertwine A M hint h
  have hne1 : M ≠ 1 := by
    intro h
    have h' := Nat.le_of_dvd one_pos (hdvd (t := 1) (by rw [h, one_pow]))
    omega
  have hne2 : M ≠ -1 := by
    intro h
    have h' := Nat.le_of_dvd two_pos (hdvd (t := 2) (by rw [h]; simp))
    omega
  have hdet : M.det = 1 := by
    rcases det_eq_one_or_neg_one M hs hM with h | h
    · exact h
    · exfalso
      have h2 := orderOf_eq_two_of_det_neg_one M hs hM h
      have hp := pow_orderOf_eq_one M
      rw [h2] at hp
      have h' := Nat.le_of_dvd two_pos (hdvd (t := 2) hp)
      omega
  refine ⟨hdet, hne1, hne2, Conjugacy.trace_mem_of_rotation M hs hM hdet hne1 hne2, ?_⟩
  have h := sq_eq_trace_det A M hint
  rw [hdet] at h
  simpa using h

/-- The radix determines `τ`: `A² = τA − 1` with `τ ∈ {−1, 0, 1}` gives `ord A = 3, 4, 6`. -/
theorem orderOf_of_tau {A : K} {τ : ℤ} (hA : A ^ 2 = (τ : K) * A - 1)
    (hτ : τ = -1 ∨ τ = 0 ∨ τ = 1) (k2 : (2 : K) ≠ 0) (k3 : (3 : K) ≠ 0) :
    (τ = -1 ∧ orderOf A = 3) ∨ (τ = 0 ∧ orderOf A = 4) ∨ (τ = 1 ∧ orderOf A = 6) := by
  rcases hτ with h | h | h
  · left
    refine ⟨h, (orderOf_eq_three (A := A) ?_ k3).1⟩
    rw [h] at hA; push_cast at hA; linear_combination hA
  · right; left
    refine ⟨h, (orderOf_eq_four (A := A) ?_ k2).1⟩
    rw [h] at hA; push_cast at hA; linear_combination hA
  · right; right
    refine ⟨h, (orderOf_eq_six (A := A) ?_ k2 k3).1⟩
    rw [h] at hA; push_cast at hA; linear_combination hA

/-- **The trace of an intertwiner is determined by the order of the radix.** -/
theorem trace_of_order (A : K) (M : M2)
    (hint : ∀ v, phi A (act M v) = A * phi A v) {s : ℕ} (hs : 1 ≤ s) (hM : M ^ s = 1)
    (h3 : 3 ≤ orderOf A) (k2 : (2 : K) ≠ 0) (k3 : (3 : K) ≠ 0) :
    (M.trace = -1 ∧ orderOf A = 3) ∨ (M.trace = 0 ∧ orderOf A = 4) ∨
      (M.trace = 1 ∧ orderOf A = 6) := by
  obtain ⟨-, -, -, htr, hsq⟩ := intertwiner_classification A M hint hs hM h3
  exact orderOf_of_tau hsq htr k2 k3

/-- **`tr M = τ_A`.**  For the `τ ∈ {−1, 0, 1}` with `A² = τA − 1`, every finite-order
    intertwiner `M` of `A` has trace `τ`. -/
theorem trace_eq_tau (A : K) (M : M2)
    (hint : ∀ v, phi A (act M v) = A * phi A v) {s : ℕ} (hs : 1 ≤ s) (hM : M ^ s = 1)
    (h3 : 3 ≤ orderOf A) (k2 : (2 : K) ≠ 0) (k3 : (3 : K) ≠ 0)
    {τ : ℤ} (hA : A ^ 2 = (τ : K) * A - 1) (hτ : τ = -1 ∨ τ = 0 ∨ τ = 1) :
    M.trace = τ := by
  have h1 := trace_of_order A M hint hs hM h3 k2 k3
  have h2 := orderOf_of_tau hA hτ k2 k3
  omega

/-- **Conjugacy to the companion matrix of this `A`.**  Every finite-order intertwiner `M`
    of a radix `A` of order `≥ 3` with `A² = τA − 1`, `τ ∈ {−1, 0, 1}`, is
    `GL₂(ℤ)`-conjugate to `M_A = [[τ, 1], [−1, 0]]`. -/
theorem conj_MA_of_intertwine (A : K) (M : M2)
    (hint : ∀ v, phi A (act M v) = A * phi A v) {s : ℕ} (hs : 1 ≤ s) (hM : M ^ s = 1)
    (h3 : 3 ≤ orderOf A) (k2 : (2 : K) ≠ 0) (k3 : (3 : K) ≠ 0)
    {τ : ℤ} (hA : A ^ 2 = (τ : K) * A - 1) (hτ : τ = -1 ∨ τ = 0 ∨ τ = 1) :
    ∃ U : M2, IsUnit U.det ∧ M * U = U * MA τ := by
  obtain ⟨hdet, hne1, hne2, -, -⟩ := intertwiner_classification A M hint hs hM h3
  have ht := trace_eq_tau A M hint hs hM h3 k2 k3 hA hτ
  have h := Conjugacy.conj_MA_of_pow_eq_one M hs hM hdet hne1 hne2
  rwa [ht] at h

/-- **Uniqueness up to `GL₂(ℤ)`-conjugacy.**  Any two finite-order intertwiners of the same
    radix of order `≥ 3` are conjugate. -/
theorem conj_of_intertwine (A : K) (M M' : M2)
    (hint : ∀ v, phi A (act M v) = A * phi A v)
    (hint' : ∀ v, phi A (act M' v) = A * phi A v)
    {s s' : ℕ} (hs : 1 ≤ s) (hM : M ^ s = 1) (hs' : 1 ≤ s') (hM' : M' ^ s' = 1)
    (h3 : 3 ≤ orderOf A) (k2 : (2 : K) ≠ 0) (k3 : (3 : K) ≠ 0) :
    ∃ U : M2, IsUnit U.det ∧ M * U = U * M' := by
  obtain ⟨hdet, -, -, htr, -⟩ := intertwiner_classification A M hint hs hM h3
  obtain ⟨hdet', -, -, -, -⟩ := intertwiner_classification A M' hint' hs' hM' h3
  have h1 := trace_of_order A M hint hs hM h3 k2 k3
  have h2 := trace_of_order A M' hint' hs' hM' h3 k2 k3
  have htt : M'.trace = M.trace := by omega
  have hsq : M.trace ^ 2 < 4 := by rcases htr with h | h | h <;> rw [h] <;> norm_num
  have e := cayley_hamilton M
  have e' := cayley_hamilton M'
  rw [hdet, one_smul] at e
  rw [hdet', one_smul, htt] at e'
  exact Conjugacy.conj_of_sq_eq hsq e e'

end Uniqueness

/-! ## 3. The corollary over `F_p` -/
section ZModP
variable {p : ℕ} [Fact p.Prime]

/-- In `F_p`, an element of order `≥ 3` forces `p ≥ 5`. -/
theorem five_le_of_orderOf {A : ZMod p} (h3 : 3 ≤ orderOf A) : 5 ≤ p := by
  have hp := (Fact.out : p.Prime)
  have hA : A ≠ 0 := by
    rintro rfl
    have h := pow_orderOf_eq_one (0 : ZMod p)
    rw [zero_pow (by omega)] at h
    exact zero_ne_one h
  have hdvd : orderOf A ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hA)
  have hle := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
  have h4 : p ≠ 4 := by
    rintro rfl
    exact absurd hp (by decide)
  omega

theorem natCast_ne_zero_of_lt {n : ℕ} (h0 : 0 < n) (hn : n < p) : ((n : ℕ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd h0 h
  omega

/-- **Corollary "Admissible radix orders".**  Let `A ∈ F_p` and let `M ∈ M₂(ℤ)` of finite
    order satisfy `φ_A ∘ M = A · φ_A`.  Then `ord A ∈ {1, 2, 3, 4, 6}`; and if
    `ord A ∈ {3, 4, 6}` (equivalently `ord A ≥ 3`), then `det M = 1`, the trace of `M` is the
    `τ ∈ {−1, 0, 1}` attached to the order, `A² = τA − 1`, and `M` is `GL₂(ℤ)`-conjugate to
    the companion matrix `M_A = MA τ`. -/
theorem corollary1 (A : ZMod p) (M : M2)
    (hint : ∀ v, phi A (act M v) = A * phi A v) {s : ℕ} (hs : 1 ≤ s) (hM : M ^ s = 1) :
    orderOf A ∈ ({1, 2, 3, 4, 6} : Finset ℕ) ∧
      (3 ≤ orderOf A →
        M.det = 1 ∧
        ((orderOf A = 3 ∧ M.trace = -1) ∨ (orderOf A = 4 ∧ M.trace = 0) ∨
          (orderOf A = 6 ∧ M.trace = 1)) ∧
        A ^ 2 = (M.trace : ZMod p) * A - 1 ∧
        ∃ U : M2, IsUnit U.det ∧ M * U = U * MA M.trace) := by
  refine ⟨RadixCeiling.orderOf_mem A M hint hs hM, fun h3 => ?_⟩
  have hp5 := five_le_of_orderOf h3
  have k2 : (2 : ZMod p) ≠ 0 := by
    have := natCast_ne_zero_of_lt (p := p) (n := 2) (by norm_num) (by omega)
    exact_mod_cast this
  have k3 : (3 : ZMod p) ≠ 0 := by
    have := natCast_ne_zero_of_lt (p := p) (n := 3) (by norm_num) (by omega)
    exact_mod_cast this
  obtain ⟨hdet, hne1, hne2, htr, hsq⟩ := intertwiner_classification A M hint hs hM h3
  have ht := trace_of_order A M hint hs hM h3 k2 k3
  refine ⟨hdet, by omega, hsq, Conjugacy.conj_MA_of_pow_eq_one M hs hM hdet hne1 hne2⟩

/-- Corollary "Admissible radix orders", uniqueness over `F_p`: two finite-order intertwiners
    of a radix of order `≥ 3` are `GL₂(ℤ)`-conjugate. -/
theorem corollary1_unique (A : ZMod p) (M M' : M2)
    (hint : ∀ v, phi A (act M v) = A * phi A v)
    (hint' : ∀ v, phi A (act M' v) = A * phi A v)
    {s s' : ℕ} (hs : 1 ≤ s) (hM : M ^ s = 1) (hs' : 1 ≤ s') (hM' : M' ^ s' = 1)
    (h3 : 3 ≤ orderOf A) :
    ∃ U : M2, IsUnit U.det ∧ M * U = U * M' := by
  have hp5 := five_le_of_orderOf h3
  have k2 : (2 : ZMod p) ≠ 0 := by
    have := natCast_ne_zero_of_lt (p := p) (n := 2) (by norm_num) (by omega)
    exact_mod_cast this
  have k3 : (3 : ZMod p) ≠ 0 := by
    have := natCast_ne_zero_of_lt (p := p) (n := 3) (by norm_num) (by omega)
    exact_mod_cast this
  exact conj_of_intertwine A M M' hint hint' hs hM hs' hM' h3 k2 k3

end ZModP

/-! ## 4. A matrix stabilising a finite spanning region has finite order -/
section FiniteOrder

/-- An integer matrix fixing two linearly independent vectors is the identity. -/
theorem eq_one_of_fix (N : M2) {u w : ℤ × ℤ} (hu : act N u = u) (hw : act N w = w)
    (hdet : u.1 * w.2 - u.2 * w.1 ≠ 0) : N = 1 := by
  rw [act_apply] at hu hw
  have hu1 : N 0 0 * u.1 + N 0 1 * u.2 = u.1 := congrArg Prod.fst hu
  have hu2 : N 1 0 * u.1 + N 1 1 * u.2 = u.2 := congrArg Prod.snd hu
  have hw1 : N 0 0 * w.1 + N 0 1 * w.2 = w.1 := congrArg Prod.fst hw
  have hw2 : N 1 0 * w.1 + N 1 1 * w.2 = w.2 := congrArg Prod.snd hw
  have a00 : (N 0 0 - 1) * (u.1 * w.2 - u.2 * w.1) = 0 := by
    linear_combination w.2 * hu1 - u.2 * hw1
  have a01 : N 0 1 * (u.1 * w.2 - u.2 * w.1) = 0 := by
    linear_combination u.1 * hw1 - w.1 * hu1
  have a10 : N 1 0 * (u.1 * w.2 - u.2 * w.1) = 0 := by
    linear_combination w.2 * hu2 - u.2 * hw2
  have a11 : (N 1 1 - 1) * (u.1 * w.2 - u.2 * w.1) = 0 := by
    linear_combination u.1 * hw2 - w.1 * hu2
  have e00 : N 0 0 = 1 := by
    have := (mul_eq_zero.mp a00).resolve_right hdet; linarith
  have e01 : N 0 1 = 0 := (mul_eq_zero.mp a01).resolve_right hdet
  have e10 : N 1 0 = 0 := (mul_eq_zero.mp a10).resolve_right hdet
  have e11 : N 1 1 = 1 := by
    have := (mul_eq_zero.mp a11).resolve_right hdet; linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, e01, e10, e11]

/-- **A matrix that maps a finite spanning set onto itself has finite order.**  Let
    `M ∈ M₂(ℤ)` map a finite set `T` onto itself, and let `T` contain two linearly
    independent vectors.  Then `M` permutes `T`, a power `M^s`, `s ≥ 1`, fixes `T`
    pointwise, and `M^s = I`. -/
theorem exists_pow_eq_one_of_stable (M : M2) (T : Finset (ℤ × ℤ))
    (hT : T.image (act M) = T)
    (hind : ∃ u ∈ T, ∃ w ∈ T, u.1 * w.2 - u.2 * w.1 ≠ 0) :
    ∃ s : ℕ, 1 ≤ s ∧ M ^ s = 1 := by
  classical
  have hmaps : ∀ v ∈ T, act M v ∈ T := by
    intro v hv
    have h := Finset.mem_image_of_mem (act M) hv
    rwa [hT] at h
  have hinjOn : Set.InjOn (act M) T := Finset.card_image_iff.mp (by rw [hT])
  let g : T → T := fun x => ⟨act M x.1, hmaps x.1 x.2⟩
  have hg : Function.Injective g :=
    fun x y h => Subtype.ext (hinjOn x.2 y.2 (congrArg Subtype.val h))
  let σ : Equiv.Perm T := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
  have hσ : ∀ (n : ℕ) (x : T), ((σ ^ n) x : ℤ × ℤ) = (act M)^[n] x.1 := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
        intro x
        rw [pow_succ, Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply]
        rfl
  have hfix : ∀ v ∈ T, act (M ^ orderOf σ) v = v := by
    intro v hv
    rw [act_pow]
    have h := hσ (orderOf σ) ⟨v, hv⟩
    rw [pow_orderOf_eq_one] at h
    simpa using h.symm
  obtain ⟨u, hu, w, hw, hdet⟩ := hind
  exact ⟨orderOf σ, orderOf_pos σ, eq_one_of_fix _ (hfix u hu) (hfix w hw) hdet⟩

/-- A finite set that spans `ℤ²` contains two linearly independent vectors. -/
theorem exists_indep_of_span (T : Finset (ℤ × ℤ))
    (hspan : Submodule.span ℤ (T : Set (ℤ × ℤ)) = ⊤) :
    ∃ u ∈ T, ∃ w ∈ T, u.1 * w.2 - u.2 * w.1 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ u ∈ T, u = 0 := by
    intro u hu
    let f : ℤ × ℤ →ₗ[ℤ] ℤ := u.1 • LinearMap.snd ℤ ℤ ℤ - u.2 • LinearMap.fst ℤ ℤ ℤ
    have hle : Submodule.span ℤ (T : Set (ℤ × ℤ)) ≤ LinearMap.ker f := by
      refine Submodule.span_le.mpr fun w hw => ?_
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simpa [f] using hcon u hu w hw
    rw [hspan] at hle
    have h1 : f (0, 1) = 0 := LinearMap.mem_ker.mp (hle Submodule.mem_top)
    have h2 : f (1, 0) = 0 := LinearMap.mem_ker.mp (hle Submodule.mem_top)
    simp [f] at h1 h2
    exact Prod.ext h1 h2
  have hle : Submodule.span ℤ (T : Set (ℤ × ℤ)) ≤ ⊥ := by
    refine Submodule.span_le.mpr fun w hw => ?_
    rw [SetLike.mem_coe, Submodule.mem_bot]
    exact key w hw
  rw [hspan] at hle
  have h : ((1 : ℤ), (0 : ℤ)) ∈ (⊥ : Submodule ℤ (ℤ × ℤ)) := hle Submodule.mem_top
  rw [Submodule.mem_bot] at h
  have h' : (1 : ℤ) = 0 := congrArg Prod.fst h
  omega

end FiniteOrder

/-! ## 5. Theorem "Classification by stable region": no order `5` or `≥ 7` -/
section NoOtherOrder
variable {K : Type*} [Field K]

/-- A radix intertwined with an integer matrix that maps a finite region containing two
    linearly independent vectors onto itself has order in `{1, 2, 3, 4, 6}`.  The finite
    order of the matrix is derived, not assumed. -/
theorem orderOf_mem_of_stable (A : K) (M : M2)
    (hint : ∀ v, phi A (act M v) = A * phi A v) (T : Finset (ℤ × ℤ))
    (hT : T.image (act M) = T)
    (hind : ∃ u ∈ T, ∃ w ∈ T, u.1 * w.2 - u.2 * w.1 ≠ 0) :
    orderOf A ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  obtain ⟨s, hs, hM⟩ := exists_pow_eq_one_of_stable M T hT hind
  exact RadixCeiling.orderOf_mem A M hint hs hM

/-- (Theorem "Classification by stable region", last clause.)  No radix of order `5` or
    `≥ 7` is intertwined with an integer matrix stabilising a finite region that spans
    `ℤ²`. -/
theorem no_order_five_or_ge_seven_of_stable (A : K) (M : M2)
    (hint : ∀ v, phi A (act M v) = A * phi A v) (T : Finset (ℤ × ℤ))
    (hT : T.image (act M) = T)
    (hspan : Submodule.span ℤ (T : Set (ℤ × ℤ)) = ⊤)
    (h : orderOf A = 5 ∨ 7 ≤ orderOf A) : False := by
  have := orderOf_mem_of_stable A M hint T hT (exists_indep_of_span T hspan)
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  omega

/-- A finite region stable under the companion action `M_A = rot τ` is mapped onto itself. -/
theorem image_rot_eq_of_stable {τ : ℤ} {T : Finset (ℤ × ℤ)} (hT : ∀ v ∈ T, rot τ v ∈ T) :
    T.image (rot τ) = T := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hT v hv
  · rw [Finset.card_image_of_injective _ (rot_bijective τ).1]

/-- The companion-matrix form: if `A² = τA − 1` for an integer `τ` and a finite region
    containing two linearly independent vectors is stable under `M_A`, then
    `ord A ∈ {1, 2, 3, 4, 6}`. -/
theorem orderOf_mem_of_rot_stable {A : K} {τ : ℤ} (hA : A ^ 2 = τ * A - 1)
    (T : Finset (ℤ × ℤ)) (hT : ∀ v ∈ T, rot τ v ∈ T)
    (hind : ∃ u ∈ T, ∃ w ∈ T, u.1 * w.2 - u.2 * w.1 ≠ 0) :
    orderOf A ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by
  refine orderOf_mem_of_stable A (MA τ) (MA_intertwines hA) T ?_ hind
  have h : act (MA τ) = rot τ := funext (act_MA τ)
  rw [h]
  exact image_rot_eq_of_stable hT

/-- (Theorem "Classification by stable region", last clause, for `M_A`.)  No order `5` or
    `≥ 7`: if `A² = τA − 1` and `M_A` stabilises a finite region spanning `ℤ²`, then the
    order of `A` is neither `5` nor `≥ 7`. -/
theorem no_order_five_or_ge_seven_of_rot_stable {A : K} {τ : ℤ} (hA : A ^ 2 = τ * A - 1)
    (T : Finset (ℤ × ℤ)) (hT : ∀ v ∈ T, rot τ v ∈ T)
    (hspan : Submodule.span ℤ (T : Set (ℤ × ℤ)) = ⊤)
    (h : orderOf A = 5 ∨ 7 ≤ orderOf A) : False := by
  have := orderOf_mem_of_rot_stable hA T hT (exists_indep_of_span T hspan)
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  omega

end NoOtherOrder

end GapOrders
