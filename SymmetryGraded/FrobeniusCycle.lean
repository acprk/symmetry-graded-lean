/-
  FrobeniusCycle.lean

  The finite-field fact behind Corollary "Chebotarev density of norm forms"
  (Appendix "Selection of the pencil"): for a squarefree `f` over a finite field `K` with
  `q` elements, the factorisation type of `f` over `K` is the cycle type of the Frobenius
  `x ↦ x^q` acting on the roots of `f`.

  Throughout, `K` is a finite field, `q = |K|`, and `E` is an ARBITRARY field extension of
  `K` (a splitting field, an algebraic closure, ...); no finiteness of `E` is assumed.

  Proved, with no unproved placeholder:

  * `fullCycleType`, `fullCycleType_eq_map_card_fiber`
        the partition of `|α|` given by all cycle lengths of a permutation of a finite type
        `α` (Mathlib's `cycleType` plus one part `1` per fixed point; for `α = Fin n` this is
        `Monodromy.fullCycleType`, see `fullCycleType_fin`), and a purely combinatorial
        lemma: if a map `c : α → ι` onto a finset `s` separates exactly the cycles of `σ`,
        the full cycle type is the multiset of the fibre sizes of `c`.
  * `aeval_pow_card`, `aeval_pow_card_pow`
        `f(x^q) = f(x)^q` for `f ∈ K[X]`: the Frobenius permutes the roots of `f`.
  * `pow_card_pow_natDegree_minpoly`, `minpoly_map_eq_prod`, `roots_minpoly_map`,
    `pow_card_pow_injOn`, `exists_pow_eq_of_aeval_minpoly`
        for `α ∈ E` algebraic over `K` with minimal polynomial of degree `m`:
        `α^{q^m} = α`, `minpoly_K α = ∏_{i<m} (X − α^{q^i})` over `E`, and the `m` conjugates
        `α^{q^i}`, `i < m`, are pairwise distinct.  So the Frobenius orbit of a root `α` of
        an irreducible `h ∈ K[X]` has exactly `deg h` elements and consists of all the roots
        of `h` (`card_rootSet_of_irreducible`, `rootSet_of_irreducible`).
  * `frobPerm`, `frobPerm_pow_coe`, `sameCycle_frobPerm_iff`
        the permutation `x ↦ x^q` of the root set of `f ≠ 0` in `E`; two roots lie in the
        same cycle iff they have the same minimal polynomial over `K`.
  * `fullCycleType_frobPerm`  (**factorisation type = Frobenius cycle type**)
        if `f = ∏_{i∈s} h i` with pairwise distinct monic irreducible `h i`, each having a
        root in `E`, the full cycle type of the Frobenius on the roots of `f` in `E` is the
        multiset of the degrees `deg h i`.
  * `fullCycleType_frobPerm_of_isAlgClosed`
        the same over an algebraically closed `E`, with no hypothesis on roots.
  * `factorization_of_squarefree`, `fullCycleType_frobPerm_normalizedFactors`
        the same for a squarefree monic `f`, the factorisation being Mathlib's
        `normalizedFactors f` (no factorisation supplied as data); the hypothesis is that
        every irreducible factor of `f` has a root in `E`.
  * `isNormForm_iff_cycleType`, `isNormForm_iff_cycleType_of_squarefree`,
    `isNormForm_iff_cycleType_of_isAlgClosed`
        bridge to the norm criterion (`NormCriterion.normForm_iff_galoisField`): a squarefree
        monic `G ∈ F_p[Y]` is a norm form over `F_{p^d}` (`Monodromy.IsNormForm`) iff `d`
        divides every cycle length of the Frobenius on its roots.

  The permutation acts on the root set `f.rootSet E`; it is not transported to `Fin n`.

  Not formalized here: that the Frobenius cycle type is equidistributed among the cycle
  types of `S_{n'}` as the parameter of the pencil varies (Chebotarev density); see
  `Monodromy.lean`.
-/
import Mathlib
import SymmetryGraded.NormCriterion
import SymmetryGraded.Monodromy

namespace FrobeniusCycle

open Polynomial

/-! ## 1. The full cycle type of a permutation, as fibre sizes -/
section Perm

/-- The full cycle type of a permutation of a finite type: the partition of `|α|` given by
    the lengths of all its cycles.  Mathlib's `Equiv.Perm.cycleType` records only the cycles
    of length at least two, so the fixed points are added back as parts equal to `1`. -/
def fullCycleType {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1

/-- For `α = Fin n` this is the full cycle type of `Monodromy.lean`. -/
theorem fullCycleType_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    fullCycleType σ = Monodromy.fullCycleType σ := by
  rw [fullCycleType, Monodromy.fullCycleType, Fintype.card_fin]

/-- If `c : α → ι` maps onto the finset `s` and two points lie in the same cycle of `σ`
    exactly when `c` takes the same value on them, then the full cycle type of `σ` is the
    multiset of the sizes of the fibres of `c`. -/
theorem fullCycleType_eq_map_card_fiber {α ι : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] (σ : Equiv.Perm α) (s : Finset ι) (c : α → ι) (hc : ∀ x, c x ∈ s)
    (hsurj : ∀ i ∈ s, ∃ x, c x = i) (hsame : ∀ x y, σ.SameCycle x y ↔ c x = c y) :
    fullCycleType σ = s.val.map (fun i => (Finset.univ.filter (fun x => c x = i)).card) := by
  classical
  set g : ι → ℕ := fun i => (Finset.univ.filter (fun x => c x = i)).card with hg
  have hsupp : ∀ x, x ∈ σ.support ↔ 2 ≤ g (c x) := by
    intro x
    constructor
    · intro hx
      rw [Equiv.Perm.mem_support] at hx
      have h1 : c (σ x) = c x :=
        ((hsame x (σ x)).1
          (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl σ x))).symm
      exact Finset.one_lt_card.2 ⟨σ x, by simp [h1], x, by simp, hx⟩
    · intro h2
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      rw [Equiv.Perm.mem_support]
      intro hfix
      have e1 : x = a := ((hsame x a).2 ha.symm).eq_of_left hfix
      have e2 : x = b := ((hsame x b).2 hb.symm).eq_of_left hfix
      exact hab (e1.symm.trans e2)
  have hcyc : ∀ x ∈ σ.support, (σ.cycleOf x).support.card = g (c x) := by
    intro x hx
    show _ = (Finset.univ.filter (fun y => c y = c x)).card
    congr 1
    ext y
    rw [Equiv.Perm.mem_support_cycleOf_iff, hsame]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, hx⟩⟩
  have key : ∀ τ ∈ σ.cycleFactorsFinset, ∃ x, x ∈ σ.support ∧ σ.cycleOf x = τ := by
    intro τ hτ
    obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.1 hτ).1.nonempty_support
    exact ⟨x, Equiv.Perm.mem_cycleFactorsFinset_support_le hτ hx,
      (Equiv.Perm.cycle_is_cycleOf hx hτ).symm⟩
  choose r hr using key
  have hct : σ.cycleType = (s.filter (fun i => 2 ≤ g i)).val.map g := by
    rw [Equiv.Perm.cycleType_def]
    refine Multiset.map_eq_map_of_bij_of_nodup _ _ σ.cycleFactorsFinset.nodup (Finset.nodup _)
      (fun τ hτ => c (r τ hτ)) ?_ ?_ ?_ ?_
    · intro τ hτ
      exact Finset.mem_val.mpr (Finset.mem_filter.2 ⟨hc _, (hsupp _).1 (hr τ hτ).1⟩)
    · intro τ₁ h₁ τ₂ h₂ h12
      rw [← (hr τ₁ h₁).2, ← (hr τ₂ h₂).2]
      exact ((hsame _ _).2 h12).cycleOf_eq
    · intro i hi
      obtain ⟨his, hi2⟩ := Finset.mem_filter.1 (Finset.mem_val.mp hi)
      obtain ⟨x, rfl⟩ := hsurj i his
      have hx : x ∈ σ.support := (hsupp x).2 hi2
      have hτ : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.2 hx
      refine ⟨σ.cycleOf x, hτ, ?_⟩
      have h1 := hr _ hτ
      have h2 : x ∈ (σ.cycleOf (r (σ.cycleOf x) hτ)).support := by
        rw [h1.2, Equiv.Perm.mem_support_cycleOf_iff]
        exact ⟨Equiv.Perm.SameCycle.refl σ x, hx⟩
      exact (hsame _ _).1 (Equiv.Perm.mem_support_cycleOf_iff.1 h2).1
    · intro τ hτ
      rw [Function.comp_apply]
      conv_lhs => rw [← (hr τ hτ).2]
      exact hcyc _ (hr τ hτ).1
  have hcard : Fintype.card α = ∑ i ∈ s, g i := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun x _ => hc x)
  have hsuppcard : σ.support.card = ∑ i ∈ s.filter (fun i => 2 ≤ g i), g i := by
    rw [← Equiv.Perm.sum_cycleType, hct]
    rfl
  have hones : ∀ i ∈ s.filter (fun i => ¬ 2 ≤ g i), g i = 1 := by
    intro i hi
    obtain ⟨his, hi2⟩ := Finset.mem_filter.1 hi
    obtain ⟨x, hx⟩ := hsurj i his
    have hpos : 0 < g i := Finset.card_pos.2 ⟨x, by simp [hx]⟩
    omega
  have hsplit : ∑ i ∈ s, g i =
      ∑ i ∈ s.filter (fun i => 2 ≤ g i), g i + (s.filter (fun i => ¬ 2 ≤ g i)).card := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 2 ≤ g i) g,
      Finset.sum_congr rfl hones]
    simp
  have hrep : Multiset.replicate (Fintype.card α - σ.support.card) 1 =
      (s.filter (fun i => ¬ 2 ≤ g i)).val.map g := by
    symm
    rw [Multiset.eq_replicate]
    refine ⟨?_, ?_⟩
    · rw [Multiset.card_map, hcard, hsuppcard, hsplit, Nat.add_sub_cancel_left]
      rfl
    · intro b hb
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hb
      exact hones i (Finset.mem_val.mp hi)
  rw [fullCycleType, hct, hrep, ← Multiset.map_add, Finset.filter_val, Finset.filter_val,
    Multiset.filter_add_not]

end Perm

/-! ## 2. Frobenius conjugates in an arbitrary extension of a finite field -/
section Conjugates
variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]

/-- `f(x^q) = f(x)^q` for `f ∈ K[X]`, `q = |K|`. -/
theorem aeval_pow_card (f : K[X]) (x : E) :
    aeval (x ^ Fintype.card K) f = (aeval x f) ^ Fintype.card K := by
  rw [← expand_aeval, FiniteField.expand_card, map_pow]

/-- `f(x^{q^i}) = f(x)^{q^i}` for `f ∈ K[X]`, `q = |K|`. -/
theorem aeval_pow_card_pow (f : K[X]) (x : E) (i : ℕ) :
    aeval (x ^ Fintype.card K ^ i) f = (aeval x f) ^ Fintype.card K ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, aeval_pow_card, ih, ← pow_mul]

/-- `α^{q^m} = α` for `m = deg minpoly_K α`. -/
theorem pow_card_pow_natDegree_minpoly {α : E} (hα : IsIntegral K α) :
    α ^ Fintype.card K ^ (minpoly K α).natDegree = α := by
  haveI : FiniteDimensional K (IntermediateField.adjoin K {α}) :=
    IntermediateField.adjoin.finiteDimensional hα
  haveI : Finite (IntermediateField.adjoin K {α}) := Module.finite_of_finite K
  have hmin : minpoly K (⟨α, IntermediateField.mem_adjoin_simple_self K α⟩ :
      IntermediateField.adjoin K {α}) = minpoly K α := IntermediateField.minpoly_eq _
  have h := NormCriterion.pow_card_pow_natDegree_minpoly (K := K)
    (⟨α, IntermediateField.mem_adjoin_simple_self K α⟩ : IntermediateField.adjoin K {α})
  rw [hmin] at h
  exact congrArg Subtype.val h

/-- **The minimal polynomial over a finite field splits into the Frobenius conjugates**, in
    any extension containing one root: `minpoly_K α = ∏_{i<m} (X − α^{q^i})`. -/
theorem minpoly_map_eq_prod {α : E} (hα : IsIntegral K α) :
    (minpoly K α).map (algebraMap K E) =
      ∏ i ∈ Finset.range (minpoly K α).natDegree, (X - C (α ^ Fintype.card K ^ i)) := by
  haveI : FiniteDimensional K (IntermediateField.adjoin K {α}) :=
    IntermediateField.adjoin.finiteDimensional hα
  haveI : Finite (IntermediateField.adjoin K {α}) := Module.finite_of_finite K
  have hmin : minpoly K (⟨α, IntermediateField.mem_adjoin_simple_self K α⟩ :
      IntermediateField.adjoin K {α}) = minpoly K α := IntermediateField.minpoly_eq _
  have h := NormCriterion.minpoly_map_eq_conjProd_finite (K := K)
    (⟨α, IntermediateField.mem_adjoin_simple_self K α⟩ : IntermediateField.adjoin K {α})
  have h2 := congrArg (Polynomial.map (algebraMap (IntermediateField.adjoin K {α}) E)) h
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hmin] at h2
  rw [h2, NormCriterion.conjProd, Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.map_sub, map_X, map_C, NormCriterion.frob_pow_apply]
  rfl

/-- The roots of `minpoly_K α` in `E` are the conjugates `α^{q^i}`, `i < m`. -/
theorem roots_minpoly_map {α : E} (hα : IsIntegral K α) :
    ((minpoly K α).map (algebraMap K E)).roots =
      (Finset.range (minpoly K α).natDegree).val.map (fun i : ℕ => α ^ Fintype.card K ^ i) := by
  have hcomp : (fun i : ℕ => (X - C (α ^ Fintype.card K ^ i) : E[X])) =
      (fun a : E => X - C a) ∘ (fun i : ℕ => α ^ Fintype.card K ^ i) := rfl
  rw [minpoly_map_eq_prod hα, Finset.prod_eq_multiset_prod, hcomp, ← Multiset.map_map,
    roots_multiset_prod_X_sub_C]

/-- The `m` conjugates `α^{q^i}`, `i < m = deg minpoly_K α`, are pairwise distinct. -/
theorem pow_card_pow_injOn {α : E} (hα : IsIntegral K α) :
    Set.InjOn (fun i : ℕ => α ^ Fintype.card K ^ i) (Set.Iio (minpoly K α).natDegree) := by
  have hsep : ((minpoly K α).map (algebraMap K E)).Separable :=
    (PerfectField.separable_of_irreducible (minpoly.irreducible hα)).map
  have hnd := nodup_roots hsep
  rw [roots_minpoly_map hα] at hnd
  intro i hi j hj hij
  exact Multiset.inj_on_of_nodup_map hnd i (by simpa using hi) j (by simpa using hj) hij

/-- Every root in `E` of `minpoly_K α` is a conjugate `α^{q^i}` with `i < m`. -/
theorem exists_pow_eq_of_aeval_minpoly {α : E} (hα : IsIntegral K α) {y : E}
    (hy : aeval y (minpoly K α) = 0) :
    ∃ i < (minpoly K α).natDegree, α ^ Fintype.card K ^ i = y := by
  have hmap0 : (minpoly K α).map (algebraMap K E) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr (minpoly.ne_zero hα)
  have hmem : y ∈ ((minpoly K α).map (algebraMap K E)).roots := by
    rw [mem_roots hmap0, IsRoot.def, eval_map, ← aeval_def]
    exact hy
  rw [roots_minpoly_map hα, Multiset.mem_map] at hmem
  obtain ⟨i, hi, rfl⟩ := hmem
  exact ⟨i, Finset.mem_range.1 (Finset.mem_val.mp hi), rfl⟩

/-- A conjugate `α^{q^i}` has the same minimal polynomial as `α`. -/
theorem minpoly_pow_card_pow {α : E} (hα : IsIntegral K α) (i : ℕ) :
    minpoly K (α ^ Fintype.card K ^ i) = minpoly K α :=
  (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hα)
    (by rw [aeval_pow_card_pow, minpoly.aeval, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)])
    (minpoly.monic hα)).symm

/-- **The Frobenius orbit of a root of an irreducible polynomial is its whole root set.**
    For `h ∈ K[X]` irreducible with a root `α ∈ E`, the roots of `h` in `E` are exactly the
    `α^{q^i}` with `i < deg h`. -/
theorem rootSet_of_irreducible {h : K[X]} (hirr : Irreducible h) {α : E}
    (hα : aeval α h = 0) :
    h.rootSet E = (fun i : ℕ => α ^ Fintype.card K ^ i) '' Set.Iio h.natDegree := by
  have hint : IsIntegral K α := isAlgebraic_iff_isIntegral.1 ⟨h, hirr.ne_zero, hα⟩
  have hmin := minpoly.eq_of_irreducible hirr hα
  have hdeg : (minpoly K α).natDegree = h.natDegree := by
    rw [← hmin, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hirr.ne_zero))]
  have hroot : ∀ y : E, aeval y h = 0 ↔ aeval y (minpoly K α) = 0 := by
    intro y
    rw [← hmin, map_mul, aeval_C, mul_eq_zero, or_iff_left]
    exact (map_ne_zero_iff _ (algebraMap K E).injective).2
      (inv_ne_zero (leadingCoeff_ne_zero.2 hirr.ne_zero))
  ext y
  rw [mem_rootSet_of_ne hirr.ne_zero, hroot, Set.mem_image]
  constructor
  · intro hy
    obtain ⟨i, hi, rfl⟩ := exists_pow_eq_of_aeval_minpoly hint hy
    exact ⟨i, by rw [← hdeg]; exact hi, rfl⟩
  · rintro ⟨i, -, rfl⟩
    rw [aeval_pow_card_pow, minpoly.aeval, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]

/-- **The Frobenius orbit of a root of an irreducible `h` has exactly `deg h` elements**:
    an irreducible `h ∈ K[X]` with one root in `E` has `deg h` distinct roots in `E`. -/
theorem card_rootSet_of_irreducible {h : K[X]} (hirr : Irreducible h) {α : E}
    (hα : aeval α h = 0) : Fintype.card (h.rootSet E) = h.natDegree := by
  classical
  have hint : IsIntegral K α := isAlgebraic_iff_isIntegral.1 ⟨h, hirr.ne_zero, hα⟩
  have hmin := minpoly.eq_of_irreducible hirr hα
  have hdeg : (minpoly K α).natDegree = h.natDegree := by
    rw [← hmin, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hirr.ne_zero))]
  have hset : h.rootSet E =
      ((Finset.range h.natDegree).image (fun i : ℕ => α ^ Fintype.card K ^ i) : Finset E) := by
    rw [rootSet_of_irreducible hirr hα, Finset.coe_image, Finset.coe_range]
  rw [← Set.toFinset_card, Set.toFinset_congr hset, Finset.toFinset_coe,
    Finset.card_image_of_injOn, Finset.card_range]
  rw [Finset.coe_range, ← hdeg]
  exact pow_card_pow_injOn hint

end Conjugates

/-! ## 3. The Frobenius permutation of the roots, and its cycle type -/
section FrobPerm
variable {K : Type*} [Field K] [Fintype K] (E : Type*) [Field E] [Algebra K E]

/-- The Frobenius `x ↦ x^q` on the root set of `f` in `E`. -/
def frobMap (f : K[X]) : f.rootSet E → f.rootSet E := fun x =>
  ⟨(x : E) ^ Fintype.card K, by
    have hx := mem_rootSet'.1 x.2
    exact mem_rootSet'.2 ⟨hx.1, by
      rw [aeval_pow_card, hx.2, zero_pow Fintype.card_ne_zero]⟩⟩

omit [Fintype K] in
variable {E} in
/-- A root of `f` in `E` is integral over `K`. -/
theorem isIntegral_of_mem_rootSet {f : K[X]} (x : f.rootSet E) : IsIntegral K (x : E) := by
  have hx := mem_rootSet'.1 x.2
  refine isAlgebraic_iff_isIntegral.1 ⟨f, ?_, hx.2⟩
  rintro rfl
  exact hx.1 (Polynomial.map_zero _)

theorem frobMap_surjective (f : K[X]) : Function.Surjective (frobMap E f) := by
  intro x
  have hint := isIntegral_of_mem_rootSet x
  have hpos := minpoly.natDegree_pos hint
  have hx := mem_rootSet'.1 x.2
  refine ⟨⟨(x : E) ^ Fintype.card K ^ ((minpoly K (x : E)).natDegree - 1),
    mem_rootSet'.2 ⟨hx.1, by
      rw [aeval_pow_card_pow, hx.2, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]⟩⟩, ?_⟩
  apply Subtype.ext
  show ((x : E) ^ Fintype.card K ^ ((minpoly K (x : E)).natDegree - 1)) ^ Fintype.card K = x
  rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hpos]
  exact pow_card_pow_natDegree_minpoly hint

/-- **The Frobenius permutation** `x ↦ x^q` of the roots of `f ∈ K[X]` in `E`. -/
noncomputable def frobPerm (f : K[X]) : Equiv.Perm (f.rootSet E) :=
  Equiv.ofBijective (frobMap E f)
    ⟨Finite.injective_iff_surjective.2 (frobMap_surjective E f), frobMap_surjective E f⟩

theorem frobPerm_coe (f : K[X]) (x : f.rootSet E) :
    ((frobPerm E f x : f.rootSet E) : E) = (x : E) ^ Fintype.card K := rfl

/-- The `i`-th power of the Frobenius permutation is `x ↦ x^{q^i}`. -/
theorem frobPerm_pow_coe (f : K[X]) (i : ℕ) (x : f.rootSet E) :
    (((frobPerm E f ^ i) x : f.rootSet E) : E) = (x : E) ^ Fintype.card K ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, frobPerm_coe, ih, ← pow_mul, ← pow_succ]

/-- Two roots of `f` lie in the same Frobenius cycle iff they have the same minimal
    polynomial over `K`, i.e. iff they are roots of the same irreducible factor of `f`. -/
theorem sameCycle_frobPerm_iff (f : K[X]) (x y : f.rootSet E) :
    (frobPerm E f).SameCycle x y ↔ minpoly K (x : E) = minpoly K (y : E) := by
  have hint := isIntegral_of_mem_rootSet x
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    rw [frobPerm_pow_coe, minpoly_pow_card_pow hint]
  · intro h
    have hy : aeval (y : E) (minpoly K (x : E)) = 0 := by rw [h]; exact minpoly.aeval K _
    obtain ⟨i, -, hi⟩ := exists_pow_eq_of_aeval_minpoly hint hy
    refine ⟨(i : ℤ), ?_⟩
    rw [zpow_natCast]
    apply Subtype.ext
    rw [frobPerm_pow_coe]
    exact hi

variable [DecidableEq E]

/-- **Factorisation type = Frobenius cycle type.**  Let `f = ∏_{i∈s} h i ∈ K[X]` with
    pairwise distinct monic irreducible `h i` (so `f` is squarefree), each having a root in
    the extension `E` (automatic if `f` splits in `E`).  Then the full cycle type of the
    Frobenius `x ↦ x^{|K|}` on the roots of `f` in `E` is the multiset of the degrees of the
    irreducible factors of `f`. -/
theorem fullCycleType_frobPerm {ι : Type*} (s : Finset ι) (h : ι → K[X])
    (hirr : ∀ i ∈ s, Irreducible (h i)) (hmon : ∀ i ∈ s, (h i).Monic)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, h i = h j → i = j)
    {f : K[X]} (hf : f = ∏ i ∈ s, h i) (hroot : ∀ i ∈ s, ∃ α : E, aeval α (h i) = 0) :
    fullCycleType (frobPerm E f) = s.val.map (fun i => (h i).natDegree) := by
  classical
  have hfmon : f.Monic := by rw [hf]; exact monic_prod_of_monic _ _ hmon
  have hmap0 : f.map (algebraMap K E) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr hfmon.ne_zero
  have hfac : ∀ y : E, aeval y f = 0 ↔ ∃ i ∈ s, aeval y (h i) = 0 := by
    intro y
    rw [hf, map_prod, Finset.prod_eq_zero_iff]
  have hmin : ∀ i ∈ s, ∀ y : E, aeval y (h i) = 0 → h i = minpoly K y := fun i hi y hy =>
    minpoly.eq_of_irreducible_of_monic (hirr i hi) hy (hmon i hi)
  rw [fullCycleType_eq_map_card_fiber (frobPerm E f) (s.image h)
    (fun x => minpoly K (x : E)) ?_ ?_ (sameCycle_frobPerm_iff E f)]
  · rw [Finset.image_val_of_injOn (fun i hi j hj hij => hdist i hi j hj hij), Multiset.map_map]
    apply Multiset.map_congr rfl
    intro i hi
    have hi' : i ∈ s := Finset.mem_val.mp hi
    obtain ⟨α, hα⟩ := hroot i hi'
    have hint : IsIntegral K α := isAlgebraic_iff_isIntegral.1 ⟨h i, (hirr i hi').ne_zero, hα⟩
    have hm := hmin i hi' α hα
    rw [Function.comp_apply]
    have himg : (Finset.univ.filter (fun x : f.rootSet E => minpoly K (x : E) = h i)).image
        Subtype.val = (Finset.range (h i).natDegree).image
          (fun j : ℕ => α ^ Fintype.card K ^ j) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hy : aeval (x : E) (minpoly K α) = 0 := by
          rw [← hm, ← hx]; exact minpoly.aeval K _
        obtain ⟨j, hj, hjy⟩ := exists_pow_eq_of_aeval_minpoly hint hy
        exact ⟨j, by rw [hm]; exact hj, hjy⟩
      · rintro ⟨j, -, rfl⟩
        have hy : aeval (α ^ Fintype.card K ^ j) (h i) = 0 := by
          rw [aeval_pow_card_pow, hα, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]
        exact ⟨⟨_, mem_rootSet'.2 ⟨hmap0, (hfac _).2 ⟨i, hi', hy⟩⟩⟩,
          (hmin i hi' _ hy).symm, rfl⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
      Finset.card_image_of_injOn, Finset.card_range]
    rw [Finset.coe_range, hm]
    exact pow_card_pow_injOn hint
  · intro x
    obtain ⟨i, hi, hx⟩ := (hfac _).1 (mem_rootSet'.1 x.2).2
    exact Finset.mem_image.2 ⟨i, hi, hmin i hi _ hx⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨α, hα⟩ := hroot i hi
    exact ⟨⟨α, mem_rootSet'.2 ⟨hmap0, (hfac _).2 ⟨i, hi, hα⟩⟩⟩, (hmin i hi α hα).symm⟩

/-- The same over an algebraically closed extension `E` (e.g. `AlgebraicClosure K`): every
    irreducible factor has a root there. -/
theorem fullCycleType_frobPerm_of_isAlgClosed [IsAlgClosed E] {ι : Type*} (s : Finset ι)
    (h : ι → K[X]) (hirr : ∀ i ∈ s, Irreducible (h i)) (hmon : ∀ i ∈ s, (h i).Monic)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, h i = h j → i = j) {f : K[X]} (hf : f = ∏ i ∈ s, h i) :
    fullCycleType (frobPerm E f) = s.val.map (fun i => (h i).natDegree) :=
  fullCycleType_frobPerm E s h hirr hmon hdist hf (fun i hi =>
    IsAlgClosed.exists_aeval_eq_zero E (h i) (degree_pos_of_irreducible (hirr i hi)).ne')

omit [Fintype K] in
/-- A squarefree monic polynomial over a field is the product of the finite set of its
    normalized (monic) irreducible factors. -/
theorem factorization_of_squarefree [DecidableEq K] {f : K[X]} (hmon : f.Monic)
    (hsq : Squarefree f) :
    ∃ s : Finset K[X], s.val = UniqueFactorizationMonoid.normalizedFactors f ∧
      (∀ g ∈ s, Irreducible g) ∧ (∀ g ∈ s, g.Monic) ∧ (∀ g ∈ s, g ∣ f) ∧ f = ∏ g ∈ s, g := by
  have hnd : (UniqueFactorizationMonoid.normalizedFactors f).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmon.ne_zero).1 hsq
  refine ⟨⟨UniqueFactorizationMonoid.normalizedFactors f, hnd⟩, rfl, ?_, ?_, ?_, ?_⟩
  · intro g hg
    exact UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
  · intro g hg
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor g hg]
    exact monic_normalize (UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg).ne_zero
  · intro g hg
    exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hg
  · rw [Finset.prod_eq_multiset_prod]
    show f = (Multiset.map (fun g => g) (UniqueFactorizationMonoid.normalizedFactors f)).prod
    rw [Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmon.ne_zero,
      hmon.normalize_eq_self]

/-- **Factorisation type = Frobenius cycle type, for a squarefree monic `f`.**  If every
    irreducible factor of `f` has a root in `E` (e.g. `f` splits in `E`), the full cycle type
    of the Frobenius on the roots of `f` in `E` is the multiset of the degrees of the
    normalized irreducible factors of `f`. -/
theorem fullCycleType_frobPerm_normalizedFactors [DecidableEq K] {f : K[X]} (hmon : f.Monic)
    (hsq : Squarefree f)
    (hroot : ∀ g : K[X], Irreducible g → g ∣ f → ∃ α : E, aeval α g = 0) :
    fullCycleType (frobPerm E f) =
      (UniqueFactorizationMonoid.normalizedFactors f).map natDegree := by
  obtain ⟨s, hval, hirr, hmo, hdvd, hprod⟩ := factorization_of_squarefree hmon hsq
  rw [fullCycleType_frobPerm E s (fun g => g) hirr hmo (fun _ _ _ _ h => h) hprod
    (fun g hg => hroot g (hirr g hg) (hdvd g hg)), hval]

end FrobPerm

/-! ## 4. Bridge to the norm criterion -/
section NormForm
variable {p : ℕ} [Fact p.Prime] (E : Type*) [Field E] [Algebra (ZMod p) E] [DecidableEq E]

/-- **Norm forms are detected by the Frobenius cycle type.**  Let `G = ∏_{i∈s} h i ∈ F_p[Y]`
    with pairwise distinct monic irreducible `h i`, each with a root in `E`.  Then `G` is a
    norm form over `F_{p^d}` iff `d` divides every cycle length of the Frobenius `x ↦ x^p`
    on the roots of `G` in `E`. -/
theorem isNormForm_iff_cycleType {d : ℕ} (hd : d ≠ 0) {ι : Type*} (s : Finset ι)
    (h : ι → (ZMod p)[X]) (hirr : ∀ i ∈ s, Irreducible (h i)) (hmon : ∀ i ∈ s, (h i).Monic)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, h i = h j → i = j) {G : (ZMod p)[X]} (hG : G = ∏ i ∈ s, h i)
    (hroot : ∀ i ∈ s, ∃ α : E, aeval α (h i) = 0) :
    Monodromy.IsNormForm p d G ↔ ∀ k ∈ fullCycleType (frobPerm E G), d ∣ k := by
  have hprod : G = ∏ i ∈ s, h i ^ (1 : ℕ) := by simpa using hG
  rw [fullCycleType_frobPerm E s h hirr hmon hdist hG hroot, Monodromy.IsNormForm]
  conv_lhs => rw [hprod]
  rw [NormCriterion.normForm_iff_galoisField p d hd s h (fun _ => 1) hirr hmon hdist]
  simp [Multiset.mem_map]

/-- The same for a squarefree monic `G ∈ F_p[Y]`, with no factorisation supplied: if every
    irreducible factor of `G` has a root in `E`, then `G` is a norm form over `F_{p^d}` iff
    `d` divides every cycle length of the Frobenius on the roots of `G` in `E`. -/
theorem isNormForm_iff_cycleType_of_squarefree {d : ℕ} (hd : d ≠ 0) {G : (ZMod p)[X]}
    (hmon : G.Monic) (hsq : Squarefree G)
    (hroot : ∀ g : (ZMod p)[X], Irreducible g → g ∣ G → ∃ α : E, aeval α g = 0) :
    Monodromy.IsNormForm p d G ↔ ∀ k ∈ fullCycleType (frobPerm E G), d ∣ k := by
  obtain ⟨s, -, hirr, hmo, hdvd, hprod⟩ := factorization_of_squarefree hmon hsq
  exact isNormForm_iff_cycleType E hd s (fun g => g) hirr hmo (fun _ _ _ _ h => h) hprod
    (fun g hg => hroot g (hirr g hg) (hdvd g hg))

/-- Over an algebraically closed `E` (e.g. `AlgebraicClosure (ZMod p)`): a squarefree monic
    `G ∈ F_p[Y]` is a norm form over `F_{p^d}` iff `d` divides every cycle length of the
    Frobenius on its roots. -/
theorem isNormForm_iff_cycleType_of_isAlgClosed [IsAlgClosed E] {d : ℕ} (hd : d ≠ 0)
    {G : (ZMod p)[X]} (hmon : G.Monic) (hsq : Squarefree G) :
    Monodromy.IsNormForm p d G ↔ ∀ k ∈ fullCycleType (frobPerm E G), d ∣ k :=
  isNormForm_iff_cycleType_of_squarefree E hd hmon hsq (fun g hg _ =>
    IsAlgClosed.exists_aeval_eq_zero E g (degree_pos_of_irreducible hg).ne')

end NormForm

end FrobeniusCycle
