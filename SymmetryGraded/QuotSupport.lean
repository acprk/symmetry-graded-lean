/-
  QuotSupport.lean

  Proposition "Monomial support constraint" (Section 2.6) of
  "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping", stated on the
  quotient `V = K[X]/(G_S)` over a field `K`, for elements `f, θ ∈ V` and their isotypic
  components `f_i = π_i(f)`, `θ_i = π_i(θ)` (`Isotypic.piQ`).

  `Character.lean` proves the statement for coefficient sequences.  Here `A ∈ K` has exact
  order `r`, the support `S` is `A`-stable, `σ_A` is the descended rotation `Isotypic.sigmaL`
  and the hypothesis is the covariance `σ_A(f) = A^j f + θ` in `V`.  The "monomials" of an
  element of `V` are its coordinates in the power basis `1, X, …, X^{|S|-1}`.

  * `sigmaL_root_pow`, `repr_sigmaL`, `repr_piQ`
        `σ_A` and `π_i` in power-basis coordinates: `σ_A` scales the `k`-th coordinate by
        `A^k`, and `π_i` keeps the coordinates `k ≡ i (mod r)`;
  * `covariance_coord`          `(A^k − A^j)·[X^k]f = [X^k]θ` for every `k < |S|`;
  * `covariance_component`      `(A^i − A^j)·f_i = θ_i` for every `i`;
  * `theta_component_eq_zero`   `θ_j = 0`;
  * `component_determined`      `f_i = θ_i/(A^i − A^j)` for `i ≠ j`;
  * `covariance_decomposition`  `f = f_j + Σ_{i ≠ j} θ_i/(A^i − A^j)`;
  * `covariance_free`           conversely, for `θ_j = 0` and ANY `g ∈ V_j` the element
                                `g + Σ_{i ≠ j} θ_i/(A^i − A^j)` satisfies the covariance
                                ("`f_j` is free");
  * `support_subset`, `card_support_sdiff_le`, `card_support_le`
        the monomials of `f` lie among those of `θ` and the class `k ≡ j (mod r)`; `f` has
        at most `dim V_j = ⌈(|S| − j)/r⌉` monomials beyond those of `θ`.
-/
import Mathlib
import SymmetryGraded.Isotypic

namespace QuotSupport

open Polynomial Finset

variable {K : Type*} [Field K] [DecidableEq K] {A : K} {S : Finset K}

/-- The power basis `1, X, …, X^{|S|-1}` of `V = K[X]/(G_S)`. -/
noncomputable abbrev pb (S : Finset K) :
    Module.Basis (Fin (GaloisCommute.G S).natDegree) K (AdjoinRoot (GaloisCommute.G S)) :=
  (AdjoinRoot.powerBasis' (Isotypic.monic_G S)).basis

omit [DecidableEq K] in
theorem pb_apply (S : Finset K) (i : Fin (GaloisCommute.G S).natDegree) :
    pb S i = (AdjoinRoot.root (GaloisCommute.G S)) ^ (i : ℕ) := by
  show (AdjoinRoot.powerBasis' (Isotypic.monic_G S)).basis i = _
  rw [(AdjoinRoot.powerBasis' (Isotypic.monic_G S)).basis_eq_pow i, AdjoinRoot.powerBasis'_gen]

/-- `σ_A(X^k) = A^k X^k` in `V`. -/
theorem sigmaL_root_pow (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (k : ℕ) :
    Isotypic.sigmaL hA hS ((AdjoinRoot.root (GaloisCommute.G S)) ^ k)
      = (A ^ k) • (AdjoinRoot.root (GaloisCommute.G S)) ^ k := by
  have hroot : (AdjoinRoot.root (GaloisCommute.G S)) ^ k
      = AdjoinRoot.mk (GaloisCommute.G S) (X ^ k) := by
    rw [map_pow, AdjoinRoot.mk_X]
  have hsig : GaloisCommute.sigma A ((X : K[X]) ^ k) = C (A ^ k) * X ^ k := by
    rw [map_pow, GaloisCommute.sigma_X, mul_pow, ← C_pow]
  rw [hroot, Isotypic.sigmaL_mk, hsig, ← smul_eq_C_mul, ← AdjoinRoot.smul_mk]

/-- In power-basis coordinates `σ_A` scales the `k`-th coordinate by `A^k`. -/
theorem repr_sigmaL (hA : IsUnit A) (hS : S.image (fun a => A * a) = S)
    (v : AdjoinRoot (GaloisCommute.G S)) (i : Fin (GaloisCommute.G S).natDegree) :
    (pb S).repr (Isotypic.sigmaL hA hS v) i = A ^ (i : ℕ) * (pb S).repr v i := by
  have h : (Finsupp.lapply i ∘ₗ (pb S).repr.toLinearMap ∘ₗ Isotypic.sigmaL hA hS)
      = (A ^ (i : ℕ)) • (Finsupp.lapply i ∘ₗ (pb S).repr.toLinearMap) := by
    refine (pb S).ext fun k => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
      LinearEquiv.coe_coe]
    rw [pb_apply, sigmaL_root_pow, ← pb_apply, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
    split_ifs with hk
    · rw [hk]
    · rw [mul_zero, mul_zero]
  exact LinearMap.congr_fun h v

/-- In power-basis coordinates `π_i` keeps the coordinates `k ≡ i (mod r)`. -/
theorem repr_piQ (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {r : ℕ}
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) (i : ℕ)
    (v : AdjoinRoot (GaloisCommute.G S)) (k : Fin (GaloisCommute.G S).natDegree) :
    (pb S).repr (Isotypic.piQ hA hS r i v) k
      = if (k : ℕ) % r = i % r then (pb S).repr v k else 0 := by
  have h : (Finsupp.lapply k ∘ₗ (pb S).repr.toLinearMap ∘ₗ Isotypic.piQ hA hS r i)
      = (if (k : ℕ) % r = i % r then (1 : K) else 0)
          • (Finsupp.lapply k ∘ₗ (pb S).repr.toLinearMap) := by
    refine (pb S).ext fun l => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
      LinearEquiv.coe_coe]
    rw [pb_apply, Isotypic.piQ_root_pow hA hS hAr hord hr]
    have hrepr : ((pb S).repr ((AdjoinRoot.root (GaloisCommute.G S)) ^ (l : ℕ))) k
        = if l = k then 1 else 0 := by
      rw [← pb_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hmod : (l : ℕ) % r = i % r
    · rw [if_pos hmod, hrepr]
      by_cases hlk : l = k
      · subst hlk
        rw [if_pos rfl, if_pos hmod, smul_eq_mul, mul_one]
      · rw [if_neg hlk, smul_zero]
    · rw [if_neg hmod, map_zero, Finsupp.zero_apply, hrepr]
      by_cases hlk : l = k
      · subst hlk
        rw [if_neg hmod, zero_smul]
      · rw [if_neg hlk, smul_zero]
  have := LinearMap.congr_fun h v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
    LinearEquiv.coe_coe, smul_eq_mul] at this
  rw [this]
  split_ifs
  · rw [one_mul]
  · rw [zero_mul]

/-- **Proposition "Monomial support constraint", coordinate form on `V`.**  If
    `σ_A(f) = A^j f + θ` in `V`, then `(A^k − A^j)·[X^k]f = [X^k]θ` for every `k < |S|`. -/
theorem covariance_coord (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {j : ℕ}
    {f θ : AdjoinRoot (GaloisCommute.G S)}
    (hcov : Isotypic.sigmaL hA hS f = (A ^ j) • f + θ)
    (k : Fin (GaloisCommute.G S).natDegree) :
    (A ^ (k : ℕ) - A ^ j) * (pb S).repr f k = (pb S).repr θ k := by
  have h := repr_sigmaL hA hS f k
  rw [hcov, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
  linear_combination (-1 : K) * h

/-- **Proposition "Monomial support constraint", component form.**  Comparing isotypic
    components of `σ_A(f) = A^j f + θ` gives `(A^i − A^j)·f_i = θ_i` for every `i`. -/
theorem covariance_component (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {r : ℕ}
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) {j : ℕ}
    {f θ : AdjoinRoot (GaloisCommute.G S)}
    (hcov : Isotypic.sigmaL hA hS f = (A ^ j) • f + θ) (i : ℕ) :
    (A ^ i - A ^ j) • Isotypic.piQ hA hS r i f = Isotypic.piQ hA hS r i θ := by
  refine (pb S).ext_elem fun k => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, repr_piQ hA hS hAr hord hr,
    repr_piQ hA hS hAr hord hr]
  by_cases hmod : (k : ℕ) % r = i % r
  · rw [if_pos hmod, if_pos hmod, ← covariance_coord hA hS hcov k,
      (GaloisCommute.pow_eq_pow_iff hAr hord hr (k : ℕ) i).mpr hmod]
  · rw [if_neg hmod, if_neg hmod, mul_zero]

/-- **Proposition "Monomial support constraint": `θ_j = 0`.** -/
theorem theta_component_eq_zero (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {r : ℕ}
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) {j : ℕ}
    {f θ : AdjoinRoot (GaloisCommute.G S)}
    (hcov : Isotypic.sigmaL hA hS f = (A ^ j) • f + θ) :
    Isotypic.piQ hA hS r j θ = 0 := by
  rw [← covariance_component hA hS hAr hord hr hcov j, sub_self, zero_smul]

omit [DecidableEq K] in
/-- `A^i ≠ A^j` for distinct `i, j < r`. -/
theorem pow_sub_pow_ne_zero {r : ℕ} (hAr : A ^ r = 1)
    (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) {i j : ℕ} (hi : i < r) (hj : j < r)
    (hij : i ≠ j) : A ^ i - A ^ j ≠ 0 := by
  intro h
  have := (GaloisCommute.pow_eq_pow_iff hAr hord hr i j).mp (sub_eq_zero.mp h)
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact hij this

/-- **Proposition "Monomial support constraint": the components `f_i`, `i ≠ j`, are
    determined, `f_i = θ_i/(A^i − A^j)`.** -/
theorem component_determined (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {r : ℕ}
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) {i j : ℕ}
    (hi : i < r) (hj : j < r) (hij : i ≠ j) {f θ : AdjoinRoot (GaloisCommute.G S)}
    (hcov : Isotypic.sigmaL hA hS f = (A ^ j) • f + θ) :
    Isotypic.piQ hA hS r i f = (A ^ i - A ^ j)⁻¹ • Isotypic.piQ hA hS r i θ := by
  rw [← covariance_component hA hS hAr hord hr hcov i, smul_smul,
    inv_mul_cancel₀ (pow_sub_pow_ne_zero hAr hord hr hi hj hij), one_smul]

/-- The resolution `v = Σ_{i<r} π_i(v)` with the `j`-th term split off. -/
theorem piQ_add_sum_erase (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {r : ℕ}
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) {j : ℕ}
    (hj : j < r) (v : AdjoinRoot (GaloisCommute.G S)) :
    Isotypic.piQ hA hS r j v + ∑ i ∈ (range r).erase j, Isotypic.piQ hA hS r i v = v := by
  rw [Finset.add_sum_erase (range r) (fun i => Isotypic.piQ hA hS r i v)
    (Finset.mem_range.mpr hj), ← LinearMap.sum_apply, Isotypic.sum_piQ hA hS hAr hord hr,
    LinearMap.id_coe, id_eq]

/-- **Proposition "Monomial support constraint", assembled.**  If `σ_A(f) = A^j f + θ`, then
    `f = f_j + Σ_{i<r, i≠j} θ_i/(A^i − A^j)`: outside its `j`-th component `f` is a known
    function of `θ`. -/
theorem covariance_decomposition (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {r : ℕ}
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) {j : ℕ}
    (hj : j < r) {f θ : AdjoinRoot (GaloisCommute.G S)}
    (hcov : Isotypic.sigmaL hA hS f = (A ^ j) • f + θ) :
    f = Isotypic.piQ hA hS r j f
      + ∑ i ∈ (range r).erase j, (A ^ i - A ^ j)⁻¹ • Isotypic.piQ hA hS r i θ := by
  conv_lhs => rw [← piQ_add_sum_erase hA hS hAr hord hr hj f]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_erase, Finset.mem_range] at hi
  exact component_determined hA hS hAr hord hr hi.2 hj hi.1 hcov

/-- **Proposition "Monomial support constraint": `f_j` is free.**  Conversely, if `θ_j = 0`
    then for every `g ∈ V_j` the element `g + Σ_{i<r, i≠j} θ_i/(A^i − A^j)` satisfies the
    covariance `σ_A(f) = A^j f + θ`. -/
theorem covariance_free (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {r : ℕ}
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) {j : ℕ}
    (hj : j < r) {g θ : AdjoinRoot (GaloisCommute.G S)}
    (hg : g ∈ Isotypic.Vcomp hA hS r j) (hθ : Isotypic.piQ hA hS r j θ = 0) :
    Isotypic.sigmaL hA hS
        (g + ∑ i ∈ (range r).erase j, (A ^ i - A ^ j)⁻¹ • Isotypic.piQ hA hS r i θ)
      = (A ^ j) • (g + ∑ i ∈ (range r).erase j, (A ^ i - A ^ j)⁻¹ • Isotypic.piQ hA hS r i θ)
        + θ := by
  have hθsum : ∑ i ∈ (range r).erase j, Isotypic.piQ hA hS r i θ = θ := by
    have h := piQ_add_sum_erase hA hS hAr hord hr hj θ
    rwa [hθ, zero_add] at h
  have hsig : ∀ i, Isotypic.sigmaL hA hS (Isotypic.piQ hA hS r i θ)
      = (A ^ i) • Isotypic.piQ hA hS r i θ := fun i =>
    Isotypic.sigmaL_apply_of_mem_Vcomp hA hS hAr hord hr i ⟨θ, rfl⟩
  have key : ∀ P : ℕ → AdjoinRoot (GaloisCommute.G S),
      (A ^ j) • g + ∑ i ∈ (range r).erase j, (A ^ i - A ^ j)⁻¹ • (A ^ i) • P i
        = (A ^ j) • (g + ∑ i ∈ (range r).erase j, (A ^ i - A ^ j)⁻¹ • P i)
          + ∑ i ∈ (range r).erase j, P i := by
    intro P
    rw [smul_add, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hi
    have hne : A ^ i - A ^ j ≠ 0 := pow_sub_pow_ne_zero hAr hord hr hi.2 hj hi.1
    have hc : (A ^ i - A ^ j)⁻¹ * A ^ i = A ^ j * (A ^ i - A ^ j)⁻¹ + 1 := by
      field_simp
      ring
    rw [smul_smul, smul_smul, hc, add_smul, one_smul]
  rw [map_add, map_sum, Isotypic.sigmaL_apply_of_mem_Vcomp hA hS hAr hord hr j hg]
  simp only [map_smul, hsig]
  rw [key, hθsum]

/-- **Proposition "Monomial support constraint", support.**  Every monomial of `f` is a
    monomial of `θ` or has exponent `≡ j (mod r)`. -/
theorem support_subset (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {r : ℕ}
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) {j : ℕ}
    (hj : j < r) {f θ : AdjoinRoot (GaloisCommute.G S)}
    (hcov : Isotypic.sigmaL hA hS f = (A ^ j) • f + θ) :
    ((pb S).repr f).support ⊆ ((pb S).repr θ).support ∪
      Finset.univ.filter (fun k : Fin (GaloisCommute.G S).natDegree => (k : ℕ) % r = j) := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  rw [Finset.mem_union, Finsupp.mem_support_iff, Finset.mem_filter]
  by_cases hmod : (k : ℕ) % r = j
  · exact Or.inr ⟨Finset.mem_univ _, hmod⟩
  · left
    rw [← covariance_coord hA hS hcov k]
    refine mul_ne_zero ?_ hk
    intro h
    have := (GaloisCommute.pow_eq_pow_iff hAr hord hr (k : ℕ) j).mp (sub_eq_zero.mp h)
    rw [Nat.mod_eq_of_lt hj] at this
    exact hmod this

/-- The number of exponents `k < |S|`, `k ≡ j (mod r)`, is `dim V_j`. -/
theorem card_filter_eq_finrank (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {r : ℕ}
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) {j : ℕ}
    (hj : j < r) :
    (Finset.univ.filter
      (fun k : Fin (GaloisCommute.G S).natDegree => (k : ℕ) % r = j)).card
      = Module.finrank K (Isotypic.Vcomp hA hS r j) := by
  rw [Isotypic.Vcomp_eq_span hA hS hAr hord hr hj]
  exact (Isotypic.finrank_span_basis_image (AdjoinRoot.powerBasis' (Isotypic.monic_G S)).basis
    (fun i : Fin (GaloisCommute.G S).natDegree => (i : ℕ) % r = j)).symm

/-- **Proposition "Monomial support constraint", count.**  If `σ_A(f) = A^j f + θ` in
    `V = K[X]/(G_S)`, then `f` has at most `dim V_j = ⌈(|S| − j)/r⌉` monomials beyond those
    of `θ`. -/
theorem card_support_sdiff_le (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {r : ℕ}
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) {j : ℕ}
    (hj : j < r) {f θ : AdjoinRoot (GaloisCommute.G S)}
    (hcov : Isotypic.sigmaL hA hS f = (A ^ j) • f + θ) :
    (((pb S).repr f).support \ ((pb S).repr θ).support).card
        ≤ Module.finrank K (Isotypic.Vcomp hA hS r j) ∧
      Module.finrank K (Isotypic.Vcomp hA hS r j) = (S.card + r - 1 - j) / r := by
  refine ⟨?_, Isotypic.finrank_Vcomp hA hS hAr hord hr hj⟩
  rw [← card_filter_eq_finrank hA hS hAr hord hr hj]
  refine Finset.card_le_card fun k hk => ?_
  rw [Finset.mem_sdiff] at hk
  rcases Finset.mem_union.mp (support_subset hA hS hAr hord hr hj hcov hk.1) with h | h
  · exact absurd h hk.2
  · exact h

/-- The same count in additive form: `#monomials(f) ≤ #monomials(θ) + ⌈(|S| − j)/r⌉`. -/
theorem card_support_le (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) {r : ℕ}
    (hAr : A ^ r = 1) (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 1 ≤ r) {j : ℕ}
    (hj : j < r) {f θ : AdjoinRoot (GaloisCommute.G S)}
    (hcov : Isotypic.sigmaL hA hS f = (A ^ j) • f + θ) :
    ((pb S).repr f).support.card
      ≤ ((pb S).repr θ).support.card + (S.card + r - 1 - j) / r := by
  rw [← Isotypic.finrank_Vcomp hA hS hAr hord hr hj,
    ← card_filter_eq_finrank hA hS hAr hord hr hj]
  exact (Finset.card_le_card (support_subset hA hS hAr hord hr hj hcov)).trans
    (Finset.card_union_le _ _)

end QuotSupport
