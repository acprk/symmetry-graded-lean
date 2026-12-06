/-
  RestBigraded.lean

  Proposition "Bigraded decomposition" (Appendix B.2) of
  "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping", over a commutative
  RING, hence for `R = GR(p^e, d)` with `e > 1`.

  `Isotypic.lean` builds the isotypic decomposition of `V = K[X]/(G_S)` over a field `K`.
  The proofs use the field only through two facts: `r` is invertible, and `A^i − A^j` is
  invertible for `i ≢ j (mod r)`.  Here these two facts are the hypothesis
  `PrimRoot A r` on a commutative ring `R`, and the whole statement is rebuilt:

  * `PrimRoot`, `PrimRoot.of_pow_sub_one`
        the hypothesis: `1 ≤ r`, `A^r = 1`, `r ∈ Rˣ`, `A^i − A^j ∈ Rˣ` for `i ≠ j < r`
        (equivalently `A^m − 1 ∈ Rˣ` for `0 < m < r`);
  * `pi`, `pi_coeff`, `sigma_pi`, `sum_pi`, `pi_pi`, `pi_X_pow`
        the character idempotents `π_j = (1/r) Σ_ℓ A^{−jℓ} σ_A^ℓ` on `R[X]`;
  * `sigmaL`, `piQ`, `piQ_mk`, `sum_piQ`, `piQ_piQ`
        their descent to `V = R[X]/(G_S)`;
  * `Vcomp`, `mem_Vcomp_iff_eigen`, `root_pow_mem_Vcomp`, `isInternal_Vcomp`
        `V_j = π_j(V)` is the `A^j`-eigenspace of `σ_A`, `X^k ∈ V_{k mod r}`, and
        `V = ⊕_{j<r} V_j` as an internal direct sum of `R`-submodules;
  * `Vcomp_eq_span`, `free_Vcomp`, `finrank_Vcomp`
        `V_j` is spanned by the monomials `X^k`, `k < |S|`, `k ≡ j (mod r)`, and is free of
        rank `⌈(|S| − j)/r⌉`;
  * `frobV_piQ`, `frobV_mem_Vcomp`, `frobE_image_Vcomp`
        the coefficientwise action of a ring endomorphism `φ` fixing `A` and `S` commutes
        with every `π_j`, and `Frob(V_j) = V_j` for an automorphism `φ`;
  * `isUnit_iff_not_mem_J`, `isUnit_natCast_of_not_dvd`, `primRoot_galoisRing`
        in `GR(p^e, d)`, `e ≥ 1`, the units are the elements outside `(p)`; so `p ∤ r` and
        "`A` has exact order `r` modulo `p`" give `PrimRoot A r`;
  * `bigraded_galoisRing`
        Proposition "Bigraded decomposition" for `R = GR(p^e, d)`, every `e ≥ 1`, with the
        Frobenius `GaloisRing.frob`.
-/
import Mathlib
import SymmetryGraded.Commute
import SymmetryGraded.QuotCommute
import SymmetryGraded.GaloisRingChar

namespace RestBigraded

open Polynomial Finset

/-! ## 1. The hypothesis and the idempotent calculus on `R[X]` -/
section Ring
variable {R : Type*} [CommRing R]

/-- `A` is a "principal" `r`-th root of unity of the ring `R`: `A^r = 1`, `r` is a unit,
    and the differences `A^i − A^j`, `i ≠ j < r`, are units.  Over a field this is "`A` has
    exact order `r`"; over `GR(p^e, d)` it is "`p ∤ r` and `A` has exact order `r` modulo
    `p`" (`primRoot_galoisRing`). -/
structure PrimRoot (A : R) (r : ℕ) : Prop where
  one_le : 1 ≤ r
  pow_eq_one : A ^ r = 1
  isUnit_natCast : IsUnit (r : R)
  isUnit_sub : ∀ i j, i < r → j < r → i ≠ j → IsUnit (A ^ i - A ^ j)

/-- It is enough that `A^m − 1` is a unit for `0 < m < r`. -/
theorem PrimRoot.of_pow_sub_one {A : R} {r : ℕ} (hr : 1 ≤ r) (hAr : A ^ r = 1)
    (hrU : IsUnit (r : R)) (hU : ∀ m, 0 < m → m < r → IsUnit (A ^ m - 1)) :
    PrimRoot A r := by
  have hA : IsUnit A := IsUnit.of_pow_eq_one hAr (by omega)
  have key : ∀ i j, i < r → j < i → IsUnit (A ^ i - A ^ j) := by
    intro i j hi hji
    have hfac : A ^ i - A ^ j = A ^ j * (A ^ (i - j) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hji.le, mul_one]
    rw [hfac]
    exact (hA.pow j).mul (hU (i - j) (by omega) (by omega))
  refine ⟨hr, hAr, hrU, ?_⟩
  intro i j hi hj hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have h1 := key j i hj h
    rw [← neg_sub]
    exact h1.neg
  · exact key i j hi h

variable {A : R} {r : ℕ}

theorem PrimRoot.isUnit (h : PrimRoot A r) : IsUnit A :=
  IsUnit.of_pow_eq_one h.pow_eq_one (by have := h.one_le; omega)

/-- `A^{r−1}` is the inverse of `A`. -/
theorem PrimRoot.inv_mul (h : PrimRoot A r) : A ^ (r - 1) * A = 1 := by
  rw [← pow_succ, Nat.sub_add_cancel h.one_le, h.pow_eq_one]

theorem PrimRoot.pow_mod (h : PrimRoot A r) (k : ℕ) : A ^ k = A ^ (k % r) := by
  conv_lhs => rw [← Nat.div_add_mod k r, pow_add, pow_mul, h.pow_eq_one, one_pow, one_mul]

theorem PrimRoot.inv_pow_r (h : PrimRoot A r) : (A ^ (r - 1)) ^ r = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]

theorem PrimRoot.inv_pow_mod (h : PrimRoot A r) (k : ℕ) :
    (A ^ (r - 1)) ^ k = (A ^ (r - 1)) ^ (k % r) := by
  conv_lhs => rw [← Nat.div_add_mod k r, pow_add, pow_mul, h.inv_pow_r, one_pow, one_mul]

theorem PrimRoot.inv_pow_mul_pow (h : PrimRoot A r) (n : ℕ) :
    (A ^ (r - 1)) ^ n * A ^ n = 1 := by
  rw [← mul_pow, h.inv_mul, one_pow]

/-- The geometric sum `Σ_{ℓ<r} (A^k A^{−j})^ℓ` is `r` for `k ≡ j (mod r)` and `0` otherwise.
    The second case uses that `A^k − A^j` is a unit, not merely nonzero. -/
theorem PrimRoot.geom_sum (h : PrimRoot A r) (k j : ℕ) :
    ∑ ℓ ∈ range r, (A ^ k * (A ^ (r - 1)) ^ j) ^ ℓ
      = if k % r = j % r then (r : R) else 0 := by
  have hr0 : 0 < r := h.one_le
  rw [h.pow_mod k, h.inv_pow_mod j]
  have hinv := h.inv_pow_mul_pow (j % r)
  split_ifs with hkj
  · rw [hkj, mul_comm, hinv]
    simp
  · have hfac : A ^ (k % r) * (A ^ (r - 1)) ^ (j % r) - 1
        = (A ^ (r - 1)) ^ (j % r) * (A ^ (k % r) - A ^ (j % r)) := by
      linear_combination hinv
    have hu : IsUnit (A ^ (k % r) * (A ^ (r - 1)) ^ (j % r) - 1) := by
      rw [hfac]
      exact (IsUnit.of_mul_eq_one _ hinv).mul
        (h.isUnit_sub _ _ (Nat.mod_lt _ hr0) (Nat.mod_lt _ hr0) hkj)
    have e1 : ∀ x : R, x ^ r = 1 → ∀ n : ℕ, (x ^ n) ^ r = 1 := fun x hx n => by
      rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]
    have hω : (A ^ (k % r) * (A ^ (r - 1)) ^ (j % r)) ^ r = 1 := by
      rw [mul_pow, e1 A h.pow_eq_one, e1 _ h.inv_pow_r, one_mul]
    have hgs := geom_sum_mul (A ^ (k % r) * (A ^ (r - 1)) ^ (j % r)) r
    rw [hω, sub_self] at hgs
    exact hu.mul_left_eq_zero.mp hgs

/-- The character idempotent `π_j = (1/r) Σ_{ℓ<r} A^{−jℓ} σ_A^ℓ` on `R[X]`, with
    `1/r = Ring.inverse r` and `A^{−1} = A^{r−1}`. -/
noncomputable def pi (A : R) (r j : ℕ) (p : R[X]) : R[X] :=
  C (Ring.inverse (r : R)) *
    ∑ ℓ ∈ range r, C ((A ^ (r - 1)) ^ (j * ℓ)) * GaloisCommute.sigma (A ^ ℓ) p

theorem pi_coeff_geom (A : R) (r j : ℕ) (p : R[X]) (k : ℕ) :
    (pi A r j p).coeff k
      = Ring.inverse (r : R) * (∑ ℓ ∈ range r, (A ^ k * (A ^ (r - 1)) ^ j) ^ ℓ) * p.coeff k := by
  unfold pi
  rw [coeff_C_mul, finsetSum_coeff, mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [coeff_C_mul, GaloisCommute.sigma_coeff]
  generalize A ^ (r - 1) = B
  ring

/-- `π_j` keeps exactly the monomials of degree `≡ j (mod r)`. -/
theorem pi_coeff (h : PrimRoot A r) (j : ℕ) (p : R[X]) (k : ℕ) :
    (pi A r j p).coeff k = if k % r = j % r then p.coeff k else 0 := by
  rw [pi_coeff_geom, h.geom_sum]
  split_ifs with hkj
  · rw [Ring.inverse_mul_cancel _ h.isUnit_natCast, one_mul]
  · rw [mul_zero, zero_mul]

/-- `σ_A ∘ π_j = A^j · π_j`. -/
theorem sigma_pi (h : PrimRoot A r) (j : ℕ) (p : R[X]) :
    GaloisCommute.sigma A (pi A r j p) = C (A ^ j) * pi A r j p := by
  ext k
  rw [GaloisCommute.sigma_coeff, coeff_C_mul, pi_coeff h]
  split_ifs with hkj
  · rw [h.pow_mod k, hkj, ← h.pow_mod j]
  · rw [mul_zero, mul_zero]

/-- `Σ_{j<r} π_j = id`. -/
theorem sum_pi (h : PrimRoot A r) (p : R[X]) : ∑ j ∈ range r, pi A r j p = p := by
  ext k
  rw [finsetSum_coeff]
  simp only [pi_coeff h]
  have hcongr : ∀ j ∈ range r, (if k % r = j % r then p.coeff k else 0)
      = if k % r = j then p.coeff k else 0 := by
    intro j hj
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq,
    if_pos (Finset.mem_range.mpr (Nat.mod_lt _ h.one_le))]

/-- `π_j ∘ π_{j'} = [j = j'] π_j` for `j, j' < r`. -/
theorem pi_pi (h : PrimRoot A r) {j j' : ℕ} (hj : j < r) (hj' : j' < r) (p : R[X]) :
    pi A r j (pi A r j' p) = if j = j' then pi A r j p else 0 := by
  by_cases hjj : j = j'
  · subst hjj
    rw [if_pos rfl]
    ext k
    rw [pi_coeff h, pi_coeff h]
    by_cases hk : k % r = j % r <;> simp [hk]
  · rw [if_neg hjj]
    ext k
    rw [pi_coeff h, pi_coeff h, coeff_zero]
    by_cases h1 : k % r = j % r
    · have h2 : ¬ k % r = j' % r := by
        intro h2
        apply hjj
        have h3 := h1.symm.trans h2
        rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h3
      rw [if_pos h1, if_neg h2]
    · rw [if_neg h1]

/-- `π_j X^k = X^k` if `k ≡ j (mod r)`, else `0`. -/
theorem pi_X_pow (h : PrimRoot A r) (j k : ℕ) :
    pi A r j ((X : R[X]) ^ k) = if k % r = j % r then X ^ k else 0 := by
  ext n
  rw [pi_coeff h, coeff_X_pow]
  by_cases hn : n = k
  · subst hn
    by_cases hm : n % r = j % r <;> simp [hm]
  · by_cases hm : k % r = j % r <;> simp [hm, hn, coeff_X_pow]

/-- The scalar rotation is `R`-linear on `R[X]`. -/
theorem sigma_smul (A c : R) (p : R[X]) :
    GaloisCommute.sigma A (c • p) = c • GaloisCommute.sigma A p := by
  ext k
  rw [GaloisCommute.sigma_coeff, coeff_smul, coeff_smul, GaloisCommute.sigma_coeff,
    smul_eq_mul, smul_eq_mul]
  ring

end Ring

/-! ## 2. The quotient `V = R[X]/(G_S)` and its isotypic components -/
section Quotient
variable {R : Type*} [CommRing R] [DecidableEq R] {A : R} {S : Finset R}

/-- The descended rotation as an `R`-linear endomorphism of `V = R[X]/(G_S)`. -/
noncomputable def sigmaL (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) :
    AdjoinRoot (GaloisCommute.G S) →ₗ[R] AdjoinRoot (GaloisCommute.G S) where
  toFun := QuotCommute.sigmaV hA hS
  map_add' x y := map_add _ x y
  map_smul' c v := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective v
    simp only [RingHom.id_apply, AdjoinRoot.smul_mk, QuotCommute.sigmaV_mk, sigma_smul]

theorem sigmaL_mk (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (p : R[X]) :
    sigmaL hA hS (AdjoinRoot.mk (GaloisCommute.G S) p) =
      AdjoinRoot.mk (GaloisCommute.G S) (GaloisCommute.sigma A p) := rfl

theorem sigmaL_pow_mk (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (ℓ : ℕ) (p : R[X]) :
    (sigmaL hA hS ^ ℓ) (AdjoinRoot.mk (GaloisCommute.G S) p) =
      AdjoinRoot.mk (GaloisCommute.G S) (GaloisCommute.sigma (A ^ ℓ) p) := by
  induction ℓ generalizing p with
  | zero => simp [GaloisCommute.sigma_one]
  | succ ℓ ih =>
      have hstep : (sigmaL hA hS ^ (ℓ + 1)) (AdjoinRoot.mk (GaloisCommute.G S) p)
          = (sigmaL hA hS ^ ℓ) (sigmaL hA hS (AdjoinRoot.mk (GaloisCommute.G S) p)) := by
        rw [pow_succ, Module.End.mul_apply]
      rw [hstep, sigmaL_mk, ih, GaloisCommute.sigma_sigma, ← pow_succ]

/-- The descended character idempotent `π_j : V → V`. -/
noncomputable def piQ (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (r j : ℕ) :
    AdjoinRoot (GaloisCommute.G S) →ₗ[R] AdjoinRoot (GaloisCommute.G S) :=
  Ring.inverse (r : R) • ∑ ℓ ∈ range r, ((A ^ (r - 1)) ^ (j * ℓ)) • (sigmaL hA hS ^ ℓ)

theorem piQ_mk (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (r j : ℕ) (p : R[X]) :
    piQ hA hS r j (AdjoinRoot.mk (GaloisCommute.G S) p) =
      AdjoinRoot.mk (GaloisCommute.G S) (pi A r j p) := by
  have hpi : pi A r j p = C (Ring.inverse (r : R)) *
      ∑ ℓ ∈ range r, C ((A ^ (r - 1)) ^ (j * ℓ)) * GaloisCommute.sigma (A ^ ℓ) p := rfl
  have hpiQ : piQ hA hS r j = Ring.inverse (r : R) •
      ∑ ℓ ∈ range r, ((A ^ (r - 1)) ^ (j * ℓ)) • (sigmaL hA hS ^ ℓ) := rfl
  rw [hpi, ← smul_eq_C_mul, ← AdjoinRoot.smul_mk, map_sum, hpiQ, LinearMap.smul_apply,
    LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [LinearMap.smul_apply, sigmaL_pow_mk, ← smul_eq_C_mul, ← AdjoinRoot.smul_mk]

variable {r : ℕ}

/-- `Σ_{j<r} π_j = id` on `V`. -/
theorem sum_piQ (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (h : PrimRoot A r) :
    ∑ j ∈ range r, piQ hA hS r j = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [LinearMap.sum_apply]
  simp only [piQ_mk, LinearMap.id_coe, id_eq]
  rw [← map_sum, sum_pi h]

/-- `π_j ∘ π_{j'} = [j = j'] π_j` on `V`. -/
theorem piQ_piQ (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (h : PrimRoot A r)
    {j j' : ℕ} (hj : j < r) (hj' : j' < r) (v : AdjoinRoot (GaloisCommute.G S)) :
    piQ hA hS r j (piQ hA hS r j' v) = if j = j' then piQ hA hS r j v else 0 := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [piQ_mk, piQ_mk, piQ_mk, pi_pi h hj hj']
  split_ifs with hjj
  · rfl
  · exact map_zero _

/-- The isotypic component `V_j = π_j(V)`, an `R`-submodule of `V = R[X]/(G_S)`. -/
noncomputable def Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (r j : ℕ) :
    Submodule R (AdjoinRoot (GaloisCommute.G S)) := LinearMap.range (piQ hA hS r j)

/-- `V_j` is the fixed set of `π_j`. -/
theorem mem_Vcomp_iff (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (h : PrimRoot A r)
    {j : ℕ} (hj : j < r) (v : AdjoinRoot (GaloisCommute.G S)) :
    v ∈ Vcomp hA hS r j ↔ piQ hA hS r j v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [piQ_piQ hA hS h hj hj, if_pos rfl]
  · intro hv
    exact ⟨v, hv⟩

theorem sigmaL_apply_of_mem_Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S)
    (h : PrimRoot A r) (j : ℕ) {v : AdjoinRoot (GaloisCommute.G S)}
    (hv : v ∈ Vcomp hA hS r j) : sigmaL hA hS v = (A ^ j) • v := by
  obtain ⟨w, rfl⟩ := hv
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective w
  rw [piQ_mk, sigmaL_mk, sigma_pi h, ← smul_eq_C_mul, ← AdjoinRoot.smul_mk]

theorem piQ_apply_sum (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (r j : ℕ)
    (v : AdjoinRoot (GaloisCommute.G S)) :
    piQ hA hS r j v = ∑ ℓ ∈ range r,
      (Ring.inverse (r : R) * (A ^ (r - 1)) ^ (j * ℓ)) • (sigmaL hA hS ^ ℓ) v := by
  show (Ring.inverse (r : R) • ∑ ℓ ∈ range r,
    ((A ^ (r - 1)) ^ (j * ℓ)) • (sigmaL hA hS ^ ℓ)) v = _
  rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by rw [LinearMap.smul_apply, smul_smul]

theorem piQ_eq_self_of_sigmaL_eq (hA : IsUnit A) (hS : S.image (fun a => A * a) = S)
    (h : PrimRoot A r) (j : ℕ) {v : AdjoinRoot (GaloisCommute.G S)}
    (hv : sigmaL hA hS v = (A ^ j) • v) : piQ hA hS r j v = v := by
  have hpow : ∀ ℓ : ℕ, (sigmaL hA hS ^ ℓ) v = ((A ^ j) ^ ℓ) • v := by
    intro ℓ
    induction ℓ with
    | zero => simp
    | succ ℓ ih =>
        have hstep : (sigmaL hA hS ^ (ℓ + 1)) v = (sigmaL hA hS ^ ℓ) (sigmaL hA hS v) := by
          rw [pow_succ, Module.End.mul_apply]
        rw [hstep, hv, map_smul, ih, smul_smul, ← pow_succ']
  have hterm : ∀ ℓ ∈ range r,
      (Ring.inverse (r : R) * (A ^ (r - 1)) ^ (j * ℓ)) • (sigmaL hA hS ^ ℓ) v
        = Ring.inverse (r : R) • v := by
    intro ℓ _
    have hone : (A ^ (r - 1)) ^ (j * ℓ) * (A ^ j) ^ ℓ = 1 := by
      rw [← pow_mul A j ℓ]
      exact h.inv_pow_mul_pow _
    rw [hpow ℓ, smul_smul, mul_assoc, hone, mul_one]
  rw [piQ_apply_sum, Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm,
    Ring.inverse_mul_cancel _ h.isUnit_natCast, one_smul]

/-- **`V_j` is the `A^j`-eigenspace of `σ_A`.** -/
theorem mem_Vcomp_iff_eigen (hA : IsUnit A) (hS : S.image (fun a => A * a) = S)
    (h : PrimRoot A r) (j : ℕ) (v : AdjoinRoot (GaloisCommute.G S)) :
    v ∈ Vcomp hA hS r j ↔ sigmaL hA hS v = (A ^ j) • v := by
  constructor
  · exact sigmaL_apply_of_mem_Vcomp hA hS h j
  · intro hv
    exact ⟨v, piQ_eq_self_of_sigmaL_eq hA hS h j hv⟩

/-- **`X^k ∈ V_{k mod r}`.** -/
theorem root_pow_mem_Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S)
    (h : PrimRoot A r) (k : ℕ) :
    (AdjoinRoot.root (GaloisCommute.G S)) ^ k ∈ Vcomp hA hS r (k % r) := by
  refine ⟨AdjoinRoot.mk (GaloisCommute.G S) (X ^ k), ?_⟩
  have hmm : k % r = k % r % r := (Nat.mod_mod_of_dvd k dvd_rfl).symm
  rw [piQ_mk, pi_X_pow h, if_pos hmm, map_pow, AdjoinRoot.mk_X]

theorem iSup_Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (h : PrimRoot A r) :
    (⨆ j : Fin r, Vcomp hA hS r (j : ℕ)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : ∑ j : Fin r, piQ hA hS r (j : ℕ) v = v := by
    rw [Fin.sum_univ_eq_sum_range (fun j => piQ hA hS r j v) r, ← LinearMap.sum_apply,
      sum_piQ hA hS h, LinearMap.id_coe, id_eq]
  rw [← hv]
  refine Submodule.sum_mem _ fun j _ => ?_
  exact Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ v)

theorem iSupIndep_Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S)
    (h : PrimRoot A r) : iSupIndep (fun j : Fin r => Vcomp hA hS r (j : ℕ)) := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hxi hxsup
  have hker : (⨆ (j : Fin r) (_ : j ≠ i), Vcomp hA hS r (j : ℕ))
      ≤ LinearMap.ker (piQ hA hS r (i : ℕ)) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    rintro y ⟨z, rfl⟩
    have hij : (i : ℕ) ≠ (j : ℕ) := fun h' => hj (Fin.ext h'.symm)
    simp only [LinearMap.mem_ker]
    rw [piQ_piQ hA hS h i.isLt j.isLt, if_neg hij]
  have h1 : piQ hA hS r (i : ℕ) x = 0 := hker hxsup
  have h2 : piQ hA hS r (i : ℕ) x = x := (mem_Vcomp_iff hA hS h i.isLt x).mp hxi
  rw [← h2, h1]

/-- **`V = ⊕_{j<r} V_j`** as an internal direct sum of `R`-submodules of `V = R[X]/(G_S)`,
    over a commutative ring `R`. -/
theorem isInternal_Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S)
    (h : PrimRoot A r) : DirectSum.IsInternal (fun j : Fin r => Vcomp hA hS r (j : ℕ)) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_Vcomp hA hS h) (iSup_Vcomp hA hS h)

/-! ## 3. Monomial basis and rank -/

theorem piQ_root_pow (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (h : PrimRoot A r)
    (j k : ℕ) :
    piQ hA hS r j ((AdjoinRoot.root (GaloisCommute.G S)) ^ k)
      = if k % r = j % r then (AdjoinRoot.root (GaloisCommute.G S)) ^ k else 0 := by
  have hroot : (AdjoinRoot.root (GaloisCommute.G S)) ^ k
      = AdjoinRoot.mk (GaloisCommute.G S) (X ^ k) := by
    rw [map_pow, AdjoinRoot.mk_X]
  rw [hroot, piQ_mk, pi_X_pow h]
  split_ifs with hk
  · rfl
  · exact map_zero _

/-- **`V_j` is the span of the monomials `X^k`, `k < |S|`, `k ≡ j (mod r)`.** -/
theorem Vcomp_eq_span (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (h : PrimRoot A r)
    {j : ℕ} (hj : j < r) :
    Vcomp hA hS r j = Submodule.span R
      ((AdjoinRoot.powerBasis' (QuotCommute.monic_G S)).basis ''
        {i : Fin (GaloisCommute.G S).natDegree | (i : ℕ) % r = j}) := by
  have hbas : ∀ i : Fin (GaloisCommute.G S).natDegree,
      (AdjoinRoot.powerBasis' (QuotCommute.monic_G S)).basis i
        = (AdjoinRoot.root (GaloisCommute.G S)) ^ (i : ℕ) := fun i => by
    rw [(AdjoinRoot.powerBasis' (QuotCommute.monic_G S)).basis_eq_pow i,
      AdjoinRoot.powerBasis'_gen]
  have hjj : j % r = j := Nat.mod_eq_of_lt hj
  have hmap : Vcomp hA hS r j = Submodule.span R
      ((piQ hA hS r j) '' Set.range (AdjoinRoot.powerBasis' (QuotCommute.monic_G S)).basis) := by
    show LinearMap.range (piQ hA hS r j) = _
    rw [LinearMap.range_eq_map,
      ← (AdjoinRoot.powerBasis' (QuotCommute.monic_G S)).basis.span_eq, Submodule.map_span]
  rw [hmap]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro y ⟨x, ⟨i, rfl⟩, rfl⟩
    rw [hbas i, piQ_root_pow hA hS h]
    by_cases hi : (i : ℕ) % r = j % r
    · rw [if_pos hi]
      exact Submodule.subset_span ⟨i, by rw [← hjj]; exact hi, hbas i⟩
    · rw [if_neg hi]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro y ⟨i, hi, rfl⟩
    refine Submodule.subset_span
      ⟨(AdjoinRoot.powerBasis' (QuotCommute.monic_G S)).basis i, ⟨i, rfl⟩, ?_⟩
    rw [hbas i, piQ_root_pow hA hS h, if_pos (by rw [hjj]; exact hi)]

/-- A basis of the span of a subfamily of a basis. -/
noncomputable def basisSpanImage {M : Type*} [AddCommGroup M] [Module R M] {ι : Type*}
    (b : Module.Basis ι R M) (q : ι → Prop) :
    Module.Basis {i // q i} R (Submodule.span R (b '' {i | q i})) := by
  have hrange : Set.range (fun i : {i // q i} => b (i : ι)) = b '' {i | q i} := by
    rw [show (fun i : {i // q i} => b (i : ι)) = b ∘ Subtype.val from rfl,
      Set.range_comp, Subtype.range_coe_subtype]
  have hli : LinearIndependent R (fun i : {i // q i} => b (i : ι)) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [← hrange]
  exact Module.Basis.span hli

omit [DecidableEq R] in
/-- The span of a subfamily of a finite basis is free of rank the size of the subfamily. -/
theorem finrank_span_basis_image [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι R M) (q : ι → Prop) [DecidablePred q] :
    Module.finrank R (Submodule.span R (b '' {i | q i})) = (Finset.univ.filter q).card := by
  rw [Module.finrank_eq_card_basis (basisSpanImage b q), Fintype.card_subtype]

/-- **`V_j` is a free `R`-module.** -/
theorem free_Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (h : PrimRoot A r)
    {j : ℕ} (hj : j < r) : Module.Free R (Vcomp hA hS r j) := by
  rw [Vcomp_eq_span hA hS h hj]
  exact Module.Free.of_basis
    (basisSpanImage (AdjoinRoot.powerBasis' (QuotCommute.monic_G S)).basis _)

/-- **`rank_R V_j = ⌈(|S| − j)/r⌉`**, written `(|S| + r − 1 − j)/r` in natural-number
    division. -/
theorem finrank_Vcomp [Nontrivial R] (hA : IsUnit A) (hS : S.image (fun a => A * a) = S)
    (h : PrimRoot A r) {j : ℕ} (hj : j < r) :
    Module.finrank R (Vcomp hA hS r j) = (S.card + r - 1 - j) / r := by
  have h1 : Module.finrank R (Vcomp hA hS r j)
      = (Finset.univ.filter
          (fun i : Fin (GaloisCommute.G S).natDegree => (i : ℕ) % r = j)).card := by
    rw [Vcomp_eq_span hA hS h hj]
    exact finrank_span_basis_image (AdjoinRoot.powerBasis' (QuotCommute.monic_G S)).basis
      (fun i : Fin (GaloisCommute.G S).natDegree => (i : ℕ) % r = j)
  have hcard : (Finset.univ.filter
        (fun i : Fin (GaloisCommute.G S).natDegree => (i : ℕ) % r = j)).card
      = ((Finset.range (GaloisCommute.G S).natDegree).filter (fun k => k % r = j)).card := by
    rw [Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_eq_sum_range (fun k => if k % r = j then 1 else 0)
        (GaloisCommute.G S).natDegree]
  have hcount : ∀ N : ℕ, ((range N).filter (fun k => k % r = j)).card = (N + r - 1 - j) / r := by
    intro N
    have hr : 0 < r := h.one_le
    have hkey : ∀ i : ℕ, r * i + j < N ↔ i < (N + r - 1 - j) / r := by
      intro i
      rcases Nat.lt_or_ge N (j + 1) with hN | hN
      · have hlt : N + r - 1 - j < r := by omega
        rw [Nat.div_eq_of_lt hlt]
        constructor
        · intro h'; omega
        · intro h'; omega
      · have h1 : i < (N + r - 1 - j) / r ↔ i + 1 ≤ (N + r - 1 - j) / r := by omega
        rw [h1, Nat.le_div_iff_mul_le hr]
        have h2 : (i + 1) * r = r * i + r := by ring
        rw [h2]
        omega
    have hset : (range N).filter (fun k => k % r = j)
        = (range ((N + r - 1 - j) / r)).image (fun i => r * i + j) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hk, hmod⟩
        have hdm : r * (k / r) + j = k := by
          rw [← hmod]; exact Nat.div_add_mod k r
        exact ⟨k / r, (hkey (k / r)).mp (by omega), hdm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(hkey i).mpr hi, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hr
      (by omega)), Finset.card_range]
  rw [h1, hcard, hcount, QuotCommute.natDegree_G]

end Quotient

/-! ## 4. Frobenius stability -/
section Frobenius
variable {R : Type*} [CommRing R] {S : Finset R}

/-- The coefficientwise action on `V` is `φ`-semilinear. -/
theorem frobV_smul (φ : R →+* R) (hφS : ∀ a ∈ S, φ a = a) (c : R)
    (v : AdjoinRoot (GaloisCommute.G S)) :
    QuotCommute.frobV φ hφS (c • v) = φ c • QuotCommute.frobV φ hφS v := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [AdjoinRoot.smul_mk, QuotCommute.frobV_mk, QuotCommute.frobV_mk, AdjoinRoot.smul_mk,
    smul_eq_C_mul, Polynomial.map_mul, map_C, smul_eq_C_mul]

/-- A ring endomorphism fixes `1/r`. -/
theorem map_inverse_natCast (φ : R →+* R) (r : ℕ) (hr : IsUnit (r : R)) :
    φ (Ring.inverse (r : R)) = Ring.inverse (r : R) := by
  have h1 : Ring.inverse (r : R) * (r : R) = 1 := Ring.inverse_mul_cancel _ hr
  have h2 : φ (Ring.inverse (r : R)) * (r : R) = 1 := by
    have h3 := congrArg φ h1
    rwa [map_mul, map_natCast, map_one] at h3
  calc φ (Ring.inverse (r : R))
      = φ (Ring.inverse (r : R)) * ((r : R) * Ring.inverse (r : R)) := by
        rw [mul_comm (r : R), h1, mul_one]
    _ = Ring.inverse (r : R) := by rw [← mul_assoc, h2, one_mul]

variable [DecidableEq R] {A : R} {r : ℕ}

theorem frobV_sigmaL (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (φ : R →+* R)
    (hφS : ∀ a ∈ S, φ a = a) (hφA : φ A = A) (w : AdjoinRoot (GaloisCommute.G S)) :
    QuotCommute.frobV φ hφS (sigmaL hA hS w) = sigmaL hA hS (QuotCommute.frobV φ hφS w) :=
  QuotCommute.frobV_sigmaV hA hS φ hφS hφA w

theorem frobV_sigmaL_pow (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (φ : R →+* R)
    (hφS : ∀ a ∈ S, φ a = a) (hφA : φ A = A) (ℓ : ℕ) (w : AdjoinRoot (GaloisCommute.G S)) :
    QuotCommute.frobV φ hφS ((sigmaL hA hS ^ ℓ) w)
      = (sigmaL hA hS ^ ℓ) (QuotCommute.frobV φ hφS w) := by
  induction ℓ generalizing w with
  | zero => simp
  | succ ℓ ih =>
      rw [pow_succ, Module.End.mul_apply, ih, frobV_sigmaL hA hS φ hφS hφA,
        Module.End.mul_apply]

/-- **The coefficientwise action commutes with every character idempotent `π_j`.** -/
theorem frobV_piQ (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (h : PrimRoot A r)
    (φ : R →+* R) (hφS : ∀ a ∈ S, φ a = a) (hφA : φ A = A) (j : ℕ)
    (v : AdjoinRoot (GaloisCommute.G S)) :
    QuotCommute.frobV φ hφS (piQ hA hS r j v) = piQ hA hS r j (QuotCommute.frobV φ hφS v) := by
  rw [piQ_apply_sum, piQ_apply_sum, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [frobV_smul, frobV_sigmaL_pow hA hS φ hφS hφA, map_mul,
    map_inverse_natCast φ r h.isUnit_natCast, map_pow, map_pow, hφA]

/-- **Every `V_j` is `Frob`-stable**: `Frob(V_j) ⊆ V_j`. -/
theorem frobV_mem_Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (h : PrimRoot A r)
    (φ : R →+* R) (hφS : ∀ a ∈ S, φ a = a) (hφA : φ A = A) (j : ℕ)
    {v : AdjoinRoot (GaloisCommute.G S)} (hv : v ∈ Vcomp hA hS r j) :
    QuotCommute.frobV φ hφS v ∈ Vcomp hA hS r j := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨QuotCommute.frobV φ hφS w, (frobV_piQ hA hS h φ hφS hφA j w).symm⟩

/-- **`Frob(V_j) = V_j`** for a ring automorphism `φ` fixing `A` and `S`. -/
theorem frobE_image_Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S)
    (h : PrimRoot A r) (φ : R ≃+* R) (hφS : ∀ a ∈ S, φ a = a) (hφA : φ A = A) (j : ℕ) :
    (QuotCommute.frobE φ hφS) '' (Vcomp hA hS r j : Set (AdjoinRoot (GaloisCommute.G S)))
      = (Vcomp hA hS r j : Set (AdjoinRoot (GaloisCommute.G S))) := by
  have hsymmS : ∀ a ∈ S, (φ.symm : R →+* R) a = a := fun a ha => by
    have h' := congrArg φ.symm (hφS a ha)
    rw [RingEquiv.symm_apply_apply] at h'
    exact h'.symm
  have hsymmA : (φ.symm : R →+* R) A = A := by
    have h' := congrArg φ.symm hφA
    rw [RingEquiv.symm_apply_apply] at h'
    exact h'.symm
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact frobV_mem_Vcomp hA hS h (φ : R →+* R) hφS hφA j hv
  · intro hx
    refine ⟨QuotCommute.frobV (φ.symm : R →+* R) hsymmS x,
      frobV_mem_Vcomp hA hS h (φ.symm : R →+* R) hsymmS hsymmA j hx, ?_⟩
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [QuotCommute.frobV_mk, QuotCommute.frobE_apply, QuotCommute.frobV_mk]
    congr 1
    ext k
    simp [coeff_map]

end Frobenius

/-! ## 5. The Galois ring `GR(p^e, d)` -/
section GaloisRingInstance
open GaloisRing
variable (p : ℕ) [hp : Fact p.Prime] (e d : ℕ)

/-- In `GR(p^e, d)`, `e ≥ 1`, the units are exactly the elements outside the ideal `(p)`:
    `(p)` is nilpotent and the residue ring is the field `F_{p^d}`. -/
theorem isUnit_iff_not_mem_J (he : e ≠ 0) (x : GR p e d) : IsUnit x ↔ x ∉ J p e d := by
  have hnil : IsNilpotent (J p e d) := ⟨e, J_pow p e d⟩
  constructor
  · intro hu hx
    have h0 : Ideal.Quotient.mk (J p e d) x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hu' : IsUnit (residueEquiv p e d he (Ideal.Quotient.mk (J p e d) x)) :=
      (hu.map (Ideal.Quotient.mk (J p e d))).map (residueEquiv p e d he)
    rw [h0, map_zero] at hu'
    exact not_isUnit_zero hu'
  · intro hx
    rw [← IsNilpotent.isUnit_quotient_mk_iff hnil]
    have hne : residueEquiv p e d he (Ideal.Quotient.mk (J p e d) x) ≠ 0 := by
      intro h0
      apply hx
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact (residueEquiv p e d he).injective (by rw [h0, map_zero])
    have hu := (isUnit_iff_ne_zero.mpr hne).map (residueEquiv p e d he).symm
    rwa [RingEquiv.symm_apply_apply] at hu

/-- `p ∤ r` makes `r` a unit of `GR(p^e, d)`. -/
theorem isUnit_natCast_of_not_dvd (he : e ≠ 0) {r : ℕ} (hpr : ¬ p ∣ r) :
    IsUnit ((r : ℕ) : GR p e d) := by
  rw [isUnit_iff_not_mem_J p e d he]
  intro hx
  have h0 : Ideal.Quotient.mk (J p e d) ((r : ℕ) : GR p e d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have h1 := congrArg (residueEquiv p e d he) h0
  rw [map_natCast, map_natCast, map_zero] at h1
  exact hpr ((CharP.cast_eq_zero_iff (GaloisField p d) p r).mp h1)

/-- **The unit hypotheses hold in `GR(p^e, d)`.**  If `p ∤ r`, `A^r = 1` and `A` has exact
    order `r` modulo `p` (that is, `A^m ≢ 1 (mod p)` for `0 < m < r`), then `r` and all the
    differences `A^i − A^j`, `i ≠ j < r`, are units of `GR(p^e, d)`. -/
theorem primRoot_galoisRing (he : e ≠ 0) {A : GR p e d} {r : ℕ} (hr : 1 ≤ r)
    (hAr : A ^ r = 1) (hpr : ¬ p ∣ r)
    (hord : ∀ m, 0 < m → m < r → A ^ m - 1 ∉ J p e d) : PrimRoot A r :=
  PrimRoot.of_pow_sub_one hr hAr (isUnit_natCast_of_not_dvd p e d he hpr)
    (fun m hm hmr => (isUnit_iff_not_mem_J p e d he _).mpr (hord m hm hmr))

theorem nontrivial_GR (he : e ≠ 0) : Nontrivial (GR p e d) := by
  refine ⟨0, 1, fun h01 => ?_⟩
  have hu : IsUnit (1 : GR p e d) := isUnit_one
  rw [isUnit_iff_not_mem_J p e d he, ← h01] at hu
  exact hu (Ideal.zero_mem _)

variable [DecidableEq (GR p e d)]

/-- **Proposition "Bigraded decomposition" for `R = GR(p^e, d)`, every `e ≥ 1`.**
    Let `p ∤ r`, let `A ∈ R` be Frobenius-fixed with `A^r = 1` and of exact order `r` modulo
    `p`, and let `S` be a finite `A`-stable set of Frobenius-fixed points.  On
    `V = R[X]/(G_S)`, with `π_j = (1/r) Σ_ℓ A^{−jℓ} σ_A^ℓ` and `V_j = π_j(V)`:

    * `V = ⊕_{j<r} V_j` as an internal direct sum of `R`-submodules;
    * `V_j` is the `A^j`-eigenspace of `σ_A`;
    * `X^k ∈ V_{k mod r}`;
    * `V_j` is the span of the monomials `X^k`, `k < |S|`, `k ≡ j (mod r)`, a free
      `R`-module of rank `⌈(|S| − j)/r⌉`;
    * the coefficientwise Frobenius commutes with every `π_j` and `Frob(V_j) = V_j`. -/
theorem bigraded_galoisRing (he : e ≠ 0) {A : GR p e d} {S : Finset (GR p e d)} {r : ℕ}
    (hr : 1 ≤ r) (hAr : A ^ r = 1) (hpr : ¬ p ∣ r)
    (hord : ∀ m, 0 < m → m < r → A ^ m - 1 ∉ J p e d)
    (hA : IsUnit A) (hS : S.image (fun a => A * a) = S)
    (hφS : ∀ a ∈ S, frob p e d a = a) (hφA : frob p e d A = A) :
    DirectSum.IsInternal (fun j : Fin r => Vcomp hA hS r (j : ℕ)) ∧
    (∀ (j : ℕ) (v : AdjoinRoot (GaloisCommute.G S)),
      v ∈ Vcomp hA hS r j ↔ sigmaL hA hS v = (A ^ j) • v) ∧
    (∀ k : ℕ, (AdjoinRoot.root (GaloisCommute.G S)) ^ k ∈ Vcomp hA hS r (k % r)) ∧
    (∀ j, j < r → Vcomp hA hS r j = Submodule.span (GR p e d)
      ((AdjoinRoot.powerBasis' (QuotCommute.monic_G S)).basis ''
        {i : Fin (GaloisCommute.G S).natDegree | (i : ℕ) % r = j})) ∧
    (∀ j, j < r → Module.Free (GR p e d) (Vcomp hA hS r j) ∧
      Module.finrank (GR p e d) (Vcomp hA hS r j) = (S.card + r - 1 - j) / r) ∧
    (∀ (j : ℕ) (v : AdjoinRoot (GaloisCommute.G S)),
      QuotCommute.frobE (frob p e d) hφS (piQ hA hS r j v)
        = piQ hA hS r j (QuotCommute.frobE (frob p e d) hφS v)) ∧
    (∀ j : ℕ, (QuotCommute.frobE (frob p e d) hφS) ''
        (Vcomp hA hS r j : Set (AdjoinRoot (GaloisCommute.G S)))
      = (Vcomp hA hS r j : Set (AdjoinRoot (GaloisCommute.G S)))) := by
  have h : PrimRoot A r := primRoot_galoisRing p e d he hr hAr hpr hord
  haveI := nontrivial_GR p e d he
  exact ⟨isInternal_Vcomp hA hS h, mem_Vcomp_iff_eigen hA hS h, root_pow_mem_Vcomp hA hS h,
    fun j hj => Vcomp_eq_span hA hS h hj,
    fun j hj => ⟨free_Vcomp hA hS h hj, finrank_Vcomp hA hS h hj⟩,
    fun j v => frobV_piQ hA hS h (frob p e d : GR p e d →+* GR p e d) hφS hφA j v,
    fun j => frobE_image_Vcomp hA hS h (frob p e d) hφS hφA j⟩

end GaloisRingInstance

end RestBigraded
