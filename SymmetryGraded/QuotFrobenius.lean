/-
  QuotFrobenius.lean

  Proposition "Bigraded decomposition" (Appendix B.2) of
  "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping": the clause
  "every `V_j` is `Frob`-stable", with the CONCRETE coefficientwise Frobenius on
  `V = K[X]/(G_S)`, for a field `K` (the case `e = 1` of the paper, `K = F_{p^d}`).

  `Isotypic.Vcomp_stable_of_commute` proves the stability for an abstract additive
  endomorphism `F` of `V` under two hypotheses: `F` commutes with `σ_A`, and `F` commutes
  with multiplication by the coefficients `A^{-jℓ}/r` of the idempotent `π_j`.  Here the
  operator is `QuotCommute.frobV φ`, the descent to `V` of `Polynomial.map φ` for a ring
  endomorphism `φ` of `K` with `φ(A) = A` and `φ(a) = a` on the support, and both
  hypotheses are proved:

  * `frobV_smul`            the coefficientwise action is `φ`-semilinear on `V`;
  * `frobV_sigmaL`          it commutes with the descended rotation `Isotypic.sigmaL`;
  * `frobV_coeff_smul`      it commutes with multiplication by `A^{-jℓ}/r`;
  * `frobV_piQ`             it commutes with every idempotent `π_j`;
  * `frobV_mem_Vcomp`       `Frob(V_j) ⊆ V_j`;
  * `frobE_image_Vcomp`     for a field automorphism `φ`, `Frob(V_j) = V_j`;
  * `frobenius_mem_Vcomp`   the `p`-power Frobenius of a field of characteristic `p`:
                            for `A^p = A` and `a^p = a` on `S`, `Frob(V_j) ⊆ V_j`;
  * `frobenius_image_Vcomp` the same with equality, for a perfect field;
  * `frobenius_image_Vcomp_galoisField`
                            the instance `K = GaloisField p d = F_{p^d}`.

  The case `R = GR(p^e, d)` with `e > 1` is not covered: `Isotypic.lean` builds the
  decomposition of `V` over a field.
-/
import Mathlib
import SymmetryGraded.Isotypic
import SymmetryGraded.QuotCommute

namespace QuotFrobenius

open Polynomial Finset

section Semilinear
variable {K : Type*} [Field K] {S : Finset K}

/-- The coefficientwise action on `V` is `φ`-semilinear. -/
theorem frobV_smul (φ : K →+* K) (hφS : ∀ a ∈ S, φ a = a) (c : K)
    (v : AdjoinRoot (GaloisCommute.G S)) :
    QuotCommute.frobV φ hφS (c • v) = φ c • QuotCommute.frobV φ hφS v := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [AdjoinRoot.smul_mk, QuotCommute.frobV_mk, QuotCommute.frobV_mk, AdjoinRoot.smul_mk,
    smul_eq_C_mul, Polynomial.map_mul, map_C, smul_eq_C_mul]

/-- If `ψ ∘ φ = id` on `K`, the two coefficientwise actions are inverse on `V`. -/
theorem frobV_frobV_of_comp (φ ψ : K →+* K) (hφS : ∀ a ∈ S, φ a = a)
    (hψS : ∀ a ∈ S, ψ a = a) (h : ∀ x, ψ (φ x) = x) (v : AdjoinRoot (GaloisCommute.G S)) :
    QuotCommute.frobV ψ hψS (QuotCommute.frobV φ hφS v) = v := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [QuotCommute.frobV_mk, QuotCommute.frobV_mk]
  congr 1
  ext k
  rw [coeff_map, coeff_map, h]

end Semilinear

section Stability
variable {K : Type*} [Field K] [DecidableEq K] {A : K} {S : Finset K}

/-- First hypothesis of `Isotypic.Vcomp_stable_of_commute`: the coefficientwise action
    commutes with the descended rotation `σ_A` on `V`. -/
theorem frobV_sigmaL (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (φ : K →+* K)
    (hφS : ∀ a ∈ S, φ a = a) (hφA : φ A = A) (w : AdjoinRoot (GaloisCommute.G S)) :
    QuotCommute.frobV φ hφS (Isotypic.sigmaL hA hS w)
      = Isotypic.sigmaL hA hS (QuotCommute.frobV φ hφS w) := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective w
  rw [Isotypic.sigmaL_mk, QuotCommute.frobV_mk, QuotCommute.frobV_mk, Isotypic.sigmaL_mk,
    GaloisCommute.map_sigma φ hφA]

omit [DecidableEq K] in
/-- Second hypothesis of `Isotypic.Vcomp_stable_of_commute`: the coefficientwise action
    commutes with multiplication by the coefficients `A^{-jℓ}/r` of `π_j`, which `φ`
    fixes. -/
theorem frobV_coeff_smul (φ : K →+* K) (hφS : ∀ a ∈ S, φ a = a) (hφA : φ A = A)
    (r j ℓ : ℕ) (w : AdjoinRoot (GaloisCommute.G S)) :
    QuotCommute.frobV φ hφS (((r : K)⁻¹ * A⁻¹ ^ (j * ℓ)) • w)
      = ((r : K)⁻¹ * A⁻¹ ^ (j * ℓ)) • QuotCommute.frobV φ hφS w := by
  rw [frobV_smul, map_mul, map_inv₀, map_natCast, map_pow, map_inv₀, hφA]

/-- The coefficientwise action commutes with every character idempotent `π_j` of `V`. -/
theorem frobV_piQ (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (φ : K →+* K)
    (hφS : ∀ a ∈ S, φ a = a) (hφA : φ A = A) (r j : ℕ)
    (v : AdjoinRoot (GaloisCommute.G S)) :
    QuotCommute.frobV φ hφS (Isotypic.piQ hA hS r j v)
      = Isotypic.piQ hA hS r j (QuotCommute.frobV φ hφS v) :=
  Isotypic.map_piQ_of_commute hA hS (QuotCommute.frobV φ hφS).toAddMonoidHom
    (fun w => frobV_sigmaL hA hS φ hφS hφA w)
    (fun ℓ w => frobV_coeff_smul φ hφS hφA r j ℓ w) v

/-- **Proposition "Bigraded decomposition", Frobenius stability, `e = 1`.**  For a ring
    endomorphism `φ` of the field `K` fixing the radix `A` and the support `S` pointwise,
    the coefficientwise action of `φ` on `V = K[X]/(G_S)` maps every isotypic component
    `V_j` into itself. -/
theorem frobV_mem_Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (φ : K →+* K)
    (hφS : ∀ a ∈ S, φ a = a) (hφA : φ A = A) (r j : ℕ)
    {v : AdjoinRoot (GaloisCommute.G S)} (hv : v ∈ Isotypic.Vcomp hA hS r j) :
    QuotCommute.frobV φ hφS v ∈ Isotypic.Vcomp hA hS r j :=
  Isotypic.Vcomp_stable_of_commute hA hS (QuotCommute.frobV φ hφS).toAddMonoidHom
    (fun w => frobV_sigmaL hA hS φ hφS hφA w)
    (fun ℓ w => frobV_coeff_smul φ hφS hφA r j ℓ w) hv

/-- **Proposition "Bigraded decomposition", `Frob(V_j) = V_j`, `e = 1`.**  For a field
    automorphism `φ` fixing `A` and `S`, the coefficientwise action is a ring automorphism of
    `V` (`QuotCommute.frobE`) and maps every `V_j` onto itself. -/
theorem frobE_image_Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (φ : K ≃+* K)
    (hφS : ∀ a ∈ S, φ a = a) (hφA : φ A = A) (r j : ℕ) :
    (QuotCommute.frobE φ hφS) '' (Isotypic.Vcomp hA hS r j : Set (AdjoinRoot (GaloisCommute.G S)))
      = (Isotypic.Vcomp hA hS r j : Set (AdjoinRoot (GaloisCommute.G S))) := by
  have hsymmS : ∀ a ∈ S, (φ.symm : K →+* K) a = a := fun a ha => by
    have h := congrArg φ.symm (hφS a ha)
    rw [RingEquiv.symm_apply_apply] at h
    exact h.symm
  have hsymmA : (φ.symm : K →+* K) A = A := by
    have h := congrArg φ.symm hφA
    rw [RingEquiv.symm_apply_apply] at h
    exact h.symm
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact frobV_mem_Vcomp hA hS (φ : K →+* K) hφS hφA r j hv
  · intro hx
    refine ⟨QuotCommute.frobV (φ.symm : K →+* K) hsymmS x,
      frobV_mem_Vcomp hA hS (φ.symm : K →+* K) hsymmS hsymmA r j hx, ?_⟩
    exact frobV_frobV_of_comp (φ.symm : K →+* K) (φ : K →+* K) hsymmS hφS
      (fun y => φ.apply_symm_apply y) x

end Stability

/-! ## The `p`-power Frobenius -/
section Frobenius
variable {K : Type*} [Field K] [DecidableEq K] {A : K} {S : Finset K}
variable (p : ℕ) [ExpChar K p]

/-- **Proposition "Bigraded decomposition", Frobenius stability, with the Frobenius
    `x ↦ x^p`.**  Let `K` be a field of characteristic `p`, `A^p = A` and `a^p = a` for
    every support point (that is, `A` and `S` lie in the prime field).  The coefficientwise
    Frobenius `Σ c_k X^k ↦ Σ c_k^p X^k` descends to `V = K[X]/(G_S)` and maps every `V_j`
    into itself. -/
theorem frobenius_mem_Vcomp (hA : IsUnit A) (hS : S.image (fun a => A * a) = S)
    (hSp : ∀ a ∈ S, a ^ p = a) (hAp : A ^ p = A) (r j : ℕ)
    {v : AdjoinRoot (GaloisCommute.G S)} (hv : v ∈ Isotypic.Vcomp hA hS r j) :
    QuotCommute.frobV (frobenius K p) hSp v ∈ Isotypic.Vcomp hA hS r j :=
  frobV_mem_Vcomp hA hS (frobenius K p) hSp hAp r j hv

omit [DecidableEq K] in
/-- The descended Frobenius acts on a class by raising the coefficients of a
    representative to the `p`-th power. -/
theorem frobenius_mk_coeff (hSp : ∀ a ∈ S, a ^ p = a) (q : K[X]) :
    QuotCommute.frobV (frobenius K p) hSp (AdjoinRoot.mk (GaloisCommute.G S) q)
      = AdjoinRoot.mk (GaloisCommute.G S) (q.map (frobenius K p)) ∧
    ∀ k, (q.map (frobenius K p)).coeff k = q.coeff k ^ p :=
  ⟨rfl, fun k => by rw [coeff_map, frobenius_def]⟩

/-- **Proposition "Bigraded decomposition", `Frob(V_j) = V_j`, with the Frobenius
    `x ↦ x^p` of a perfect field of characteristic `p`.** -/
theorem frobenius_image_Vcomp [PerfectRing K p] (hA : IsUnit A)
    (hS : S.image (fun a => A * a) = S) (hSp : ∀ a ∈ S, a ^ p = a) (hAp : A ^ p = A)
    (r j : ℕ) :
    (QuotCommute.frobE (frobeniusEquiv K p) hSp) ''
        (Isotypic.Vcomp hA hS r j : Set (AdjoinRoot (GaloisCommute.G S)))
      = (Isotypic.Vcomp hA hS r j : Set (AdjoinRoot (GaloisCommute.G S))) :=
  frobE_image_Vcomp hA hS (frobeniusEquiv K p) hSp hAp r j

end Frobenius

/-! ## The finite field `F_{p^d}` -/
section GaloisFieldInstance
variable (p : ℕ) [Fact p.Prime] (d : ℕ) [DecidableEq (GaloisField p d)]

/-- **Proposition "Bigraded decomposition", Frobenius stability, over `F_{p^d}`.**  For
    `K = GaloisField p d`, a radix `A` and an `A`-stable support `S` in the prime field
    (`A^p = A`, `a^p = a`), the coefficientwise Frobenius is a ring automorphism of
    `V = K[X]/(G_S)` commuting with every idempotent `π_j`, and `Frob(V_j) = V_j` for every
    `j`. -/
theorem frobenius_image_Vcomp_galoisField {A : GaloisField p d} {S : Finset (GaloisField p d)}
    (hA : IsUnit A) (hS : S.image (fun a => A * a) = S) (hSp : ∀ a ∈ S, a ^ p = a)
    (hAp : A ^ p = A) (r j : ℕ) :
    (∀ v, QuotCommute.frobE (frobeniusEquiv (GaloisField p d) p) hSp (Isotypic.piQ hA hS r j v)
        = Isotypic.piQ hA hS r j
            (QuotCommute.frobE (frobeniusEquiv (GaloisField p d) p) hSp v)) ∧
    (QuotCommute.frobE (frobeniusEquiv (GaloisField p d) p) hSp) ''
        (Isotypic.Vcomp hA hS r j : Set (AdjoinRoot (GaloisCommute.G S)))
      = (Isotypic.Vcomp hA hS r j : Set (AdjoinRoot (GaloisCommute.G S))) :=
  ⟨fun v => frobV_piQ hA hS (frobenius (GaloisField p d) p) hSp hAp r j v,
    frobenius_image_Vcomp p hA hS hSp hAp r j⟩

end GaloisFieldInstance

end QuotFrobenius
