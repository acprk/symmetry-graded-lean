/-
  QuotNormLift.lean

  Lemma "Norm criterion" (Appendix C.2), clause for `e > 1`, of
  "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping":
  "for `e > 1` and `F` squarefree, the `d` conjugate factors are pairwise coprime and
  Hensel's lemma lifts `C` to `R[Y]`", over the concrete Galois ring
  `R = GaloisRing.GR p e d = W(F_{p^d})/(p^e)`.

  `GaloisRing.eq_orbProd_of_lift` proves the lift with the pairwise coprimality of the `d`
  conjugates of `C₀` modulo `(p)` as the hypothesis `hcop`.  Here that hypothesis is derived:

  * `residueEquiv_mk`      the residue isomorphism `R/(p) ≃ F_{p^d}` sends the class of a Witt
                           vector to its zeroth coefficient;
  * `residueEquiv_frob`    compatibility with the Frobenius:
                           `residueEquiv (frob x) = (residueEquiv x)^p`;
  * `J_isMaximal`          `(p)` is a maximal ideal of `R`;
  * `map_eq_prod_of_cong`  `F ≡ Orb_d(C₀) (mod p)` reads `F̄ = ∏_{i<d} \bar{σ^i C₀}` in
                           `(R/(p))[Y]`;
  * `isCoprime_conjugates_of_squarefree`
                           if `F̄` is squarefree, the `d` conjugates of `C₀` are pairwise
                           coprime modulo `(p)` (this is `hcop`);
  * `squarefree_map_of_squarefree_residue`
                           squarefreeness may be tested in `F_{p^d}[Y]` through
                           `residueEquiv`;
  * `eq_orbProd_of_lift_of_squarefree`, `eq_orbProd_of_lift_of_squarefree_residue`
                           **the `e > 1` clause**: `F` monic with Frobenius-invariant
                           coefficients, `F ≡ Orb_d(C₀) (mod p)`, `F mod p` squarefree
                           ⟹ a monic `C ≡ C₀ (mod p)` of the same degree with
                           `F = Orb_d(C)` exactly.
-/
import Mathlib
import SymmetryGraded.GaloisRing

open Polynomial

noncomputable section

namespace QuotNormLift

open GaloisRing

variable (p : ℕ) [hp : Fact p.Prime] (e d : ℕ)

/-- The residue isomorphism `GR(p^e, d)/(p) ≃ F_{p^d}` sends the class of a Witt vector to its
    zeroth coefficient. -/
theorem residueEquiv_mk (he : e ≠ 0) (w : WittVector p (GaloisField p d)) :
    residueEquiv p e d he (Ideal.Quotient.mk (J p e d) (Ideal.Quotient.mk (pe p e d) w))
      = w.coeff 0 := rfl

/-- **Compatibility of the residue isomorphism with the Frobenius.**  The Frobenius of
    `GR(p^e, d)` induces the `p`-power map on the residue field `F_{p^d}`. -/
theorem residueEquiv_frob (he : e ≠ 0) (x : GR p e d) :
    residueEquiv p e d he (Ideal.Quotient.mk (J p e d) (frob p e d x))
      = (residueEquiv p e d he (Ideal.Quotient.mk (J p e d) x)) ^ p := by
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [frob_mk, residueEquiv_mk, residueEquiv_mk, WittVector.coeff_frobenius_charP]

/-- `(p)` is a maximal ideal of `GR(p^e, d)`: the quotient is the field `F_{p^d}`. -/
theorem J_isMaximal (he : e ≠ 0) : (J p e d).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _
    (MulEquiv.isField (Field.toIsField (GaloisField p d)) (residueEquiv p e d he).toMulEquiv)

/-- The congruence `F ≡ Orb_d(C₀) (mod p)` as an identity in `(R/(p))[Y]`:
    `F̄ = ∏_{i<d} \bar{σ^i C₀}`. -/
theorem map_eq_prod_of_cong (F C₀ : (GR p e d)[X])
    (hcong : ∀ n, (F - Galois.orbProd
        (Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) d C₀).coeff n ∈ J p e d) :
    F.map (Ideal.Quotient.mk (J p e d))
      = ∏ i ∈ Finset.range d,
          (((Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) ^ i) C₀).map
            (Ideal.Quotient.mk (J p e d)) := by
  have h1 : F.map (Ideal.Quotient.mk (J p e d))
      = (Galois.orbProd (Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) d C₀).map
          (Ideal.Quotient.mk (J p e d)) := by
    ext n
    rw [coeff_map, coeff_map, ← sub_eq_zero, ← map_sub, ← coeff_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hcong n
  rw [h1]
  unfold Galois.orbProd
  rw [Polynomial.map_prod]

/-- **Lemma "Norm criterion", `e > 1`: the conjugate factors are pairwise coprime.**  If
    `F ≡ Orb_d(C₀) (mod p)` and `F mod p` is squarefree, then the `d` conjugates
    `σ^i C₀`, `i < d`, are pairwise coprime modulo `(p)`.  This is the hypothesis `hcop` of
    `GaloisRing.eq_orbProd_of_lift`. -/
theorem isCoprime_conjugates_of_squarefree (he : e ≠ 0) (F C₀ : (GR p e d)[X])
    (hcong : ∀ n, (F - Galois.orbProd
        (Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) d C₀).coeff n ∈ J p e d)
    (hsq : Squarefree (F.map (Ideal.Quotient.mk (J p e d)))) :
    ∀ i < d, ∀ j < d, i ≠ j →
      IsCoprime
        ((((Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) ^ i) C₀).map
          (Ideal.Quotient.mk (J p e d)))
        ((((Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) ^ j) C₀).map
          (Ideal.Quotient.mk (J p e d))) := by
  haveI := J_isMaximal p e d he
  letI := Ideal.Quotient.field (J p e d)
  intro i hi j hj hij
  have hdvd :
      (((Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) ^ i) C₀).map
          (Ideal.Quotient.mk (J p e d)) *
        (((Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) ^ j) C₀).map
          (Ideal.Quotient.mk (J p e d))
      ∣ F.map (Ideal.Quotient.mk (J p e d)) := by
    rw [map_eq_prod_of_cong p e d F C₀ hcong,
      ← Finset.mul_prod_erase (Finset.range d)
        (fun i => (((Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) ^ i) C₀).map
          (Ideal.Quotient.mk (J p e d))) (Finset.mem_range.mpr hi)]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_range.mpr hj⟩))
  have hsq2 : Squarefree
      ((((Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) ^ i) C₀).map
          (Ideal.Quotient.mk (J p e d)) *
        (((Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) ^ j) C₀).map
          (Ideal.Quotient.mk (J p e d))) :=
    fun z hz => hsq z (hz.trans hdvd)
  exact (squarefree_mul_iff.mp hsq2).1.isCoprime

/-- Squarefreeness modulo `(p)` may be tested in `F_{p^d}[Y]`, after the residue
    isomorphism. -/
theorem squarefree_map_of_squarefree_residue (he : e ≠ 0) (F : (GR p e d)[X])
    (hsq : Squarefree (F.map
      (((residueEquiv p e d he : GR p e d ⧸ J p e d ≃+* GaloisField p d) :
          GR p e d ⧸ J p e d →+* GaloisField p d).comp (Ideal.Quotient.mk (J p e d))))) :
    Squarefree (F.map (Ideal.Quotient.mk (J p e d))) := by
  intro z hz
  have hmap := map_dvd (Polynomial.mapRingHom
    ((residueEquiv p e d he : GR p e d ⧸ J p e d ≃+* GaloisField p d) :
      GR p e d ⧸ J p e d →+* GaloisField p d)) hz
  rw [map_mul, coe_mapRingHom, Polynomial.map_map] at hmap
  have hunit := hsq _ hmap
  have hback := hunit.map (Polynomial.mapRingHom
    ((residueEquiv p e d he).symm : GaloisField p d →+* GR p e d ⧸ J p e d))
  have hz' : (z.map ((residueEquiv p e d he : GR p e d ⧸ J p e d ≃+* GaloisField p d) :
      GR p e d ⧸ J p e d →+* GaloisField p d)).map
        ((residueEquiv p e d he).symm : GaloisField p d →+* GR p e d ⧸ J p e d) = z := by
    ext k
    simp [coeff_map]
  rw [coe_mapRingHom, hz'] at hback
  exact hback

/-- **Lemma "Norm criterion", clause `e > 1`, over `GR(p^e, d)`.**  Let `F` be monic of degree
    `d · deg C₀` with Frobenius-invariant coefficients, `C₀` monic, `F ≡ Orb_d(C₀)` modulo `p`
    and `F` squarefree modulo `p`.  Then `C₀` lifts to a monic `C` of the same degree with
    `C ≡ C₀` modulo `p` and `F = Orb_d(C)` exactly.  The coprimality of the conjugates is
    derived, not assumed. -/
theorem eq_orbProd_of_lift_of_squarefree (he : e ≠ 0)
    (F C₀ : (GR p e d)[X]) (hF : F.Monic) (hC₀ : C₀.Monic)
    (hfix : F.map (frob p e d : GR p e d →+* GR p e d) = F)
    (hdeg : F.natDegree = d * C₀.natDegree)
    (hcong : ∀ n, (F - Galois.orbProd
        (Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) d C₀).coeff n ∈ J p e d)
    (hsq : Squarefree (F.map (Ideal.Quotient.mk (J p e d)))) :
    ∃ C : (GR p e d)[X], C.Monic ∧ C.natDegree = C₀.natDegree ∧
      (∀ n, (C - C₀).coeff n ∈ J p e d) ∧
      F = Galois.orbProd (Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) d C :=
  GaloisRing.eq_orbProd_of_lift p e d F C₀ hF hC₀ hfix hdeg hcong
    (isCoprime_conjugates_of_squarefree p e d he F C₀ hcong hsq)

/-- The same with squarefreeness tested in `F_{p^d}[Y]`. -/
theorem eq_orbProd_of_lift_of_squarefree_residue (he : e ≠ 0)
    (F C₀ : (GR p e d)[X]) (hF : F.Monic) (hC₀ : C₀.Monic)
    (hfix : F.map (frob p e d : GR p e d →+* GR p e d) = F)
    (hdeg : F.natDegree = d * C₀.natDegree)
    (hcong : ∀ n, (F - Galois.orbProd
        (Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) d C₀).coeff n ∈ J p e d)
    (hsq : Squarefree (F.map
      (((residueEquiv p e d he : GR p e d ⧸ J p e d ≃+* GaloisField p d) :
          GR p e d ⧸ J p e d →+* GaloisField p d).comp (Ideal.Quotient.mk (J p e d))))) :
    ∃ C : (GR p e d)[X], C.Monic ∧ C.natDegree = C₀.natDegree ∧
      (∀ n, (C - C₀).coeff n ∈ J p e d) ∧
      F = Galois.orbProd (Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) d C :=
  eq_orbProd_of_lift_of_squarefree p e d he F C₀ hF hC₀ hfix hdeg hcong
    (squarefree_map_of_squarefree_residue p e d he F hsq)

end QuotNormLift

end
