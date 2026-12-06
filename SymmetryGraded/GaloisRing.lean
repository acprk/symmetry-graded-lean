/-
  GaloisRing.lean

  A concrete Galois ring `GR(p^e, d)` with its Frobenius, and the instantiation of the abstract
  Hensel lift of `Hensel.lean` on it.

  `Hensel.lean` proves the lift of the norm criterion for an arbitrary commutative ring `S`
  with an automorphism `σ` and a `σ`-stable nilpotent ideal `J`.  Here these data are
  constructed:

  * `GR p e d`            the ring `W(F_{p^d}) / (p^e)`, with `W` the ring of `p`-typical Witt
                          vectors of the finite field `F_{p^d} = GaloisField p d`;
  * `frob p e d`          the automorphism of `GR p e d` induced by the Witt-vector Frobenius;
  * `J p e d`             the ideal `(p)` of `GR p e d`.

  Proved, with no unproved placeholder:

  * `J_pow`               `J ^ e = 0`  (the ideal `(p)` is nilpotent);
  * `frob_mem_J`          `σ J ⊆ J`;
  * `frob_pow`            `σ ^ d = 1` for `d ≠ 0`  (the Frobenius has order dividing `d`);
  * `residueEquiv`        `GR(p^e, d) / (p) ≃+* F_{p^d}` for `e ≠ 0`;
  * `eq_orbProd_of_lift`  the norm criterion over `GR(p^e, d)`: the statement
                          `HenselLift.eq_orbProd_of_lift` for this ring, this ideal and this
                          Frobenius, with no remaining hypothesis on the ring.
-/
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Ideal.Quotient.Operations
import SymmetryGraded.Hensel

open Polynomial

noncomputable section

namespace GaloisRing

variable (p : ℕ) [hp : Fact p.Prime] (e d : ℕ)

/-- The ideal `(p^e)` of the Witt vectors of `F_{p^d}`. -/
def pe : Ideal (WittVector p (GaloisField p d)) :=
  Ideal.span {(p : WittVector p (GaloisField p d)) ^ e}

/-- The Galois ring `GR(p^e, d) = W(F_{p^d}) / (p^e)`. -/
abbrev GR : Type := WittVector p (GaloisField p d) ⧸ pe p e d

/-- The Witt-vector Frobenius preserves the ideal `(p^e)`. -/
theorem pe_eq_map :
    pe p e d = (pe p e d).map
      ((WittVector.frobeniusEquiv p (GaloisField p d) : WittVector p (GaloisField p d) ≃+*
          WittVector p (GaloisField p d)) : WittVector p (GaloisField p d) →+*
          WittVector p (GaloisField p d)) := by
  simp [pe, Ideal.map_span]

/-- The Frobenius of `GR(p^e, d)`. -/
noncomputable def frob : GR p e d ≃+* GR p e d :=
  Ideal.quotientEquiv (pe p e d) (pe p e d) (WittVector.frobeniusEquiv p (GaloisField p d))
    (pe_eq_map p e d)

theorem frob_mk (w : WittVector p (GaloisField p d)) :
    frob p e d (Ideal.Quotient.mk (pe p e d) w) =
      Ideal.Quotient.mk (pe p e d) (WittVector.frobenius w) := by
  simp [frob, WittVector.frobeniusEquiv_apply]

/-- The ideal `(p)` of `GR(p^e, d)`. -/
def J : Ideal (GR p e d) := Ideal.span {(p : GR p e d)}

/-- `p^e = 0` in `GR(p^e, d)`. -/
theorem p_pow_eq_zero : (p : GR p e d) ^ e = 0 := by
  have : (p : GR p e d) ^ e =
      Ideal.Quotient.mk (pe p e d) ((p : WittVector p (GaloisField p d)) ^ e) := by
    simp
  rw [this, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

/-- The ideal `(p)` is nilpotent: `J ^ e = 0`. -/
theorem J_pow : J p e d ^ e = ⊥ := by
  rw [J, Ideal.span_singleton_pow, p_pow_eq_zero, Ideal.span_singleton_eq_bot]

/-- The Frobenius preserves `(p)`. -/
theorem frob_mem_J : ∀ x ∈ J p e d, frob p e d x ∈ J p e d := by
  intro x hx
  rw [J, Ideal.mem_span_singleton'] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  exact ⟨frob p e d a, by simp⟩

/-- Iterating the Witt-vector Frobenius raises every coefficient to the power `p^k`. -/
theorem coeff_iterate_frobenius (k : ℕ) (w : WittVector p (GaloisField p d)) (i : ℕ) :
    ((WittVector.frobenius)^[k] w).coeff i = w.coeff i ^ p ^ k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

/-- The `d`-th iterate of the Witt-vector Frobenius of `F_{p^d}` is the identity. -/
theorem iterate_frobenius_eq (hd : d ≠ 0) (w : WittVector p (GaloisField p d)) :
    (WittVector.frobenius)^[d] w = w := by
  ext i
  rw [coeff_iterate_frobenius]
  haveI : Fintype (GaloisField p d) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p d) = p ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p d hd]
  rw [← hcard]
  exact FiniteField.pow_card _

theorem frob_pow_mk (k : ℕ) (w : WittVector p (GaloisField p d)) :
    (frob p e d ^ k) (Ideal.Quotient.mk (pe p e d) w) =
      Ideal.Quotient.mk (pe p e d) ((WittVector.frobenius)^[k] w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    show frob p e d ((frob p e d ^ k) (Ideal.Quotient.mk (pe p e d) w)) = _
    rw [ih, frob_mk, Function.iterate_succ_apply']

/-- The Frobenius of `GR(p^e, d)` satisfies `σ ^ d = 1`. -/
theorem frob_pow (hd : d ≠ 0) : frob p e d ^ d = 1 := by
  ext x
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [frob_pow_mk, iterate_frobenius_eq p d hd]
  rfl

/-- The residue ring of `GR(p^e, d)` modulo `(p)` is the field `F_{p^d}`. -/
noncomputable def residueEquiv (he : e ≠ 0) : GR p e d ⧸ J p e d ≃+* GaloisField p d :=
  have hle : pe p e d ≤ Ideal.span {(p : WittVector p (GaloisField p d))} := by
    rw [pe, Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self _ he
  have hJ : J p e d =
      (Ideal.span {(p : WittVector p (GaloisField p d))}).map (Ideal.Quotient.mk (pe p e d)) := by
    simp [J, Ideal.map_span]
  (Ideal.quotEquivOfEq hJ).trans
    ((DoubleQuot.quotQuotEquivQuotOfLE hle).trans WittVector.quotientPEquiv)

/-- **The norm criterion over the Galois ring `GR(p^e, d)`.**  Let `F` be monic of degree
    `d · deg C₀` with Frobenius-invariant coefficients, `C₀` monic, `F ≡ Orb_d(C₀)` modulo
    `p`, and the `d` conjugates of `C₀` pairwise coprime modulo `p`.  Then `C₀` lifts to a
    monic `C` of the same degree with `C ≡ C₀` modulo `p` and `F = Orb_d(C)` exactly. -/
theorem eq_orbProd_of_lift
    (F C₀ : (GR p e d)[X]) (hF : F.Monic) (hC₀ : C₀.Monic)
    (hfix : F.map (frob p e d : GR p e d →+* GR p e d) = F)
    (hdeg : F.natDegree = d * C₀.natDegree)
    (hcong : ∀ n, (F - Galois.orbProd
        (Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) d C₀).coeff n ∈ J p e d)
    (hcop : ∀ i < d, ∀ j < d, i ≠ j →
        IsCoprime
          ((((Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) ^ i) C₀).map
            (Ideal.Quotient.mk (J p e d)))
          ((((Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) ^ j) C₀).map
            (Ideal.Quotient.mk (J p e d)))) :
    ∃ C : (GR p e d)[X], C.Monic ∧ C.natDegree = C₀.natDegree ∧
      (∀ n, (C - C₀).coeff n ∈ J p e d) ∧
      F = Galois.orbProd (Polynomial.mapRingHom (frob p e d : GR p e d →+* GR p e d)) d C :=
  HenselLift.eq_orbProd_of_lift (J p e d) (J_pow p e d) (frob p e d) (frob_mem_J p e d) d
    F C₀ hF hC₀ hfix hdeg hcong hcop

end GaloisRing

end
