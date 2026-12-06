/-
  GaloisRingOrder.lean

  The Frobenius of the Galois ring `GR(p^e, d)` of `GaloisRing.lean` has order exactly `d`.

  Proved, with no unproved placeholder:

  * `GaloisRing.le_of_frob_pow_eq_one`   `σ ^ k = 1` with `0 < k` forces `d ≤ k`  (`e ≠ 0`);
  * `GaloisRing.orderOf_frob`            `orderOf σ = d`  (`e ≠ 0`, `d ≠ 0`).
-/
import SymmetryGraded.GaloisRing
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic

noncomputable section

namespace GaloisRing

variable (p : ℕ) [hp : Fact p.Prime] (e d : ℕ)

/-- If `σ ^ k = 1` on `GR(p^e, d)` with `e ≠ 0`, then `a ^ (p ^ k) = a` on the residue field. -/
theorem pow_eq_self_of_frob_pow (he : e ≠ 0) {k : ℕ} (h : frob p e d ^ k = 1)
    (a : GaloisField p d) : a ^ p ^ k = a := by
  have h1 : Ideal.Quotient.mk (pe p e d) (WittVector.teichmuller p a) =
      Ideal.Quotient.mk (pe p e d) ((WittVector.frobenius)^[k] (WittVector.teichmuller p a)) := by
    rw [← frob_pow_mk p e d k (WittVector.teichmuller p a), h]
    rfl
  rw [Ideal.Quotient.eq, pe, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero] at h1
  have h0 := h1 0 (Nat.pos_of_ne_zero he)
  have hsub := (WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero
    (x := WittVector.teichmuller p a)
    (y := (WittVector.frobenius)^[k] (WittVector.teichmuller p a)) (n := 1)).2
    (fun i hi => by
      have : i = 0 := by omega
      subst this
      exact h0)
  have := hsub 0 Nat.one_pos
  rw [coeff_iterate_frobenius, WittVector.teichmuller_coeff_zero] at this
  exact this.symm

/-- `σ ^ k = 1` with `0 < k` forces `d ≤ k`. -/
theorem le_of_frob_pow_eq_one (he : e ≠ 0) (hd : d ≠ 0) {k : ℕ} (hk : 0 < k)
    (h : frob p e d ^ k = 1) : d ≤ k := by
  classical
  haveI : Fintype (GaloisField p d) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p d) = p ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p d hd]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p d)ˣ)
  have hord : orderOf g = p ^ d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  have hpk : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.out.one_lt
  have hgpow : g ^ (p ^ k - 1) = 1 := by
    have h2 := pow_eq_self_of_frob_pow p e d he h (g : GaloisField p d)
    have h3 : (g : GaloisField p d) ^ (p ^ k - 1) * g = 1 * g := by
      rw [← pow_succ, Nat.sub_add_cancel hpk.le, h2, one_mul]
    have h4 : (g : GaloisField p d) ^ (p ^ k - 1) = 1 := mul_right_cancel₀ g.ne_zero h3
    exact Units.ext (by simpa using h4)
  have hdvd : p ^ d - 1 ∣ p ^ k - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hgpow
  have hle : p ^ d - 1 ≤ p ^ k - 1 := Nat.le_of_dvd (by omega) hdvd
  have hle' : p ^ d ≤ p ^ k := by omega
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hle'

/-- The Frobenius of `GR(p^e, d)` has order exactly `d`. -/
theorem orderOf_frob (he : e ≠ 0) (hd : d ≠ 0) : orderOf (frob p e d) = d := by
  have hdvd : orderOf (frob p e d) ∣ d := orderOf_dvd_of_pow_eq_one (frob_pow p e d hd)
  have hpos : 0 < orderOf (frob p e d) := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hd)
  have hle : d ≤ orderOf (frob p e d) :=
    le_of_frob_pow_eq_one p e d he hd hpos (pow_orderOf_eq_one _)
  exact le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdvd) hle

end GaloisRing

end
