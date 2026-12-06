/-
  GaloisRingFixed.lean

  The fixed ring of the Frobenius of the Galois ring `GR(p^e, d)` is the image of `ℤ`,
  i.e. the prime ring `ℤ/p^e`.
-/
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.FieldTheory.Finite.Basic
import SymmetryGraded.GaloisRing

open Polynomial

noncomputable section

namespace GaloisRing

variable (p : ℕ) [hp : Fact p.Prime] (e d : ℕ)

/-- An element of `F_{p^d}` fixed by the `p`-power map lies in the prime field. -/
theorem exists_zmod_of_pow_eq (a : GaloisField p d) (ha : a ^ p = a) :
    ∃ c : ZMod p, algebraMap (ZMod p) (GaloisField p d) c = a := by
  classical
  have hf : (X ^ p - X : (GaloisField p d)[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ hp.out.one_lt
  have hdeg : (X ^ p - X : (GaloisField p d)[X]).natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.out.one_lt
  set S : Finset (GaloisField p d) :=
    Finset.univ.image (algebraMap (ZMod p) (GaloisField p d)) with hS
  have hScard : S.card = p := by
    rw [hS, Finset.card_image_of_injective _ (algebraMap (ZMod p) (GaloisField p d)).injective,
      Finset.card_univ, ZMod.card]
  have hsub : S ⊆ (X ^ p - X : (GaloisField p d)[X]).roots.toFinset := by
    intro b hb
    rw [hS, Finset.mem_image] at hb
    obtain ⟨c, -, rfl⟩ := hb
    rw [Multiset.mem_toFinset, mem_roots hf]
    simp [← map_pow, ZMod.pow_card]
  have hle : (X ^ p - X : (GaloisField p d)[X]).roots.toFinset.card ≤ S.card := by
    rw [hScard]
    calc _ ≤ Multiset.card (X ^ p - X : (GaloisField p d)[X]).roots := Multiset.toFinset_card_le _
      _ ≤ (X ^ p - X : (GaloisField p d)[X]).natDegree := card_roots' _
      _ = p := hdeg
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  have hmem : a ∈ S := by
    rw [heq, Multiset.mem_toFinset, mem_roots hf]
    simp [ha]
  rw [hS, Finset.mem_image] at hmem
  obtain ⟨c, -, hc⟩ := hmem
  exact ⟨c, hc⟩

/-- Every Witt vector over `F_p` agrees with a natural number in its first `e` coefficients. -/
theorem exists_nat_coeff_eq (v : WittVector p (ZMod p)) :
    ∃ n : ℕ, ∀ i < e, v.coeff i = (n : WittVector p (ZMod p)).coeff i := by
  have h := PadicInt.appr_spec e (WittVector.equiv p v)
  rw [Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨(WittVector.equiv p v).appr e, ?_⟩
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero,
    ← WittVector.mem_span_p_pow_iff_le_coeff_eq_zero, Ideal.mem_span_singleton]
  refine ⟨(WittVector.equiv p).symm c, ?_⟩
  apply (WittVector.equiv p).injective
  rw [map_sub, map_mul, map_pow, map_natCast, map_natCast, RingEquiv.apply_symm_apply]
  exact hc

/-- The fixed ring of the Frobenius of `GR(p^e, d)` is the image of `ℤ`, i.e. `ℤ/p^e`. -/
theorem frob_eq_self_iff (x : GR p e d) :
    frob p e d x = x ↔ x ∈ (Int.castRingHom (GR p e d)).range := by
  constructor
  · intro h
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [frob_mk, Ideal.Quotient.eq, pe, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
      ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h
    have hc : ∀ i, ∃ c : ZMod p, i < e →
        algebraMap (ZMod p) (GaloisField p d) c = w.coeff i := by
      intro i
      by_cases hi : i < e
      · obtain ⟨c, hc⟩ := exists_zmod_of_pow_eq p d (w.coeff i)
          (by rw [← WittVector.coeff_frobenius_charP]; exact h i hi)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h' => absurd h' hi⟩
    choose c hc using hc
    obtain ⟨n, hn⟩ := exists_nat_coeff_eq p e (WittVector.mk p c)
    refine ⟨(n : ℤ), ?_⟩
    have hcast : (n : GR p e d) =
        Ideal.Quotient.mk (pe p e d) (n : WittVector p (GaloisField p d)) :=
      (map_natCast _ n).symm
    rw [eq_intCast, Int.cast_natCast, hcast, Ideal.Quotient.eq, pe,
      WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
      ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
    intro i hi
    have h1 := hn i hi
    rw [← hc i hi, ← map_natCast (WittVector.map (algebraMap (ZMod p) (GaloisField p d))) n,
      WittVector.map_coeff, ← h1, WittVector.coeff_mk]
  · rintro ⟨n, rfl⟩
    simp

end GaloisRing

end
