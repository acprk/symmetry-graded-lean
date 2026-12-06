/-
  GaloisRingChar.lean

  Characteristic, prime ring and cardinality of the Galois ring `GR(p^e, d)` of
  `GaloisRing.lean`.

  Proved, with no unproved placeholder:

  * `GaloisRing.intCast_eq_zero_iff`   `(n : GR(p^e, d)) = 0 ↔ p^e ∣ n` for `n : ℤ`;
  * `GaloisRing.ker_intCast`           the kernel of `ℤ → GR(p^e, d)` is `(p^e)`;
  * `GaloisRing.charP`                 `GR(p^e, d)` has characteristic `p^e`;
  * `GaloisRing.fixedSubring`          the subring fixed by the Frobenius, and
    `GaloisRing.fixedSubring_eq_range` it is the image of `ℤ`;
  * `GaloisRing.zmodEquivFixed`        a ring isomorphism `ℤ/p^e ≃+* GR(p^e, d)^{Frob}`,
    with `GaloisRing.zmodEquivFixed_apply` identifying it with the canonical cast;
  * `GaloisRing.truncEquiv`            `GR(p^e, d) ≃+* W_e(F_{p^d})` (truncated Witt vectors);
  * `GaloisRing.card`                  `|GR(p^e, d)| = p^{d·e}` for `d ≠ 0`.

  None of the statements needs `e ≠ 0`: for `e = 0` the ring is trivial and `p^0 = 1`.
-/
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Data.ZMod.Basic
import SymmetryGraded.GaloisRing
import SymmetryGraded.GaloisRingFixed

noncomputable section

namespace GaloisRing

variable (p : ℕ) [hp : Fact p.Prime] (e d : ℕ)

/-- If `p^e` divides the integer `n` in the Witt vectors of `F_{p^d}`, it divides `n` in `ℤ`. -/
theorem int_dvd_of_p_pow_dvd : ∀ (e : ℕ) (n : ℤ),
    (p : WittVector p (GaloisField p d)) ^ e ∣ (n : WittVector p (GaloisField p d)) →
      (p : ℤ) ^ e ∣ n
  | 0, n, _ => by simp
  | e + 1, n, h => by
    have h1 : (p : WittVector p (GaloisField p d)) ∣ (n : WittVector p (GaloisField p d)) :=
      (dvd_pow_self _ (Nat.succ_ne_zero e)).trans h
    obtain ⟨c, hc⟩ := h1
    have h2 : ((n : ℤ) : GaloisField p d) = 0 := by
      have h := congrArg (WittVector.constantCoeff (p := p) (R := GaloisField p d)) hc
      rw [map_intCast, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at h
      exact h
    obtain ⟨m, rfl⟩ := (CharP.intCast_eq_zero_iff (GaloisField p d) p n).1 h2
    obtain ⟨c', hc'⟩ := h
    have h3 : ((m : ℤ) : WittVector p (GaloisField p d)) =
        (p : WittVector p (GaloisField p d)) ^ e * c' := by
      apply mul_left_cancel₀ (WittVector.p_nonzero p (GaloisField p d))
      rw [← mul_assoc, ← pow_succ', ← hc']
      push_cast
      ring
    have h4 := int_dvd_of_p_pow_dvd e m ⟨c', h3⟩
    rw [pow_succ']
    exact mul_dvd_mul_left _ h4

/-- An integer vanishes in `GR(p^e, d)` exactly when it is divisible by `p^e`. -/
theorem intCast_eq_zero_iff (n : ℤ) : (n : GR p e d) = 0 ↔ (p : ℤ) ^ e ∣ n := by
  have hcast : (n : GR p e d) =
      Ideal.Quotient.mk (pe p e d) (n : WittVector p (GaloisField p d)) :=
    (map_intCast _ n).symm
  rw [hcast, Ideal.Quotient.eq_zero_iff_mem, pe, Ideal.mem_span_singleton]
  constructor
  · exact int_dvd_of_p_pow_dvd p d e n
  · rintro ⟨m, rfl⟩
    exact ⟨(m : WittVector p (GaloisField p d)), by push_cast; ring⟩

/-- The kernel of `ℤ → GR(p^e, d)` is the ideal `(p^e)`. -/
theorem ker_intCast :
    RingHom.ker (Int.castRingHom (GR p e d)) = Ideal.span {(p : ℤ) ^ e} := by
  ext n
  rw [RingHom.mem_ker, eq_intCast, intCast_eq_zero_iff, Ideal.mem_span_singleton]

/-- A natural number vanishes in `GR(p^e, d)` exactly when it is divisible by `p^e`. -/
theorem natCast_eq_zero_iff (n : ℕ) : (n : GR p e d) = 0 ↔ p ^ e ∣ n := by
  have h := intCast_eq_zero_iff p e d (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h, ← Nat.cast_pow, Int.natCast_dvd_natCast]

/-- `GR(p^e, d)` has characteristic `p^e`. -/
instance charP : CharP (GR p e d) (p ^ e) :=
  ⟨fun n => natCast_eq_zero_iff p e d n⟩

/-- The subring of `GR(p^e, d)` fixed by the Frobenius. -/
def fixedSubring : Subring (GR p e d) :=
  RingHom.eqLocus (frob p e d : GR p e d →+* GR p e d) (RingHom.id _)

theorem mem_fixedSubring (x : GR p e d) : x ∈ fixedSubring p e d ↔ frob p e d x = x :=
  Iff.rfl

/-- The fixed subring of the Frobenius is the image of `ℤ`. -/
theorem fixedSubring_eq_range :
    fixedSubring p e d = (Int.castRingHom (GR p e d)).range := by
  ext x
  rw [mem_fixedSubring, frob_eq_self_iff]

/-- The canonical map `ℤ/p^e → GR(p^e, d)` lands in the fixed subring of the Frobenius. -/
theorem castHom_mem_fixedSubring (x : ZMod (p ^ e)) :
    ZMod.castHom (dvd_refl (p ^ e)) (GR p e d) x ∈ fixedSubring p e d := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, mem_fixedSubring, frob_eq_self_iff]
  exact ⟨n, by simp⟩

/-- **The prime ring of `GR(p^e, d)`.**  The canonical map is a ring isomorphism from
    `ℤ/p^e` onto the subring fixed by the Frobenius. -/
def zmodEquivFixed : ZMod (p ^ e) ≃+* fixedSubring p e d :=
  RingEquiv.ofBijective
    ((ZMod.castHom (dvd_refl (p ^ e)) (GR p e d)).codRestrict (fixedSubring p e d)
      (castHom_mem_fixedSubring p e d))
    ⟨fun a b h => ZMod.castHom_injective (GR p e d) (congrArg Subtype.val h), by
      rintro ⟨y, hy⟩
      rw [fixedSubring_eq_range] at hy
      obtain ⟨n, rfl⟩ := hy
      refine ⟨(n : ZMod (p ^ e)), ?_⟩
      apply Subtype.ext
      show ZMod.castHom (dvd_refl (p ^ e)) (GR p e d) (n : ZMod (p ^ e)) = _
      rw [map_intCast]
      exact (eq_intCast (Int.castRingHom (GR p e d)) n).symm⟩

/-- The isomorphism `zmodEquivFixed` is the canonical cast `ℤ/p^e → GR(p^e, d)`. -/
theorem zmodEquivFixed_apply (x : ZMod (p ^ e)) :
    (zmodEquivFixed p e d x : GR p e d) = ZMod.castHom (dvd_refl (p ^ e)) (GR p e d) x :=
  rfl

/-- The ideal `(p^e)` of `W(F_{p^d})` is the kernel of the truncation to length `e`. -/
theorem pe_eq_ker_truncate :
    pe p e d = RingHom.ker (WittVector.truncate (p := p) (R := GaloisField p d) e) := by
  ext x
  rw [pe, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero, WittVector.mem_ker_truncate]

/-- `GR(p^e, d)` is the ring of Witt vectors of length `e` over `F_{p^d}`. -/
def truncEquiv : GR p e d ≃+* TruncatedWittVector p e (GaloisField p d) :=
  (Ideal.quotEquivOfEq (pe_eq_ker_truncate p e d)).trans
    (RingHom.quotientKerEquivOfSurjective (WittVector.truncate_surjective p e (GaloisField p d)))

/-- **`|GR(p^e, d)| = p^{d·e}`** for `d ≠ 0`. -/
theorem card (hd : d ≠ 0) : Nat.card (GR p e d) = p ^ (d * e) := by
  haveI : Fintype (GaloisField p d) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p d) = p ^ d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p d hd]
  rw [Nat.card_congr (truncEquiv p e d).toEquiv, Nat.card_eq_fintype_card,
    TruncatedWittVector.card, hcard, pow_mul]

end GaloisRing

end
