/-
  DiscDegree.lean

  The discriminant of the pencil `Γ + u·Q` as a polynomial in the parameter `u`: the
  deterministic part of hypothesis (H4) of Theorem "Full monodromy of the folded pencil"
  (Appendix "Selection of the pencil").

  In `Monodromy.lean` the discriminant `Δ(u) = disc_Y(Γ + uQ)` is a field of the structure
  `Monodromy.Hyp` (supplied as data), together with the property `h4_branch` that its roots
  are the parameters with a non-squarefree fibre.  Here `Δ` is constructed from Mathlib's
  `Polynomial.discr` (the determinant of the modified Sylvester matrix of `f` and `f'`), and
  the degree bound and the branch property are proved.

  Proved, with no unproved placeholder:

  * `natDegree_det_le`
        the determinant of a matrix of polynomials whose `i`-th row has entries of degree
        `≤ d i` has degree `≤ Σ d i`.
  * `natDegree_discr_le`
        for `P ∈ R[u][Y]` all of whose coefficients have degree `≤ 1` in `u`:
        `deg_u disc_Y(P) ≤ 2·deg_Y P − 2`  (the last row of the modified Sylvester matrix is
        constant, the other `2n − 2` rows have entries of degree `≤ 1`).
  * `discr_map_of_monic`
        the discriminant of a monic polynomial of positive degree commutes with ring
        homomorphisms (specialisation).
  * `discr_eq_zero_iff_not_separable`
        over a field, a monic `f` of positive degree has `disc f = 0` iff `f` is not
        separable.
  * `pencilDisc`, `natDegree_pencilDisc_le`, `eval_pencilDisc`,
    `pencilDisc_isRoot_iff_not_separable`, `pencilDisc_isRoot_iff_not_squarefree`,
    `card_roots_pencilDisc_le`, `pencilDisc_ne_zero_of_separable`,
    `card_not_squarefree_le`
        for `Γ` monic and `deg Q < deg Γ = n'`:  `Δ(u) := disc_Y(Γ + uQ) ∈ F[u]` has degree
        `≤ 2n' − 2`;  `Δ(c) = disc(Γ + cQ)` for every `c ∈ F`;  `Δ(c) = 0` iff the member
        `Γ + cQ` is not separable (over a perfect field: not squarefree), which is exactly
        the field `h4_branch` of `Monodromy.Hyp`;  `Δ` has at most `2n' − 2` roots;  `Δ ≠ 0`
        as soon as one member of the pencil is separable, and then at most `2n' − 2`
        parameters `c ∈ F` give a non-squarefree member.

  Not proved: the sharper degree `2n' − 2 − (δ − 1)` of (H4) (`δ = n' − deg Q`), and the
  squarefreeness of `Δ`, which the paper verifies numerically for each instance.
-/
import Mathlib
import SymmetryGraded.Monodromy

namespace DiscDegree

open Polynomial
open scoped Polynomial.Bivariate

/-! ## 1. Degree of a determinant of polynomials -/
section Det

/-- The determinant of a matrix of polynomials whose `i`-th row consists of entries of degree
    at most `d i` has degree at most `Σ d i`. -/
theorem natDegree_det_le {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (M : Matrix n n R[X]) (d : n → ℕ) (h : ∀ i j, (M i j).natDegree ≤ d i) :
    M.det.natDegree ≤ ∑ i, d i := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ i, d (σ i) := Finset.sum_le_sum (fun i _ => h _ _)
    _ = ∑ i, d i := Equiv.sum_comp σ d

end Det

/-! ## 2. Degree of the discriminant of a polynomial with linear coefficients -/
section DiscDeg
variable {R : Type*} [CommRing R]

/-- Entries of a Sylvester matrix are coefficients of the two polynomials, or zero. -/
theorem natDegree_sylvester_le (f g : R[X][X]) (m n d : ℕ)
    (hf : ∀ k, (f.coeff k).natDegree ≤ d) (hg : ∀ k, (g.coeff k).natDegree ≤ d)
    (i j : Fin (m + n)) : (sylvester f g m n i j).natDegree ≤ d := by
  simp only [sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j =>
    rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

/-- The coefficients of the derivative have degree at most that of the coefficients. -/
theorem natDegree_coeff_derivative_le (P : R[X][X]) (d : ℕ)
    (hP : ∀ k, (P.coeff k).natDegree ≤ d) (k : ℕ) :
    ((derivative P).coeff k).natDegree ≤ d := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have h0 : ((k : R[X]) + 1).natDegree = 0 := by
    rw [← Nat.cast_succ]
    exact natDegree_natCast _
  rw [h0, add_zero]
  exact hP _

/-- Entries of the modified Sylvester matrix of `P` and `P'`: the last row is constant, the
    others have the degree of the coefficients of `P`. -/
theorem natDegree_sylvesterDeriv_le (P : R[X][X]) (hP : ∀ k, (P.coeff k).natDegree ≤ 1)
    (i j : Fin (P.natDegree - 1 + P.natDegree)) :
    (sylvesterDeriv P i j).natDegree ≤ if (i : ℕ) = 2 * P.natDegree - 2 then 0 else 1 := by
  by_cases hn : P.natDegree = 0
  · exact absurd i.2 (by omega)
  simp only [sylvesterDeriv, dif_neg hn]
  by_cases hi : (i : ℕ) = 2 * P.natDegree - 2
  · rw [if_pos hi, Matrix.updateRow_apply, if_pos (Fin.ext hi)]
    split_ifs <;> simp
  · rw [if_neg hi, Matrix.updateRow_apply, if_neg (fun h => hi (congrArg Fin.val h))]
    exact natDegree_sylvester_le _ _ _ _ 1 (natDegree_coeff_derivative_le P 1 hP) hP i j

/-- **Degree of the discriminant.**  If every coefficient of `P ∈ R[u][Y]` has degree at most
    one in `u`, then `disc_Y(P) ∈ R[u]` has degree at most `2·deg_Y P − 2`. -/
theorem natDegree_discr_le (P : R[X][X]) (hP : ∀ k, (P.coeff k).natDegree ≤ 1) :
    P.discr.natDegree ≤ 2 * P.natDegree - 2 := by
  rw [discr]
  refine natDegree_mul_le.trans ?_
  have hsign : ((-1 : R[X]) ^ (P.natDegree * (P.natDegree - 1) / 2)).natDegree = 0 := by
    have := natDegree_pow_le (p := (-1 : R[X])) (n := P.natDegree * (P.natDegree - 1) / 2)
    rw [natDegree_neg, natDegree_one, mul_zero] at this
    omega
  rw [hsign, add_zero]
  refine (natDegree_det_le _ _ (natDegree_sylvesterDeriv_le P hP)).trans ?_
  by_cases hn : P.natDegree = 0
  · have : IsEmpty (Fin (P.natDegree - 1 + P.natDegree)) := by
      rw [hn]; exact Fin.isEmpty
    simp
  have hlt : 2 * P.natDegree - 2 < P.natDegree - 1 + P.natDegree := by omega
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨2 * P.natDegree - 2, hlt⟩ :
    Fin (P.natDegree - 1 + P.natDegree))), if_pos rfl, add_zero,
    Finset.sum_congr rfl (fun i hi => if_neg (fun h =>
      Finset.ne_of_mem_erase hi (Fin.ext h))), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  omega

end DiscDeg

/-! ## 3. Specialisation, and vanishing of the discriminant -/
section Special

/-- The discriminant of a monic polynomial of positive degree commutes with ring
    homomorphisms. -/
theorem discr_map_of_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    (f.map φ).discr = φ f.discr := by
  have h1 := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.1 hdeg)
  have h2 := resultant_deriv (f := f.map φ)
    (natDegree_pos_iff_degree_pos.1 (by rw [hf.natDegree_map]; exact hdeg))
  rw [hf.natDegree_map, derivative_map, resultant_map_map, h1, (hf.map φ).leadingCoeff,
    hf.leadingCoeff] at h2
  simp only [mul_one, map_mul, map_pow, map_neg, map_one] at h2
  have hu : IsUnit ((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) :=
    (isUnit_one.neg).pow _
  exact (hu.mul_left_cancel h2).symm

/-- Over a field, the discriminant of a monic polynomial of positive degree vanishes exactly
    when the polynomial is not separable. -/
theorem discr_eq_zero_iff_not_separable {K : Type*} [Field K] {f : K[X]} (hf : f.Monic)
    (hdeg : 0 < f.natDegree) : f.discr = 0 ↔ ¬ f.Separable := by
  have h1 := resultant_deriv (f := f) (natDegree_pos_iff_degree_pos.1 hdeg)
  rw [hf.leadingCoeff, mul_one] at h1
  have hle : f.derivative.natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have h2 : resultant f f.derivative f.natDegree (f.natDegree - 1) =
      resultant f f.derivative := by
    rw [hk, resultant_add_right_deg f f.derivative f.natDegree f.derivative.natDegree k le_rfl,
      hf.coeff_natDegree, one_pow, one_mul]
  have hs : ((-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2)) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have h3 : f.discr = 0 ↔ resultant f f.derivative = 0 := by
    rw [← h2, h1, mul_eq_zero, or_iff_right hs]
  rw [h3, resultant_eq_zero_iff]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Or.inl hf.ne_zero, h⟩

end Special

/-! ## 4. The discriminant of the pencil `Γ + u·Q` -/
section Pencil
variable {F : Type*} [Field F]

open Monodromy

/-- The discriminant `Δ(u) = disc_Y(Γ + uQ) ∈ F[u]` of the pencil: Mathlib's discriminant of
    the bivariate pencil of `Monodromy.lean` read as a polynomial in `Y` over `F[u]`. -/
noncomputable def pencilDisc (Γ Q : F[X]) : F[X] :=
  (Bivariate.swap (bipencil Γ Q)).discr

/-- Specialising the parameter `u ↦ c` in `Γ + uQ` gives the member `Γ + cQ`. -/
theorem map_eval_swap_bipencil (Γ Q : F[X]) (c : F) :
    (Bivariate.swap (bipencil Γ Q)).map (evalRingHom c) = pencil Γ Q c := by
  have hid : (evalRingHom c).comp (C : F →+* F[X]) = RingHom.id F := by
    ext x; simp
  rw [swap_bipencil, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map,
    Polynomial.map_map, hid, Polynomial.map_id, Polynomial.map_id, map_C, coe_evalRingHom,
    eval_X, pencil]

/-- Read in `Y` over `F[u]`, the pencil has degree `n' = deg Γ`. -/
theorem natDegree_swap_bipencil {Γ Q : F[X]} (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) :
    (Bivariate.swap (bipencil Γ Q)).natDegree = Γ.natDegree := by
  rw [← (swap_bipencil_monic hΓ hdeg).natDegree_map (evalRingHom (0 : F)),
    map_eval_swap_bipencil, pencil_natDegree hdeg]

/-- The coefficients of `Γ + uQ` (in `Y`) have degree at most one in `u`. -/
theorem natDegree_coeff_swap_bipencil_le (Γ Q : F[X]) (k : ℕ) :
    ((Bivariate.swap (bipencil Γ Q)).coeff k).natDegree ≤ 1 := by
  rw [swap_bipencil, coeff_add, coeff_C_mul, coeff_map, coeff_map]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_C]; exact Nat.zero_le _
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C, add_zero]
    exact natDegree_X_le

/-- **The discriminant of the pencil has degree at most `2n' − 2` in the parameter.** -/
theorem natDegree_pencilDisc_le {Γ Q : F[X]} (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) :
    (pencilDisc Γ Q).natDegree ≤ 2 * Γ.natDegree - 2 := by
  have h := natDegree_discr_le (Bivariate.swap (bipencil Γ Q))
    (natDegree_coeff_swap_bipencil_le Γ Q)
  rwa [natDegree_swap_bipencil hΓ hdeg] at h

/-- **`Δ(c) = disc(Γ + cQ)`**: the discriminant of the pencil specialises to the discriminant
    of each member. -/
theorem eval_pencilDisc {Γ Q : F[X]} (hΓ : Γ.Monic) (hdeg : Q.natDegree < Γ.natDegree)
    (c : F) : (pencilDisc Γ Q).eval c = (pencil Γ Q c).discr := by
  have h := discr_map_of_monic (evalRingHom c) (swap_bipencil_monic hΓ hdeg)
    (by rw [natDegree_swap_bipencil hΓ hdeg]; omega)
  rw [map_eval_swap_bipencil] at h
  rw [h, pencilDisc, coe_evalRingHom]

/-- **The roots of `Δ` are the parameters with a non-separable member.** -/
theorem pencilDisc_isRoot_iff_not_separable {Γ Q : F[X]} (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) (c : F) :
    (pencilDisc Γ Q).IsRoot c ↔ ¬ (pencil Γ Q c).Separable := by
  rw [IsRoot.def, eval_pencilDisc hΓ hdeg]
  exact discr_eq_zero_iff_not_separable (pencil_monic hΓ hdeg c)
    (by rw [pencil_natDegree hdeg]; omega)

/-- **The roots of `Δ` are the branch locus.**  Over a perfect field (e.g. a finite field)
    `Δ(c) = 0` iff the member `Γ + cQ` is not squarefree: this is the field `h4_branch` of
    `Monodromy.Hyp`, with the discriminant constructed instead of supplied. -/
theorem pencilDisc_isRoot_iff_not_squarefree [PerfectField F] {Γ Q : F[X]} (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) (c : F) :
    ¬ Squarefree (pencil Γ Q c) ↔ (pencilDisc Γ Q).IsRoot c := by
  rw [pencilDisc_isRoot_iff_not_separable hΓ hdeg, PerfectField.separable_iff_squarefree]

/-- `Δ` has at most `2n' − 2` roots. -/
theorem card_roots_pencilDisc_le {Γ Q : F[X]} (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) :
    Multiset.card (pencilDisc Γ Q).roots ≤ 2 * Γ.natDegree - 2 :=
  (card_roots' _).trans (natDegree_pencilDisc_le hΓ hdeg)

/-- `Δ ≠ 0` as soon as one member of the pencil is separable. -/
theorem pencilDisc_ne_zero_of_separable {Γ Q : F[X]} (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) {c : F} (hc : (pencil Γ Q c).Separable) :
    pencilDisc Γ Q ≠ 0 := by
  intro h0
  have : (pencilDisc Γ Q).IsRoot c := by rw [h0]; exact IsRoot.def.2 eval_zero
  exact (pencilDisc_isRoot_iff_not_separable hΓ hdeg c).1 this hc

/-- **The branch locus has at most `2n' − 2` points**, with no hypothesis on the
    discriminant beyond `Δ ≠ 0` (guaranteed by one separable member): over a perfect field,
    every finite set of parameters with non-squarefree member has at most `2n' − 2`
    elements. -/
theorem card_not_squarefree_le [PerfectField F] [DecidableEq F] {Γ Q : F[X]} (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) {c₀ : F} (hc₀ : (pencil Γ Q c₀).Separable)
    (B : Finset F) (hB : ∀ c ∈ B, ¬ Squarefree (pencil Γ Q c)) :
    B.card ≤ 2 * Γ.natDegree - 2 := by
  have hne := pencilDisc_ne_zero_of_separable hΓ hdeg hc₀
  have hsub : B ⊆ (pencilDisc Γ Q).roots.toFinset := by
    intro c hc
    rw [Multiset.mem_toFinset, mem_roots hne]
    exact (pencilDisc_isRoot_iff_not_squarefree hΓ hdeg c).1 (hB c hc)
  calc B.card ≤ (pencilDisc Γ Q).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (pencilDisc Γ Q).roots := Multiset.toFinset_card_le _
    _ ≤ 2 * Γ.natDegree - 2 := card_roots_pencilDisc_le hΓ hdeg

end Pencil

end DiscDegree
