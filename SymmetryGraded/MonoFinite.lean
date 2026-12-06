/-
  MonoFinite.lean

  Step 2 of the formalisation of Theorem "Full monodromy of the folded pencil": the local
  analysis at the finite places, over an algebraically closed field `K`.

  Statement.  Let `Γ` be monic, `deg Q < deg Γ`, (H1) `gcd(Q, Γ) = 1`, and (H4, squarefree
  part) `Δ = disc_Y(Γ + uQ)` squarefree.  Then for every maximal ideal `m` of the integral
  closure `B` of `K[u]` in the splitting field of `Γ + uQ`, the roots of `Γ + uQ` have at
  most one collision modulo `m`:

      `((fY Γ Q).rootSet B).ncard ≤ ((fY Γ Q).rootSet (B ⧸ m)).ncard + 1`,

  and hence (Mathlib's Morse lemma) every element of the inertia group of `m` acts on the
  roots as the identity or as a transposition.

  Proof (no Riemann–Hurwitz).  Let `w` be the `m`-adic valuation on `B` (multiplicative, with
  `w ≤ 1` on `B` and `w < 1` exactly on `m`), `(u − u₀) = m ∩ K[u]`, `t = w(u − u₀) < 1`,
  `g = Γ + u₀Q` the fibre polynomial, `f = Γ + uQ`.  For a root `y ∈ B` of `f`:
    * `g(y) = −(u − u₀)·Q(y)` and `Q(y)` is a unit of `B` by (H1), so `w(g(y)) = t`;
    * `y` reduces modulo `m` to a root `α ∈ K` of `g`; write `g = (Y − α)^μ g₂`, `g₂(α) ≠ 0`;
      then `w(g₂(y)) = 1`, so `w(y − α)^μ = t`;
    * `f'(y) = g'(y) + (u − u₀)Q'(y)` and `(Y − α)^(μ−1) ∣ g'`; hence `w(f'(y)) = 1` if
      `μ = 1`, and `w(f'(y))² ≤ w(y − α)^(2μ−2) ≤ t` if `μ ≥ 2`
      (`val_derivative_root`).
  Since `Δ = ± ∏_y f'(y)` (`val_discr_eq_prod`) and `Δ` is squarefree, `w(Δ) ≥ t`
  (`le_val_of_squarefree`).  If three distinct roots had `w(f'(y)) < 1`, then
  `t² ≤ w(Δ)² ≤ t³`, impossible for `0 < t < 1` (`no_three_bad`).  A root which collides with
  another root modulo `m` has `w(f'(y)) < 1`, so at most two roots collide.

  Everything is proved for an abstract `K[u]`-algebra `S` with a valuation
  (`ncard_rootSet_le_of_valuation`) and then specialised to `B` (`ncard_rootSet_B_le`).

  No unproved placeholder; the only hypothesis beyond the paper's is `[IsAlgClosed K]`.
-/
import Mathlib
import SymmetryGraded.MonoSetup

namespace Mono

open Polynomial Monodromy DiscDegree

/-! ## 1. Evaluating polynomials of `K[Y]` at an element of a `K[u]`-algebra -/
section Ev

variable {K : Type*} [Field K] {S : Type*} [CommRing S] [Algebra K[X] S]

/-- Evaluation of `P(Y) ∈ K[Y]` at `y ∈ S`, for a `K[u]`-algebra `S`. -/
noncomputable def ev (y : S) : K[X] →+* S :=
  (aeval y : K[X][X] →ₐ[K[X]] S).toRingHom.comp (mapRingHom C)

theorem ev_apply (y : S) (P : K[X]) : ev y P = aeval y (P.map C) := rfl

@[simp] theorem ev_C (y : S) (a : K) : ev y (C a) = algebraMap K[X] S (C a) := by
  simp [ev_apply]

@[simp] theorem ev_X (y : S) : ev y (X : K[X]) = y := by simp [ev_apply]

theorem aeval_fY (y : S) (Γ Q : K[X]) :
    aeval y (fY Γ Q) = ev y Γ + algebraMap K[X] S X * ev y Q := by
  rw [fY_eq]; simp [ev_apply]

theorem aeval_derivative_fY (y : S) (Γ Q : K[X]) :
    aeval y (derivative (fY Γ Q)) =
      ev y (derivative Γ) + algebraMap K[X] S X * ev y (derivative Q) := by
  rw [fY_eq]; simp [ev_apply, derivative_map]

theorem ev_pencil (y : S) (Γ Q : K[X]) (c : K) :
    ev y (pencil Γ Q c) = ev y Γ + algebraMap K[X] S (C c) * ev y Q := by
  rw [pencil, map_add, map_mul, ev_C]

end Ev

/-! ## 2. Valuation estimates -/
section Val

variable {K : Type*} [Field K] {S : Type*} [CommRing S] [Algebra K[X] S]
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation S Γ₀)

/-- Nonzero constants have valuation one. -/
theorem val_C_eq_one (hv1 : ∀ s, v s ≤ 1) {a : K} (ha : a ≠ 0) :
    v (algebraMap K[X] S (C a)) = 1 := by
  have h : v (algebraMap K[X] S (C a)) * v (algebraMap K[X] S (C a⁻¹)) = 1 := by
    rw [← map_mul, ← map_mul, ← C_mul, mul_inv_cancel₀ ha, C_1, map_one, map_one]
  refine le_antisymm (hv1 _) ?_
  calc (1 : Γ₀) = v (algebraMap K[X] S (C a)) * v (algebraMap K[X] S (C a⁻¹)) := h.symm
    _ ≤ v (algebraMap K[X] S (C a)) * 1 := mul_le_mul' le_rfl (hv1 _)
    _ = v (algebraMap K[X] S (C a)) := mul_one _

/-- If `y ≡ a` and `P(a) ≠ 0`, then `P(y)` has valuation one. -/
theorem val_ev_eq_one (hv1 : ∀ s, v s ≤ 1) {y : S} {a : K}
    (hy : v (y - algebraMap K[X] S (C a)) < 1) {P : K[X]} (hP : P.eval a ≠ 0) :
    v (ev y P) = 1 := by
  have hdecomp : P = C (P.eval a) + (X - C a) * (P /ₘ (X - C a)) := by
    rw [← modByMonic_X_sub_C_eq_C_eval, modByMonic_add_div]
  have h : ev y P = algebraMap K[X] S (C (P.eval a)) +
      (y - algebraMap K[X] S (C a)) * ev y (P /ₘ (X - C a)) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_mul, map_sub, ev_C, ev_X, ev_C]
  have hlt : v ((y - algebraMap K[X] S (C a)) * ev y (P /ₘ (X - C a))) <
      v (algebraMap K[X] S (C (P.eval a))) := by
    rw [val_C_eq_one v hv1 hP, map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (hv1 _)) (by rwa [mul_one])
  rw [h, Valuation.map_add_eq_of_lt_left v hlt, val_C_eq_one v hv1 hP]

/-- If `u ≡ a` and `P(a) ≠ 0`, then `P(u)` has valuation one. -/
theorem val_algebraMap_eq_one (hv1 : ∀ s, v s ≤ 1) {a : K}
    (ha : v (algebraMap K[X] S (X - C a)) < 1) {P : K[X]} (hP : P.eval a ≠ 0) :
    v (algebraMap K[X] S P) = 1 := by
  have hdecomp : P = C (P.eval a) + (X - C a) * (P /ₘ (X - C a)) := by
    rw [← modByMonic_X_sub_C_eq_C_eval, modByMonic_add_div]
  have h : algebraMap K[X] S P = algebraMap K[X] S (C (P.eval a)) +
      algebraMap K[X] S (X - C a) * algebraMap K[X] S (P /ₘ (X - C a)) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_mul]
  have hlt : v (algebraMap K[X] S (X - C a) * algebraMap K[X] S (P /ₘ (X - C a))) <
      v (algebraMap K[X] S (C (P.eval a))) := by
    rw [val_C_eq_one v hv1 hP, map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (hv1 _)) (by rwa [mul_one])
  rw [h, Valuation.map_add_eq_of_lt_left v hlt, val_C_eq_one v hv1 hP]

/-- **The key local estimate.**  Let `t = v(u − u₀) < 1` and let `y` be a root of `Γ + uQ`.
    Then `f'(y)` (`f = Γ + uQ`, derivative in `Y`) has valuation one, or `v(f'(y))² ≤ t`. -/
theorem val_derivative_root [IsAlgClosed K] (hv1 : ∀ s, v s ≤ 1) {Γ Q : K[X]} (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) (h1 : IsCoprime Q Γ) {u₀ : K}
    (ht : v (algebraMap K[X] S (X - C u₀)) < 1) {y : S} (hy : aeval y (fY Γ Q) = 0) :
    v (aeval y (derivative (fY Γ Q))) = 1 ∨
      v (aeval y (derivative (fY Γ Q))) ^ 2 ≤ v (algebraMap K[X] S (X - C u₀)) := by
  have hroot : ev y Γ + algebraMap K[X] S X * ev y Q = 0 := by rw [← aeval_fY]; exact hy
  have hΓeq : ev y Γ = -(algebraMap K[X] S X * ev y Q) := eq_neg_of_add_eq_zero_left hroot
  -- `Q(y)` is a unit
  have hQ1 : v (ev y Q) = 1 := by
    obtain ⟨a, b, hab⟩ := h1
    have h := congrArg (ev y) hab
    rw [map_add, map_mul, map_mul, map_one, hΓeq] at h
    have h' : v (ev y Q) * v (ev y a - ev y b * algebraMap K[X] S X) = 1 := by
      rw [← map_mul, ← map_one v, ← h]
      congr 1
      ring
    refine le_antisymm (hv1 _) ?_
    calc (1 : Γ₀) = v (ev y Q) * v (ev y a - ev y b * algebraMap K[X] S X) := h'.symm
      _ ≤ v (ev y Q) * 1 := mul_le_mul' le_rfl (hv1 _)
      _ = v (ev y Q) := mul_one _
  have hgm : (pencil Γ Q u₀).Monic := pencil_monic hΓ hdeg u₀
  have hg0 : pencil Γ Q u₀ ≠ 0 := hgm.ne_zero
  have hevg : ev y (pencil Γ Q u₀) = -(algebraMap K[X] S (X - C u₀) * ev y Q) := by
    rw [ev_pencil, hΓeq, map_sub]
    ring
  have hvg : v (ev y (pencil Γ Q u₀)) = v (algebraMap K[X] S (X - C u₀)) := by
    rw [hevg, Valuation.map_neg, map_mul, hQ1, mul_one]
  -- the reduction `α` of `y`
  obtain ⟨α, hαroot, hα⟩ :
      ∃ α ∈ (pencil Γ Q u₀).roots, v (y - algebraMap K[X] S (C α)) < 1 := by
    by_contra hcon
    push Not at hcon
    have hsplit : (pencil Γ Q u₀).Splits := IsAlgClosed.splits _
    have hprod : ev y (pencil Γ Q u₀) =
        ((pencil Γ Q u₀).roots.map (fun a => y - algebraMap K[X] S (C a))).prod := by
      conv_lhs => rw [hsplit.eq_prod_roots_of_monic hgm]
      rw [map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl (fun a _ => ?_)
      simp
    have h1' : v (ev y (pencil Γ Q u₀)) = 1 := by
      rw [hprod, map_multiset_prod, Multiset.map_map]
      refine Multiset.prod_eq_one ?_
      intro z hz
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
      exact le_antisymm (hv1 _) (hcon a ha)
    rw [hvg] at h1'
    exact absurd h1' ht.ne
  have hx1 : v (y - algebraMap K[X] S (C α)) ≤ 1 := hv1 _
  have hmpos : 0 < (pencil Γ Q u₀).rootMultiplicity α :=
    (rootMultiplicity_pos hg0).2 (isRoot_of_mem_roots hαroot)
  have hfac := pow_mul_divByMonic_rootMultiplicity_eq (pencil Γ Q u₀) α
  have hg₂α := eval_divByMonic_pow_rootMultiplicity_ne_zero α hg0
  obtain ⟨k, hk⟩ : ∃ k, (pencil Γ Q u₀).rootMultiplicity α = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero hmpos.ne'
  rw [hk] at hfac hg₂α
  generalize pencil Γ Q u₀ /ₘ (X - C α) ^ (k + 1) = g₂ at hfac hg₂α
  have hvg₂ : v (ev y g₂) = 1 := val_ev_eq_one v hv1 hα hg₂α
  have hev : ev y (X - C α) = y - algebraMap K[X] S (C α) := by
    rw [map_sub, ev_X, ev_C]
  have hxm : v (y - algebraMap K[X] S (C α)) ^ (k + 1) = v (algebraMap K[X] S (X - C u₀)) := by
    have hev2 : ev y (pencil Γ Q u₀) =
        (y - algebraMap K[X] S (C α)) ^ (k + 1) * ev y g₂ := by
      rw [← hfac, map_mul, map_pow, hev]
    rw [← hvg, hev2, map_mul, map_pow, hvg₂, mul_one]
  -- the derivative
  have hder : aeval y (derivative (fY Γ Q)) = ev y (derivative (pencil Γ Q u₀)) +
      algebraMap K[X] S (X - C u₀) * ev y (derivative Q) := by
    rw [aeval_derivative_fY, pencil, derivative_add, derivative_C_mul, map_add, map_mul, ev_C,
      map_sub]
    ring
  have hsecond : v (algebraMap K[X] S (X - C u₀) * ev y (derivative Q)) ≤
      v (algebraMap K[X] S (X - C u₀)) := by
    rw [map_mul]
    exact (mul_le_mul' le_rfl (hv1 _)).trans (mul_one _).le
  have hder_g : derivative (pencil Γ Q u₀) =
      (X - C α) ^ k * (C ((k + 1 : ℕ) : K) * g₂ + (X - C α) * derivative g₂) := by
    rw [← hfac]
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, Nat.add_sub_cancel]
    ring
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · -- simple root of the fibre: `f'(y)` is a unit
    left
    subst hk0
    have hne : (derivative (pencil Γ Q u₀)).eval α ≠ 0 := by
      rw [hder_g]
      simpa using hg₂α
    have hv := val_ev_eq_one v hv1 hα hne
    rw [hder, Valuation.map_add_eq_of_lt_left v (by rw [hv]; exact lt_of_le_of_lt hsecond ht),
      hv]
  · -- multiple root of the fibre
    right
    have hfirst : v (ev y (derivative (pencil Γ Q u₀))) ≤
        v (y - algebraMap K[X] S (C α)) ^ k := by
      have hev3 : ev y (derivative (pencil Γ Q u₀)) = (y - algebraMap K[X] S (C α)) ^ k *
          ev y (C ((k + 1 : ℕ) : K) * g₂ + (X - C α) * derivative g₂) := by
        rw [hder_g, map_mul, map_pow, hev]
      rw [hev3, map_mul, map_pow]
      exact (mul_le_mul' le_rfl (hv1 _)).trans (mul_one _).le
    have hz : v (aeval y (derivative (fY Γ Q))) ≤ v (y - algebraMap K[X] S (C α)) ^ k := by
      rw [hder]
      refine (v.map_add _ _).trans (max_le hfirst (hsecond.trans ?_))
      rw [← hxm]
      exact pow_le_pow_right_of_le_one' hx1 (Nat.le_succ k)
    calc v (aeval y (derivative (fY Γ Q))) ^ 2
        ≤ (v (y - algebraMap K[X] S (C α)) ^ k) ^ 2 := pow_le_pow_left' hz 2
      _ = v (y - algebraMap K[X] S (C α)) ^ (k * 2) := (pow_mul _ _ _).symm
      _ ≤ v (y - algebraMap K[X] S (C α)) ^ (k + 1) :=
          pow_le_pow_right_of_le_one' hx1 (by omega)
      _ = v (algebraMap K[X] S (X - C u₀)) := hxm

/-- For a squarefree `Δ ∈ K[u]`: `v(Δ) ≥ v(u − u₀)`. -/
theorem le_val_of_squarefree (hv1 : ∀ s, v s ≤ 1) {Δ : K[X]} (hΔ : Squarefree Δ) {u₀ : K}
    (ht : v (algebraMap K[X] S (X - C u₀)) < 1) :
    v (algebraMap K[X] S (X - C u₀)) ≤ v (algebraMap K[X] S Δ) := by
  have hΔ0 : Δ ≠ 0 := hΔ.ne_zero
  have hm : Δ.rootMultiplicity u₀ ≤ 1 := by
    by_contra hcon
    have h2 : 2 ≤ Δ.rootMultiplicity u₀ := by omega
    have hdvd : (X - C u₀) ^ 2 ∣ Δ := (le_rootMultiplicity_iff hΔ0).1 h2
    rw [pow_two] at hdvd
    exact not_isUnit_X_sub_C u₀ (hΔ _ hdvd)
  have hfac := pow_mul_divByMonic_rootMultiplicity_eq Δ u₀
  have hc := eval_divByMonic_pow_rootMultiplicity_ne_zero u₀ hΔ0
  have hvc := val_algebraMap_eq_one v hv1 ht hc
  rw [← hfac, map_mul, map_mul, hvc, mul_one, map_pow, map_pow]
  interval_cases h : Δ.rootMultiplicity u₀
  · rw [pow_zero]; exact hv1 _
  · rw [pow_one]

end Val

/-! ## 3. The discriminant as a product over the roots -/
section Disc

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [IsDomain S] [Algebra R S]
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation S Γ₀)

/-- For a monic `f` that splits over `S`: `v(disc f) = ∏_y v(f'(y))`, the product over the
    roots of `f` in `S`. -/
theorem val_discr_eq_prod {f : R[X]} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (hsplit : (f.map (algebraMap R S)).Splits) :
    v (algebraMap R S f.discr) =
      ((f.map (algebraMap R S)).roots.map
        (fun y => v (eval y (derivative (f.map (algebraMap R S)))))).prod := by
  have hpm : (f.map (algebraMap R S)).Monic := hf.map _
  have hpdeg : 0 < (f.map (algebraMap R S)).natDegree := by rw [hf.natDegree_map]; exact hdeg
  have h1 := resultant_deriv (f := f.map (algebraMap R S))
    (natDegree_pos_iff_degree_pos.1 hpdeg)
  have h2 := resultant_eq_prod_eval (f.map (algebraMap R S))
    (derivative (f.map (algebraMap R S))) ((f.map (algebraMap R S)).natDegree - 1)
    (natDegree_derivative_le _) hsplit
  rw [h1, hpm.leadingCoeff, one_pow, one_mul, mul_one, discr_map_of_monic _ hf hdeg] at h2
  have h3 := congrArg v h2
  rw [map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_multiset_prod,
    Multiset.map_map] at h3
  exact h3

end Disc

/-! ## 4. At most two roots collide -/
section Collide

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

theorem prod_map_le_one {α : Type*} (M : Multiset α) (w : α → Γ₀) (hw : ∀ s, w s ≤ 1) :
    (M.map w).prod ≤ 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_one' (hw a) ih

theorem prod_le_of_three {α : Type*} {M : Multiset α} (w : α → Γ₀) (hw : ∀ s, w s ≤ 1)
    {a b c : α} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : (M.map w).prod ≤ w a * w b * w c := by
  obtain ⟨M1, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hb' : b ∈ M1 := (Multiset.mem_cons.1 hb).resolve_left (Ne.symm hab)
  obtain ⟨M2, rfl⟩ := Multiset.exists_cons_of_mem hb'
  have hc' : c ∈ M2 :=
    ((Multiset.mem_cons.1 ((Multiset.mem_cons.1 hc).resolve_left (Ne.symm hac))).resolve_left
      (Ne.symm hbc))
  obtain ⟨M3, rfl⟩ := Multiset.exists_cons_of_mem hc'
  simp only [Multiset.map_cons, Multiset.prod_cons]
  rw [show w a * (w b * (w c * (M3.map w).prod)) = w a * w b * w c * (M3.map w).prod by
    simp only [mul_assoc]]
  exact (mul_le_mul' le_rfl (prod_map_le_one M3 w hw)).trans (mul_one _).le

variable {K : Type*} [Field K] [IsAlgClosed K] {S : Type*} [CommRing S] [IsDomain S]
  [Algebra K[X] S] (v : Valuation S Γ₀)

/-- **No three roots are ramified.**  Under (H1) and `Δ` squarefree, no three distinct roots
    `y` of `Γ + uQ` have `v(f'(y)) < 1`. -/
theorem no_three_bad (hv1 : ∀ s, v s ≤ 1) {Γ Q : K[X]} (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) (h1 : IsCoprime Q Γ)
    (hsq : Squarefree (pencilDisc Γ Q)) {u₀ : K}
    (ht : v (algebraMap K[X] S (X - C u₀)) < 1) (hv0 : v (algebraMap K[X] S (X - C u₀)) ≠ 0)
    (hsplit : ((fY Γ Q).map (algebraMap K[X] S)).Splits) {a b c : S}
    (ha : a ∈ ((fY Γ Q).map (algebraMap K[X] S)).roots)
    (hb : b ∈ ((fY Γ Q).map (algebraMap K[X] S)).roots)
    (hc : c ∈ ((fY Γ Q).map (algebraMap K[X] S)).roots)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hva : v (eval a (derivative ((fY Γ Q).map (algebraMap K[X] S)))) < 1)
    (hvb : v (eval b (derivative ((fY Γ Q).map (algebraMap K[X] S)))) < 1)
    (hvc : v (eval c (derivative ((fY Γ Q).map (algebraMap K[X] S)))) < 1) : False := by
  have hm := fY_monic hΓ hdeg
  have hpos : 0 < (fY Γ Q).natDegree := by rw [fY_natDegree hΓ hdeg]; omega
  have hbad : ∀ y ∈ ((fY Γ Q).map (algebraMap K[X] S)).roots,
      v (eval y (derivative ((fY Γ Q).map (algebraMap K[X] S)))) < 1 →
      v (eval y (derivative ((fY Γ Q).map (algebraMap K[X] S)))) ^ 2 ≤
        v (algebraMap K[X] S (X - C u₀)) := by
    intro y hy hlt
    have hy0 : aeval y (fY Γ Q) = 0 := by
      rw [← eval_map_algebraMap]; exact isRoot_of_mem_roots hy
    have he : eval y (derivative ((fY Γ Q).map (algebraMap K[X] S))) =
        aeval y (derivative (fY Γ Q)) := by
      rw [derivative_map, eval_map_algebraMap]
    rw [he] at hlt ⊢
    rcases val_derivative_root v hv1 hΓ hdeg h1 ht hy0 with h | h
    · exact absurd h hlt.ne
    · exact h
  have hprod := val_discr_eq_prod v hm hpos hsplit
  rw [fY_discr] at hprod
  have hle := le_val_of_squarefree v hv1 hsq ht
  have hsq2 : v (algebraMap K[X] S (pencilDisc Γ Q)) ^ 2 ≤
      v (algebraMap K[X] S (X - C u₀)) * v (algebraMap K[X] S (X - C u₀)) *
        v (algebraMap K[X] S (X - C u₀)) := by
    rw [hprod, ← Multiset.prod_map_pow]
    refine (prod_le_of_three
      (fun y => v (eval y (derivative ((fY Γ Q).map (algebraMap K[X] S)))) ^ 2)
      (fun s => pow_le_one' (hv1 _) 2) ha hb hc hab hac hbc).trans ?_
    exact mul_le_mul' (mul_le_mul' (hbad a ha hva) (hbad b hb hvb)) (hbad c hc hvc)
  have h3 : v (algebraMap K[X] S (X - C u₀)) ^ 2 ≤
      v (algebraMap K[X] S (X - C u₀)) ^ 2 * v (algebraMap K[X] S (X - C u₀)) := by
    refine (pow_le_pow_left' hle 2).trans (hsq2.trans (le_of_eq ?_))
    rw [pow_two]
  have hpos2 : 0 < v (algebraMap K[X] S (X - C u₀)) ^ 2 := zero_lt_iff.2 (pow_ne_zero 2 hv0)
  have hlt : v (algebraMap K[X] S (X - C u₀)) ^ 2 * v (algebraMap K[X] S (X - C u₀)) <
      v (algebraMap K[X] S (X - C u₀)) ^ 2 * 1 := mul_lt_mul_of_pos_left ht hpos2
  rw [mul_one] at hlt
  exact absurd h3 (not_le.2 hlt)

/-- **At most one collision, abstract form.**  Let `S` be a domain over `K[u]` in which
    `Γ + uQ` splits, `m` a prime ideal of `S` containing `u − u₀`, and `v` a valuation on `S`
    with `v ≤ 1`, `v < 1` exactly on `m`, `v(u − u₀) ≠ 0`.  Under (H1) and `Δ` squarefree, the
    roots of `Γ + uQ` in `S` have at most one collision modulo `m`. -/
theorem ncard_rootSet_le_of_valuation (m : Ideal S) [m.IsPrime] (hv1 : ∀ s, v s ≤ 1)
    (hvm : ∀ s, v s < 1 ↔ s ∈ m) {Γ Q : K[X]} (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) (h1 : IsCoprime Q Γ)
    (hsq : Squarefree (pencilDisc Γ Q)) {u₀ : K}
    (hu₀ : algebraMap K[X] S (X - C u₀) ∈ m) (hv0 : v (algebraMap K[X] S (X - C u₀)) ≠ 0)
    (hsplit : ((fY Γ Q).map (algebraMap K[X] S)).Splits) :
    ((fY Γ Q).rootSet S).ncard ≤ ((fY Γ Q).rootSet (S ⧸ m)).ncard + 1 := by
  classical
  have hm := fY_monic hΓ hdeg
  have ht : v (algebraMap K[X] S (X - C u₀)) < 1 := (hvm _).2 hu₀
  have hfp : (fY Γ Q).map (algebraMap K[X] (S ⧸ m)) ≠ 0 := (hm.map _).ne_zero
  have hmem : ∀ a ∈ (fY Γ Q).rootSet S, a ∈ ((fY Γ Q).map (algebraMap K[X] S)).roots := by
    intro a ha
    have h := mem_rootSet'.1 ha
    rw [mem_roots h.1, IsRoot.def, eval_map_algebraMap]
    exact h.2
  -- a root colliding with another root is ramified
  have hcoll : ∀ a ∈ (fY Γ Q).rootSet S, ∀ b ∈ (fY Γ Q).rootSet S, a ≠ b → a - b ∈ m →
      v (eval a (derivative ((fY Γ Q).map (algebraMap K[X] S)))) < 1 := by
    intro a ha b hb hab hsub
    rw [hvm, hsplit.eval_root_derivative (hm.map _) (hmem a ha)]
    have hbmem : b ∈ ((fY Γ Q).map (algebraMap K[X] S)).roots.erase a :=
      (Multiset.mem_erase_of_ne (Ne.symm hab)).2 (hmem b hb)
    exact m.mem_of_dvd (Multiset.dvd_prod (Multiset.mem_map_of_mem (fun x => a - x) hbmem)) hsub
  let π : S →ₐ[K[X]] S ⧸ m := Ideal.Quotient.mkₐ K[X] m
  have hπ : ∀ x y : S, π x = π y → x - y ∈ m := fun x y h =>
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).1 h
  rw [← hsplit.image_rootSet_of_map_ne_zero π hfp, Set.ncard_le_ncard_image_add_one_iff]
  intro a ha b hb c hc d hd hab hcd hne hne'
  have hA := hcoll a ha b hb hne (hπ a b hab)
  have hB := hcoll b hb a ha (Ne.symm hne) (hπ b a hab.symm)
  have hC := hcoll c hc d hd hne' (hπ c d hcd)
  have hD := hcoll d hd c hc (Ne.symm hne') (hπ d c hcd.symm)
  have key : ∀ x ∈ (fY Γ Q).rootSet S,
      v (eval x (derivative ((fY Γ Q).map (algebraMap K[X] S)))) < 1 → x = a ∨ x = b := by
    intro x hx hX
    by_contra hcon
    push Not at hcon
    exact no_three_bad v hv1 hΓ hdeg h1 hsq ht hv0 hsplit (hmem a ha) (hmem b hb) (hmem x hx)
      hne (Ne.symm hcon.1) (Ne.symm hcon.2) hA hB hX
  rcases key c hc hC with rfl | rfl <;> rcases key d hd hD with rfl | rfl
  · exact absurd rfl hne'
  · rfl
  · exact Set.pair_comm _ _
  · exact absurd rfl hne'

end Collide

/-! ## 5. The integral closure `B` -/
section Closure

variable {K : Type*} [Field K] [IsAlgClosed K]

/-- A maximal ideal of `B` contains `u − u₀` for some `u₀ ∈ K`. -/
theorem exists_X_sub_C_mem (Γ Q : K[X]) (m : Ideal (B Γ Q)) [hmax : m.IsMaximal] :
    ∃ u₀ : K, algebraMap K[X] (B Γ Q) (X - C u₀) ∈ m := by
  have hP : (m.comap (algebraMap K[X] (B Γ Q))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m
  have hne : m.comap (algebraMap K[X] (B Γ Q)) ≠ ⊥ := by
    intro h
    rw [h] at hP
    exact Polynomial.not_isField K (Ring.isField_iff_maximal_bot.2 hP)
  obtain ⟨h, hmem, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hsplit : h.Splits := IsAlgClosed.splits h
  rw [hsplit.eq_prod_roots] at hmem
  rcases hP.isPrime.mem_or_mem hmem with hc | hprod
  · exfalso
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hc
      (isUnit_C.2 (isUnit_iff_ne_zero.2 (leadingCoeff_ne_zero.2 h0))))
  · obtain ⟨p, hp, hpm⟩ := (hP.isPrime.multiset_prod_mem_iff_exists_mem _).1 hprod
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.1 hp
    exact ⟨a, hpm⟩

omit [IsAlgClosed K] in
/-- `K[u] → B` is injective. -/
theorem algebraMap_B_injective (Γ Q : K[X]) :
    Function.Injective (algebraMap K[X] (B Γ Q)) := by
  intro a b hab
  have h : algebraMap K[X] (L Γ Q) a = algebraMap K[X] (L Γ Q) b := congrArg Subtype.val hab
  rw [IsScalarTower.algebraMap_apply K[X] (FractionRing K[X]) (L Γ Q),
    IsScalarTower.algebraMap_apply K[X] (FractionRing K[X]) (L Γ Q)] at h
  exact IsFractionRing.injective K[X] (FractionRing K[X])
    ((algebraMap (FractionRing K[X]) (L Γ Q)).injective h)

/-- **Step 2: at most one collision modulo every maximal ideal of `B`.**  For `K`
    algebraically closed, `Γ` monic, `deg Q < deg Γ`, (H1) `gcd(Q, Γ) = 1` and (H4) `Δ`
    squarefree: the roots of `Γ + uQ` in `B` have at most one collision modulo each maximal
    ideal `m` of `B`. -/
theorem ncard_rootSet_B_le {Γ Q : K[X]} (hΓ : Γ.Monic) (hdeg : Q.natDegree < Γ.natDegree)
    (h1 : IsCoprime Q Γ) (hsq : Squarefree (pencilDisc Γ Q)) (m : MaximalSpectrum (B Γ Q)) :
    ((fY Γ Q).rootSet (B Γ Q)).ncard ≤ ((fY Γ Q).rootSet (B Γ Q ⧸ m.asIdeal)).ncard + 1 := by
  haveI := isDedekindDomain_B hΓ hdeg hsq.ne_zero
  haveI := m.isMaximal
  obtain ⟨u₀, hu₀⟩ := exists_X_sub_C_mem Γ Q m.asIdeal
  have hne0 : algebraMap K[X] (B Γ Q) (X - C u₀) ≠ 0 := fun h =>
    X_sub_C_ne_zero u₀ (algebraMap_B_injective Γ Q (by rw [h, map_zero]))
  have hbot : m.asIdeal ≠ ⊥ := fun h => hne0 (by rw [h] at hu₀; exact hu₀)
  let w : IsDedekindDomain.HeightOneSpectrum (B Γ Q) := ⟨m.asIdeal, m.isMaximal.isPrime, hbot⟩
  exact ncard_rootSet_le_of_valuation w.intValuation m.asIdeal w.intValuation_le_one
    w.intValuation_lt_one_iff_mem hΓ hdeg h1 hsq hu₀ (w.intValuation_ne_zero _ hne0)
    (fY_splits_B hΓ hdeg)

open scoped Classical in
/-- **Local monodromy at a finite place is trivial or a transposition.**  Every element of
    the inertia group of a maximal ideal of `B` acts on the roots of `Γ + uQ` as the identity
    or as a transposition. -/
theorem inertia_eq_one_or_isSwap {Γ Q : K[X]} (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) (h1 : IsCoprime Q Γ)
    (hsq : Squarefree (pencilDisc Γ Q)) (m : MaximalSpectrum (B Γ Q)) (g : G Γ Q)
    (hg : g ∈ m.asIdeal.inertia (G Γ Q)) :
    MulAction.toPermHom (G Γ Q) ((fY Γ Q).rootSet (B Γ Q)) g = 1 ∨
      (MulAction.toPermHom (G Γ Q) ((fY Γ Q).rootSet (B Γ Q)) g).IsSwap :=
  haveI := m.isMaximal
  (fY_splits_B hΓ hdeg).toPermHom_apply_eq_one_or_isSwap_of_ncard_le_of_mem_inertia
    m.asIdeal (ncard_rootSet_B_le hΓ hdeg h1 hsq m) g hg

end Closure

end Mono
