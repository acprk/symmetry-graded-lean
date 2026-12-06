/-
  GapHyp.lean

  The hypotheses (H1)–(H4) of

    Theorem "Full monodromy of the folded pencil"

  of "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping", stated exactly as
  in the paper, and the theorems of `Monodromy.lean` / `Selection.lean` re-derived from them.

  `Monodromy.Hyp` has the field `h3 : Γ.natDegree - Q.natDegree ≤ 2`, whereas the paper's
  (H3) is "`p ∤ δ` and `deg Q ≥ 1`" with `δ = n' − deg Q`; and it takes the discriminant `Δ`
  as data together with the property `h4_branch`.  Neither (H3) implies the other, so no
  map `HypPaper → Monodromy.Hyp` exists in general.  The structure `HypPaper` below has

    `Γ` monic, `deg Q < n' = deg Γ`, `p > 3`,
    (H1) `gcd(Q, Γ) = 1`,
    (H2) `Q` squarefree,
    (H3) `p ∤ δ` and `deg Q ≥ 1`,
    (H4) `Δ = disc_Y(Γ + uQ)` squarefree of degree `2n' − 2 − (δ − 1)`,

  with `Δ` the constructed discriminant `DiscDegree.pencilDisc Γ Q` (so `h4_branch` and
  `Δ ≠ 0` are theorems, not fields).  No theorem of `Monodromy.lean`, `Selection.lean` or
  `DiscDegree.lean` uses the field `Monodromy.Hyp.h3`; each theorem that takes a
  `Monodromy.Hyp` is proved here from `HypPaper`, without `h3`:

  * `HypPaper.pencil_monic`, `HypPaper.pencil_natDegree`, `HypPaper.isCoprime_pencil`,
    `HypPaper.mem_branch`, `HypPaper.branch_card_le`, `HypPaper.squarefree_pencil_of_notMem`
        the six theorems of `Monodromy.lean` that take a `Monodromy.Hyp`.
  * `HypPaper.branch`, `HypPaper.disc_ne_zero`
        the fields `h4_branch` and `h4_ne` of `Monodromy.Hyp`, proved.
  * `HypPaper.branch_card_le_sharp`
        the branch locus has at most `2n' − 2 − (δ − 1)` points.
  * `HypPaper.generic_irreducible`
        the Transitivity step (`Monodromy.generic_irreducible`).
  * `HypPaper.Q_ne_zero`, `HypPaper.delta_pos`, `HypPaper.delta_lt`, `HypPaper.delta_ne_zero`
        what the paper's proof reads off (H3): `Q ≠ 0`, `1 ≤ δ < n'`, `δ ≠ 0` in `F_p`.
  * `HypPaper.monodromy`
        the conclusion of `Selection.monodromy_of_selection`, from `HypPaper`.
  * `hypPaper_of_selection`
        the counterpart of `Selection.hyp`: (H1) and monicity supplied by
        Lemma "Absence of the obstruction for r ≥ 3", the rest in the paper's form.
  * `HypPaper.toHyp`
        when moreover `δ ≤ 2`, a `Monodromy.Hyp` with `Δ = pencilDisc Γ Q`.
-/
import Mathlib
import SymmetryGraded.Monodromy
import SymmetryGraded.Selection
import SymmetryGraded.DiscDegree

namespace GapHyp

open Polynomial Monodromy DiscDegree DigitLattice
open scoped Polynomial.Bivariate

/-- The standing hypotheses of Theorem "Full monodromy of the folded pencil", as in the
    paper: `Γ ∈ F_p[Y]` monic of degree `n'`, `deg Q < n'`, `δ = n' − deg Q`, `p > 3`,
    `Δ(u) = disc_Y(Γ + uQ)`, and (H1)–(H4). -/
structure HypPaper (p : ℕ) [Fact p.Prime] (Γ Q : (ZMod p)[X]) : Prop where
  /-- `Γ` is monic. -/
  monic : Γ.Monic
  /-- `deg Q < deg Γ = n'`. -/
  degQ : Q.natDegree < Γ.natDegree
  /-- `p > 3`. -/
  p_gt : 3 < p
  /-- (H1) `gcd(Q, Γ) = 1`. -/
  h1 : IsCoprime Q Γ
  /-- (H2) `Q` is squarefree. -/
  h2 : Squarefree Q
  /-- (H3), first half: `p ∤ δ`, `δ = n' − deg Q`. -/
  h3_tame : ¬ p ∣ (Γ.natDegree - Q.natDegree)
  /-- (H3), second half: `deg Q ≥ 1`. -/
  h3_deg : 1 ≤ Q.natDegree
  /-- (H4) `Δ = disc_Y(Γ + uQ)` is squarefree. -/
  h4_sqf : Squarefree (pencilDisc Γ Q)
  /-- (H4) `Δ` has degree `2n' − 2 − (δ − 1)`. -/
  h4_deg : (pencilDisc Γ Q).natDegree =
    2 * Γ.natDegree - 2 - (Γ.natDegree - Q.natDegree - 1)

namespace HypPaper

variable {p : ℕ} [Fact p.Prime] {Γ Q : (ZMod p)[X]}

/-! ## What the paper's proof reads off (H3) -/

/-- `deg Q ≥ 1` gives `Q ≠ 0`. -/
theorem Q_ne_zero (H : HypPaper p Γ Q) : Q ≠ 0 := by
  intro h
  have h' := H.h3_deg
  rw [h, natDegree_zero] at h'
  omega

/-- `δ ≥ 1`. -/
theorem delta_pos (H : HypPaper p Γ Q) : 1 ≤ Γ.natDegree - Q.natDegree := by
  have := H.degQ
  omega

/-- `δ = n' − deg Q < n'` (used in the Generation step). -/
theorem delta_lt (H : HypPaper p Γ Q) : Γ.natDegree - Q.natDegree < Γ.natDegree := by
  have h1 := H.degQ
  have h2 := H.h3_deg
  omega

/-- The pole of `ψ = −Γ/Q` at infinity is tame: `δ ≠ 0` in `F_p`. -/
theorem delta_ne_zero (H : HypPaper p Γ Q) :
    ((Γ.natDegree - Q.natDegree : ℕ) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact H.h3_tame

/-! ## The fields of `Monodromy.Hyp` that are theorems here -/

/-- (`Monodromy.Hyp.h4_ne`.)  `Δ ≠ 0`. -/
theorem disc_ne_zero (H : HypPaper p Γ Q) : pencilDisc Γ Q ≠ 0 := H.h4_sqf.ne_zero

/-- (`Monodromy.Hyp.h4_branch`.)  The fibre over `c` is non-squarefree iff `Δ(c) = 0`. -/
theorem branch (H : HypPaper p Γ Q) (c : ZMod p) :
    ¬ Squarefree (pencil Γ Q c) ↔ (pencilDisc Γ Q).IsRoot c :=
  pencilDisc_isRoot_iff_not_squarefree H.monic H.degQ c

/-! ## The theorems of `Monodromy.lean` that take a `Monodromy.Hyp` -/

/-- (`Monodromy.Hyp.pencil_monic`.)  Every member of the pencil is monic. -/
theorem pencil_monic (H : HypPaper p Γ Q) (c : ZMod p) : (pencil Γ Q c).Monic :=
  Monodromy.pencil_monic H.monic H.degQ c

/-- (`Monodromy.Hyp.pencil_natDegree`.)  Every member of the pencil has degree `n'`. -/
theorem pencil_natDegree (H : HypPaper p Γ Q) (c : ZMod p) :
    (pencil Γ Q c).natDegree = Γ.natDegree :=
  Monodromy.pencil_natDegree H.degQ c

/-- (`Monodromy.Hyp.isCoprime_pencil`.)  Distinct members of the pencil are coprime. -/
theorem isCoprime_pencil (H : HypPaper p Γ Q) {c₁ c₂ : ZMod p} (hne : c₁ ≠ c₂) :
    IsCoprime (pencil Γ Q c₁) (pencil Γ Q c₂) :=
  Monodromy.isCoprime_pencil H.h1 hne

/-- (`Monodromy.Hyp.mem_branch`.)  The branch locus is contained in the root set of `Δ`. -/
theorem mem_branch (H : HypPaper p Γ Q) {c : ZMod p} (hc : ¬ Squarefree (pencil Γ Q c)) :
    c ∈ (pencilDisc Γ Q).roots.toFinset :=
  Multiset.mem_toFinset.mpr (mem_roots'.mpr ⟨H.disc_ne_zero, (H.branch c).mp hc⟩)

/-- The branch locus has at most `deg Δ = 2n' − 2 − (δ − 1)` points. -/
theorem branch_card_le_sharp (H : HypPaper p Γ Q) :
    (pencilDisc Γ Q).roots.toFinset.card ≤
      2 * Γ.natDegree - 2 - (Γ.natDegree - Q.natDegree - 1) := by
  calc (pencilDisc Γ Q).roots.toFinset.card
      ≤ Multiset.card (pencilDisc Γ Q).roots := Multiset.toFinset_card_le _
    _ ≤ (pencilDisc Γ Q).natDegree := card_roots' _
    _ = 2 * Γ.natDegree - 2 - (Γ.natDegree - Q.natDegree - 1) := H.h4_deg

/-- (`Monodromy.branch_card_le`.)  The branch locus has at most `2n' − 2` points. -/
theorem branch_card_le (H : HypPaper p Γ Q) :
    (pencilDisc Γ Q).roots.toFinset.card ≤ 2 * Γ.natDegree - 2 :=
  H.branch_card_le_sharp.trans (Nat.sub_le _ _)

/-- (`Monodromy.squarefree_pencil_of_notMem`.)  Off the branch locus the fibre is
    squarefree. -/
theorem squarefree_pencil_of_notMem (H : HypPaper p Γ Q) {c : ZMod p}
    (hc : c ∉ (pencilDisc Γ Q).roots.toFinset) : Squarefree (pencil Γ Q c) := by
  by_contra hcon
  exact hc (H.mem_branch hcon)

/-- (Transitivity step, `Monodromy.generic_irreducible`.)  `Γ + uQ` is irreducible over
    `F_p(u)`. -/
theorem generic_irreducible (H : HypPaper p Γ Q) :
    Irreducible ((Bivariate.swap (bipencil Γ Q)).map
        (algebraMap ((ZMod p)[X]) (FractionRing ((ZMod p)[X])))) :=
  Monodromy.generic_irreducible H.h1 H.Q_ne_zero H.monic H.degQ

/-- (The conclusion of `Selection.monodromy_of_selection`.)  Distinct members of the pencil
    are coprime, the branch locus has at most `2n' − 2` points, and every parameter off the
    branch locus gives a squarefree fibre. -/
theorem monodromy (H : HypPaper p Γ Q) :
    (∀ c₁ c₂ : ZMod p, c₁ ≠ c₂ → IsCoprime (pencil Γ Q c₁) (pencil Γ Q c₂)) ∧
      (pencilDisc Γ Q).roots.toFinset.card ≤ 2 * Γ.natDegree - 2 ∧
      (∀ c : ZMod p, c ∉ (pencilDisc Γ Q).roots.toFinset → Squarefree (pencil Γ Q c)) :=
  ⟨fun _ _ hne => H.isCoprime_pencil hne, H.branch_card_le,
    fun _ hc => H.squarefree_pencil_of_notMem hc⟩

/-- When moreover `δ ≤ 2` (the field `h3` of `Monodromy.Hyp`), the paper's hypotheses give a
    `Monodromy.Hyp` whose discriminant is the constructed `pencilDisc Γ Q`. -/
noncomputable def toHyp (H : HypPaper p Γ Q) (hδ : Γ.natDegree - Q.natDegree ≤ 2) :
    Monodromy.Hyp Γ Q where
  monic := H.monic
  degQ := H.degQ
  h1 := H.h1
  h2 := H.h2
  h3 := hδ
  Δ := pencilDisc Γ Q
  h4_ne := H.disc_ne_zero
  h4_deg := H.h4_deg
  h4_sqf := H.h4_sqf
  h4_branch := H.branch

@[simp] theorem toHyp_Δ (H : HypPaper p Γ Q) (hδ : Γ.natDegree - Q.natDegree ≤ 2) :
    (H.toHyp hδ).Δ = pencilDisc Γ Q := rfl

end HypPaper

/-! ## The counterpart of `Selection.hyp` -/

/-- **The paper's hypotheses with (H1) discharged.**  For the paper's instance — `A` of exact
    order `r ≥ 3`, a swap-stable region containing the origin on which `φ_A` is injective, pad
    points off the roots of `Q`, `Γ` the vanishing polynomial of the padded folded support —
    monicity of `Γ` and (H1) are proved (Lemma "Absence of the obstruction for `r ≥ 3`"), and
    `HypPaper` is assembled from `p > 3`, `deg Q < n'`, (H2), (H3) and (H4) in the paper's
    form. -/
theorem hypPaper_of_selection {p : ℕ} [Fact p.Prime] {A : ZMod p} {r : ℕ} (hAr : A ^ r = 1)
    (hord : ∀ j, 0 < j → j < r → A ^ j ≠ 1) (hr : 3 ≤ r)
    {T : Finset (ℤ × ℤ)} (hswap : ∀ v ∈ T, (v.2, v.1) ∈ T) (h0 : ((0 : ℤ), (0 : ℤ)) ∈ T)
    (hinj : Set.InjOn (phi A) T) {P Q : (ZMod p)[X]}
    (hfact : P = C (1 - A ^ 2)⁻¹ * X + X ^ (r - 1) * expand (ZMod p) r Q)
    (hinterp : ∀ v ∈ T, P.eval (phi A v) = (v.2 : ZMod p))
    (Z : Finset (ZMod p)) (hZ : ∀ z ∈ Z, Q.eval z ≠ 0)
    {Γ : (ZMod p)[X]} (hΓ : Γ = ∏ y ∈ Selection.foldedSupport A r T ∪ Z, (X - C y))
    (hp : 3 < p) (degQ : Q.natDegree < Γ.natDegree) (h2 : Squarefree Q)
    (h3_tame : ¬ p ∣ (Γ.natDegree - Q.natDegree)) (h3_deg : 1 ≤ Q.natDegree)
    (h4_sqf : Squarefree (pencilDisc Γ Q))
    (h4_deg : (pencilDisc Γ Q).natDegree =
      2 * Γ.natDegree - 2 - (Γ.natDegree - Q.natDegree - 1)) :
    HypPaper p Γ Q where
  monic := by
    subst hΓ
    exact monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  degQ := degQ
  p_gt := hp
  h1 := Selection.hyp_h1 hAr hord hr hswap h0 hinj hfact hinterp Z hZ hΓ
  h2 := h2
  h3_tame := h3_tame
  h3_deg := h3_deg
  h4_sqf := h4_sqf
  h4_deg := h4_deg

end GapHyp
