/-
  MonoSetup.lean

  Step 1 of the formalisation of Theorem "Full monodromy of the folded pencil"
  (Appendix "Selection of the pencil"): the objects of the theorem.

  For a field `K` and `Γ, Q ∈ K[Y]`:

  * `Mono.fY Γ Q`      the pencil `Γ(Y) + u·Q(Y)` as a polynomial in `Y` over `K[u]`
                       (`Bivariate.swap (Monodromy.bipencil Γ Q)`, as in `DiscDegree.lean`);
  * `Mono.fF Γ Q`      the same polynomial over the rational function field
                       `K(u) = FractionRing K[X]`;
  * `Mono.L Γ Q`       a splitting field of `fF Γ Q` over `K(u)`;
  * `Mono.B Γ Q`       the integral closure of `K[u]` in `L`;
  * `Mono.G Γ Q`       the Galois group `L ≃ₐ[K(u)] L`.

  Proved, with no unproved placeholder:

  * `fY_monic`, `fY_natDegree`, `fY_ne_zero`, `fY_discr`
  * `fY_splits_B`       `Γ + uQ` splits into linear factors over `B` (its roots are integral);
  * the action of `G` on `B` is by `K[u]`-algebra automorphisms (`MulSemiringAction` comes
    from Mathlib, `SMulCommClass (G) K[u] L` is the instance below);
  * `isPretransitive`   (H1) ⟹ `G` is transitive on the roots of `Γ + uQ` in `B`
                        (from `Monodromy.generic_irreducible`);
  * `fF_separable`      `Δ = disc_Y(Γ + uQ) ≠ 0` ⟹ `Γ + uQ` is separable over `K(u)`;
  * `isGalois`, `isDedekindDomain_B`
                        then `L / K(u)` is Galois and `B` is a Dedekind domain;
  * `card_rootSet_B`    then `Γ + uQ` has exactly `n' = deg Γ` roots in `B`.
-/
import Mathlib
import SymmetryGraded.Monodromy
import SymmetryGraded.DiscDegree

namespace Mono

open Polynomial Monodromy DiscDegree
open scoped Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- The pencil `Γ(Y) + u·Q(Y)` as a polynomial in `Y` with coefficients in `K[u]`. -/
noncomputable def fY (Γ Q : K[X]) : K[X][X] := Bivariate.swap (bipencil Γ Q)

theorem fY_eq (Γ Q : K[X]) : fY Γ Q = Γ.map C + C X * Q.map C := swap_bipencil Γ Q

theorem fY_monic {Γ Q : K[X]} (hΓ : Γ.Monic) (hdeg : Q.natDegree < Γ.natDegree) :
    (fY Γ Q).Monic := swap_bipencil_monic hΓ hdeg

theorem fY_natDegree {Γ Q : K[X]} (hΓ : Γ.Monic) (hdeg : Q.natDegree < Γ.natDegree) :
    (fY Γ Q).natDegree = Γ.natDegree := natDegree_swap_bipencil hΓ hdeg

theorem fY_ne_zero {Γ Q : K[X]} (hΓ : Γ.Monic) (hdeg : Q.natDegree < Γ.natDegree) :
    fY Γ Q ≠ 0 := (fY_monic hΓ hdeg).ne_zero

/-- The discriminant of `Γ + uQ` in `Y` is `DiscDegree.pencilDisc Γ Q`. -/
theorem fY_discr (Γ Q : K[X]) : (fY Γ Q).discr = pencilDisc Γ Q := rfl

/-- The pencil `Γ + uQ` over the rational function field `K(u)`. -/
noncomputable def fF (Γ Q : K[X]) : (FractionRing K[X])[X] :=
  (fY Γ Q).map (algebraMap K[X] (FractionRing K[X]))

/-- A splitting field of `Γ + uQ` over `K(u)`. -/
abbrev L (Γ Q : K[X]) : Type _ := (fF Γ Q).SplittingField

/-- The integral closure of `K[u]` in the splitting field. -/
abbrev B (Γ Q : K[X]) : Type _ := integralClosure K[X] (L Γ Q)

/-- The Galois group of `Γ + uQ` over `K(u)`. -/
abbrev G (Γ Q : K[X]) : Type _ := L Γ Q ≃ₐ[FractionRing K[X]] L Γ Q

/-- Automorphisms of the splitting field over `K(u)` commute with the `K[u]`-action. -/
instance smulCommClass (Γ Q : K[X]) : SMulCommClass (G Γ Q) K[X] (L Γ Q) where
  smul_comm g r x := by
    rw [← algebraMap_smul (FractionRing K[X]) r x,
      ← algebraMap_smul (FractionRing K[X]) r (g • x)]
    exact smul_comm g _ x

theorem fF_monic {Γ Q : K[X]} (hΓ : Γ.Monic) (hdeg : Q.natDegree < Γ.natDegree) :
    (fF Γ Q).Monic := (fY_monic hΓ hdeg).map _

theorem map_fY_L (Γ Q : K[X]) :
    (fY Γ Q).map (algebraMap K[X] (L Γ Q)) =
      (fF Γ Q).map (algebraMap (FractionRing K[X]) (L Γ Q)) := by
  show _ = Polynomial.map (algebraMap (FractionRing K[X]) (L Γ Q))
    (Polynomial.map (algebraMap K[X] (FractionRing K[X])) (fY Γ Q))
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

/-- `Γ + uQ` splits over `L`. -/
theorem fY_splits_L (Γ Q : K[X]) : ((fY Γ Q).map (algebraMap K[X] (L Γ Q))).Splits := by
  rw [map_fY_L]
  exact SplittingField.splits (fF Γ Q)

/-- **`Γ + uQ` splits over `B`**: it is monic in `Y` over `K[u]`, so its roots in the
    splitting field are integral over `K[u]`. -/
theorem fY_splits_B {Γ Q : K[X]} (hΓ : Γ.Monic) (hdeg : Q.natDegree < Γ.natDegree) :
    ((fY Γ Q).map (algebraMap K[X] (B Γ Q))).Splits := by
  have hm := fY_monic hΓ hdeg
  have hmap : ((fY Γ Q).map (algebraMap K[X] (B Γ Q))).map (algebraMap (B Γ Q) (L Γ Q)) =
      (fY Γ Q).map (algebraMap K[X] (L Γ Q)) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  refine Splits.of_splits_map_of_injective (i := algebraMap (B Γ Q) (L Γ Q))
    Subtype.val_injective ?_ ?_
  · rw [hmap]
    exact fY_splits_L Γ Q
  · intro a ha
    rw [hmap, mem_roots', IsRoot.def, eval_map_algebraMap] at ha
    exact ⟨⟨a, fY Γ Q, hm, by rw [← aeval_def]; exact ha.2⟩, rfl⟩

/-- **(H1) ⟹ transitivity.**  The Galois group is transitive on the roots of `Γ + uQ` in
    `B`, because `Γ + uQ` is irreducible over `K(u)`. -/
theorem isPretransitive {Γ Q : K[X]} (h1 : IsCoprime Q Γ) (hQ : Q ≠ 0) (hΓ : Γ.Monic)
    (hdeg : Q.natDegree < Γ.natDegree) :
    MulAction.IsPretransitive (G Γ Q) ((fY Γ Q).rootSet (B Γ Q)) := by
  have hirr : Irreducible (fF Γ Q) := generic_irreducible h1 hQ hΓ hdeg
  have hroot : ∀ x : (fY Γ Q).rootSet (B Γ Q),
      aeval ((x : B Γ Q) : L Γ Q) (fF Γ Q) = 0 := by
    intro x
    have hx := (mem_rootSet'.1 x.2).2
    show aeval ((x : B Γ Q) : L Γ Q)
      (Polynomial.map (algebraMap K[X] (FractionRing K[X])) (fY Γ Q)) = 0
    rw [aeval_map_algebraMap]
    have h := aeval_algebraMap_apply (L Γ Q) (x : B Γ Q) (fY Γ Q)
    rw [hx, map_zero] at h
    exact h
  refine ⟨fun x y => ?_⟩
  have hmin : fF Γ Q = minpoly (FractionRing K[X]) ((x : B Γ Q) : L Γ Q) :=
    minpoly.eq_of_irreducible_of_monic hirr (hroot x) (fF_monic hΓ hdeg)
  have halg : IsAlgebraic (FractionRing K[X]) ((x : B Γ Q) : L Γ Q) :=
    Algebra.IsAlgebraic.isAlgebraic _
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' halg
    (x := ((y : B Γ Q) : L Γ Q)) (by rw [← hmin]; exact hroot y)
  exact ⟨σ, Subtype.ext (Subtype.ext hσ)⟩

/-- **`Δ ≠ 0` ⟹ separability.**  If the discriminant `Δ = disc_Y(Γ + uQ)` is nonzero, then
    `Γ + uQ` is separable over `K(u)`. -/
theorem fF_separable {Γ Q : K[X]} (hΓ : Γ.Monic) (hdeg : Q.natDegree < Γ.natDegree)
    (hΔ : pencilDisc Γ Q ≠ 0) : (fF Γ Q).Separable := by
  have hm := fY_monic hΓ hdeg
  have hpos : 0 < (fY Γ Q).natDegree := by rw [fY_natDegree hΓ hdeg]; omega
  by_contra h
  have h0 := (discr_eq_zero_iff_not_separable (fF_monic hΓ hdeg)
    (by rw [fF, hm.natDegree_map]; exact hpos)).2 h
  rw [fF, discr_map_of_monic _ hm hpos, fY_discr] at h0
  exact hΔ ((FaithfulSMul.algebraMap_injective K[X] (FractionRing K[X])) (by rw [h0, map_zero]))

/-- If `Δ ≠ 0`, the splitting field is Galois over `K(u)`. -/
theorem isGalois {Γ Q : K[X]} (hΓ : Γ.Monic) (hdeg : Q.natDegree < Γ.natDegree)
    (hΔ : pencilDisc Γ Q ≠ 0) : IsGalois (FractionRing K[X]) (L Γ Q) :=
  IsGalois.of_separable_splitting_field (p := fF Γ Q) (fF_separable hΓ hdeg hΔ)

/-- If `Δ ≠ 0`, the integral closure `B` of `K[u]` in the splitting field is a Dedekind
    domain. -/
theorem isDedekindDomain_B {Γ Q : K[X]} (hΓ : Γ.Monic) (hdeg : Q.natDegree < Γ.natDegree)
    (hΔ : pencilDisc Γ Q ≠ 0) : IsDedekindDomain (B Γ Q) := by
  haveI := isGalois hΓ hdeg hΔ
  exact integralClosure.isDedekindDomain K[X] (FractionRing K[X]) (L Γ Q)

/-- If `Δ ≠ 0`, the pencil `Γ + uQ` has exactly `n' = deg Γ` distinct roots in `B`. -/
theorem card_rootSet_B {Γ Q : K[X]} (hΓ : Γ.Monic) (hdeg : Q.natDegree < Γ.natDegree)
    (hΔ : pencilDisc Γ Q ≠ 0) : ((fY Γ Q).rootSet (B Γ Q)).ncard = Γ.natDegree := by
  classical
  have hm := fY_monic hΓ hdeg
  have hsplit := fY_splits_B hΓ hdeg
  have hsepL : ((fY Γ Q).map (algebraMap K[X] (L Γ Q))).Separable := by
    rw [map_fY_L]
    exact (fF_separable hΓ hdeg hΔ).map
  have hnodup : ((fY Γ Q).map (algebraMap K[X] (B Γ Q))).roots.Nodup := by
    have h1 : (((fY Γ Q).map (algebraMap K[X] (B Γ Q))).map
        (algebraMap (B Γ Q) (L Γ Q))).roots.Nodup := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      exact nodup_roots hsepL
    rw [hsplit.roots_map_of_injective (i := algebraMap (B Γ Q) (L Γ Q))
      Subtype.val_injective] at h1
    exact Multiset.Nodup.of_map _ h1
  rw [rootSet_def, Set.ncard_coe_finset, aroots_def, Multiset.toFinset_card_of_nodup hnodup,
    ← hsplit.natDegree_eq_card_roots, hm.natDegree_map, fY_natDegree hΓ hdeg]

end Mono
