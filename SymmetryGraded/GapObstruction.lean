/-
  GapObstruction.lean

  Formal verification (Lean 4 + Mathlib) of

    Theorem "Obstruction for the direct coset at r = 2"
    (Appendix "The obstruction at r = 2 and its repair")

  of "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping", with the
  hypotheses that `CosetObstruction.lean` assumes (`Γ = g·Γ₁`, `Γ₁(a) ≠ 0`, `π` fixes
  `Y − a`, `π^d = 1`) derived for the paper's objects.  The setting is exactly the paper's:

  * `p` prime, `A : ZMod p`, `B : ℕ`, the box `[−B, B]²`, `φ_A` injective on the box
    (`A` is `B`-injective);
  * the odd filter `P = X·Q(X²)` interpolates the low digit on the box;
  * `Γ = ∏_{y ∈ S_A^{(2)}} (Y − y) · ∏_{z ∈ Z} (Y − z)` is the vanishing polynomial of the
    folded support `S_A^{(2)} = {x² : x ∈ S_A \ {0}}` (`Selection.foldedSupport`), padded by a
    finite set `Z` of pad points lying off the folded support;
  * `g = ∏_{η=1}^{B} (Y − (ηA)²)`;
  * "norm form" is `Monodromy.IsNormForm p d`, the Frobenius orbit product over
    `GaloisField p d`.

  With no unproved placeholders:

  * `A_ne_zero`, `two_mul_lt`
        `B`-injectivity on the box gives `A ≠ 0` (for `B ≥ 1`) and `2B < p`.
  * `g_eq_prod_gRoots`, `isRoot_g_iff`, `card_gRoots`
        `g` is the vanishing polynomial of its `B` distinct roots `(ηA)²`.
  * `g_dvd_Q`, `g_dvd_Gamma`, `g_dvd_coset`
        (Theorem, first claim)  `g ∣ Q`, `g ∣ Γ`, and `g` divides every member
        `Q + Γ·H` of the coset.
  * `Gamma_eq`, `eval_Gamma1_ne_zero`, `eval_quot_ne_zero`
        `Γ = g·Γ₁` with `Γ₁(a) ≠ 0` at every root `a` of `g`: derived, not assumed.
  * `rootMultiplicity_ge_of_isNormForm`
        a root in `F_p` of a norm form over `F_{p^d}` has multiplicity `≥ d`.
  * `span_condition`, `scalar_eq`
        (Theorem, the `B` conditions)  `Q + cΓ` a norm form at `d ≥ 2` forces
        `c = −Q₁(a)/Γ₁(a)` for every root `a` of `g`.
  * `no_norm_form`, `no_norm_form_pencil`, `no_norm_form_of_pairwise_distinct`
        (Theorem, conclusion)  when two of the values differ, no member `Q + cΓ` of the
        direct coset, and no member `Γ + uQ` of the pencil searched by the construction
        algorithm, is a norm form at any `d ≥ 2`.
  * `obstruction_r2`
        the statement of the theorem in one piece.
-/
import Mathlib
import SymmetryGraded.Lattice
import SymmetryGraded.CosetObstruction
import SymmetryGraded.Selection

namespace GapObstruction

open Polynomial DigitLattice

variable {p : ℕ} [Fact p.Prime]

/-! ## 1. The objects -/

/-- The roots `(ηA)²`, `1 ≤ η ≤ B`, of the fixed divisor. -/
noncomputable def gRoots (A : ZMod p) (B : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 1 B).image (fun η : ℕ => ((η : ZMod p) * A) ^ 2)

/-- The fixed divisor `g(Y) = ∏_{η=1}^{B} (Y − (ηA)²)`. -/
noncomputable def g (A : ZMod p) (B : ℕ) : (ZMod p)[X] :=
  ∏ η ∈ Finset.Icc 1 B, (X - C (((η : ZMod p) * A) ^ 2))

/-- The vanishing polynomial `Γ` of the folded support of the box at `r = 2`, padded by the
    pad points `Z`. -/
noncomputable def Gamma (A : ZMod p) (B : ℕ) (Z : Finset (ZMod p)) : (ZMod p)[X] :=
  (∏ y ∈ Selection.foldedSupport A 2 (box (B : ℤ)), (X - C y)) * ∏ z ∈ Z, (X - C z)

/-- The cofactor `Γ₁ = Γ / g`, written out. -/
noncomputable def Gamma1 (A : ZMod p) (B : ℕ) (Z : Finset (ZMod p)) : (ZMod p)[X] :=
  (∏ y ∈ Selection.foldedSupport A 2 (box (B : ℤ)) \ gRoots A B, (X - C y)) *
    ∏ z ∈ Z, (X - C z)

/-! ## 2. Consequences of `B`-injectivity -/

/-- `B`-injectivity on the box with `B ≥ 1` forces `A ≠ 0`. -/
theorem A_ne_zero {A : ZMod p} {B : ℕ} (hB : 1 ≤ B)
    (hinj : Set.InjOn (phi A) (box (B : ℤ))) : A ≠ 0 := by
  intro hA
  have h1 : ((1 : ℤ), (0 : ℤ)) ∈ box (B : ℤ) := by
    rw [mem_box]; simp only [abs_le]; omega
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ box (B : ℤ) := by
    rw [mem_box]; simp only [abs_le]; omega
  have h := hinj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h0) (by simp [phi, hA])
  have h3 : (1 : ℤ) = 0 := congrArg Prod.fst h
  omega

/-- `B`-injectivity on the box forces `2B < p`. -/
theorem two_mul_lt {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ))) :
    2 * B < p := by
  by_contra hcon
  have hp := (Fact.out : p.Prime).pos
  have h1 : ((0 : ℤ), (B : ℤ)) ∈ box (B : ℤ) := by
    rw [mem_box]; simp only [abs_le]; omega
  have h2 : ((0 : ℤ), (B : ℤ) - (p : ℤ)) ∈ box (B : ℤ) := by
    rw [mem_box]; simp only [abs_le]; omega
  have h := hinj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) (by simp [phi])
  have h3 : (B : ℤ) = (B : ℤ) - (p : ℤ) := congrArg Prod.snd h
  omega

/-- `ηA ≠ 0` for `1 ≤ η ≤ B`. -/
theorem natCast_mul_ne_zero {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    {η : ℕ} (hη : η ∈ Finset.Icc 1 B) : (η : ZMod p) * A ≠ 0 := by
  rw [Finset.mem_Icc] at hη
  have hB := two_mul_lt hinj
  apply mul_ne_zero _ (A_ne_zero (by omega) hinj)
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have := Nat.le_of_dvd (by omega) h
  omega

/-! ## 3. The fixed divisor -/

/-- `g` is the vanishing polynomial of the set of its roots: the `B` points `(ηA)²` are
    pairwise distinct. -/
theorem g_eq_prod_gRoots {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ))) :
    g A B = ∏ y ∈ gRoots A B, (X - C y) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp [g, gRoots]
  · unfold g gRoots
    rw [Finset.prod_image]
    intro x hx y hy h
    exact Obstruction.sq_injective_zmod p A (A_ne_zero hB hinj) B (two_mul_lt hinj)
      x (by simpa using hx) y (by simpa using hy) h

/-- The fixed divisor has exactly `B` roots. -/
theorem card_gRoots {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ))) :
    (gRoots A B).card = B := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp [gRoots]
  · unfold gRoots
    rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro x hx y hy h
      exact Obstruction.sq_injective_zmod p A (A_ne_zero hB hinj) B (two_mul_lt hinj)
        x (by simpa using hx) y (by simpa using hy) h

theorem g_monic (A : ZMod p) (B : ℕ) : (g A B).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem g_ne_zero (A : ZMod p) (B : ℕ) : g A B ≠ 0 := (g_monic A B).ne_zero

/-- The roots of `g` are exactly the points `(ηA)²`, `1 ≤ η ≤ B`. -/
theorem isRoot_g_iff {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    {a : ZMod p} : (g A B).IsRoot a ↔ a ∈ gRoots A B := by
  rw [g_eq_prod_gRoots hinj, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨y, hy, h⟩
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h
    rw [h]; exact hy
  · intro ha
    exact ⟨a, ha, by simp⟩

/-- (Theorem "Obstruction", the fixed divisor.)  `g ∣ Q` for the odd filter `P = X·Q(X²)`
    interpolating the low digit on a box on which `A` is `B`-injective. -/
theorem g_dvd_Q {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    {Q : (ZMod p)[X]}
    (hinterp : ∀ v ∈ box (B : ℤ),
      (X * expand (ZMod p) 2 Q).eval (phi A v) = (v.2 : ZMod p)) :
    g A B ∣ Q := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp [g]
  · refine Obstruction.fixed_divisor_box p A (A_ne_zero hB hinj) B (two_mul_lt hinj) Q ?_
    intro η hη
    have hv : ((η : ℤ), (0 : ℤ)) ∈ box (B : ℤ) := by
      rw [Finset.mem_Icc] at hη
      rw [mem_box]; simp only [abs_le]; omega
    have h := hinterp _ hv
    simpa [phi] using h

/-- Every root of `g` is a point of the folded support: `(ηA)² = φ_A(η, 0)²`. -/
theorem gRoots_subset {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ))) :
    gRoots A B ⊆ Selection.foldedSupport A 2 (box (B : ℤ)) := by
  intro a ha
  obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp ha
  have hne := natCast_mul_ne_zero hinj hη
  rw [Selection.mem_foldedSupport]
  refine ⟨((η : ℤ), (0 : ℤ)), ?_, ?_, ?_⟩
  · rw [Finset.mem_Icc] at hη
    rw [mem_box]; simp only [abs_le]; omega
  · simpa [phi] using hne
  · simp [phi]

/-- **`Γ = g·Γ₁`, derived.**  The folded support points are distinct and contain the roots
    of `g`. -/
theorem Gamma_eq {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    (Z : Finset (ZMod p)) : Gamma A B Z = g A B * Gamma1 A B Z := by
  rw [g_eq_prod_gRoots hinj, Gamma, Gamma1, ← Finset.prod_sdiff (gRoots_subset hinj)]
  ring

/-- (Theorem "Obstruction", the fixed divisor.)  `g ∣ Γ`. -/
theorem g_dvd_Gamma {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    (Z : Finset (ZMod p)) : g A B ∣ Gamma A B Z :=
  ⟨_, Gamma_eq hinj Z⟩

/-- (Theorem "Obstruction", first claim.)  `g` divides every member of `Q + (Γ)`. -/
theorem g_dvd_coset {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    {Q : (ZMod p)[X]}
    (hinterp : ∀ v ∈ box (B : ℤ),
      (X * expand (ZMod p) 2 Q).eval (phi A v) = (v.2 : ZMod p))
    (Z : Finset (ZMod p)) (H : (ZMod p)[X]) : g A B ∣ Q + Gamma A B Z * H :=
  dvd_add (g_dvd_Q hinj hinterp) ((g_dvd_Gamma hinj Z).mul_right H)

/-- **`Γ₁(a) ≠ 0` at every root `a` of `g`, derived.**  The folded support points are
    distinct and the pad points lie off the folded support, so `a` is a simple root of `Γ`. -/
theorem eval_Gamma1_ne_zero {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    {Z : Finset (ZMod p)}
    (hZ : Disjoint (Selection.foldedSupport A 2 (box (B : ℤ))) Z)
    {a : ZMod p} (ha : a ∈ gRoots A B) : (Gamma1 A B Z).eval a ≠ 0 := by
  rw [Gamma1, eval_mul, eval_prod, eval_prod]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun y hy => ?_)
    (Finset.prod_ne_zero_iff.mpr fun z hz => ?_)
  · rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    rintro rfl
    exact (Finset.mem_sdiff.mp hy).2 ha
  · rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    rintro rfl
    exact Finset.disjoint_left.mp hZ (gRoots_subset hinj ha) hz

/-- The same for any cofactor: if `Γ = g·Γ₁` then `Γ₁(a) ≠ 0` at every root `a` of `g`. -/
theorem eval_quot_ne_zero {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    {Z : Finset (ZMod p)}
    (hZ : Disjoint (Selection.foldedSupport A 2 (box (B : ℤ))) Z)
    {Γ₁ : (ZMod p)[X]} (hΓ : Gamma A B Z = g A B * Γ₁)
    {a : ZMod p} (ha : a ∈ gRoots A B) : Γ₁.eval a ≠ 0 := by
  have h : Γ₁ = Gamma1 A B Z :=
    mul_left_cancel₀ (g_ne_zero A B) (hΓ.symm.trans (Gamma_eq hinj Z))
  rw [h]
  exact eval_Gamma1_ne_zero hinj hZ ha

/-! ## 4. Roots of norm forms -/

/-- A norm form is nonzero. -/
theorem isNormForm_ne_zero {d : ℕ} {F : (ZMod p)[X]} (h : Monodromy.IsNormForm p d F) :
    F ≠ 0 := by
  obtain ⟨Cp, hC, hmap⟩ := h
  intro h0
  rw [h0, Polynomial.map_zero] at hmap
  exact NormCriterion.orbProd_ne_zero _ d hC hmap.symm

/-- (Norm criterion, `m_h = 1`.)  A root `a ∈ F_p` of a norm form over `F_{p^d}` has
    multiplicity at least `d`. -/
theorem rootMultiplicity_ge_of_isNormForm {d : ℕ} (hd : d ≠ 0) {F : (ZMod p)[X]}
    (hF : Monodromy.IsNormForm p d F) {a : ZMod p} (ha : F.IsRoot a) :
    d ≤ F.rootMultiplicity a := by
  have hF0 := isNormForm_ne_zero hF
  obtain ⟨Cp, hC, hmap⟩ := hF
  set σ : GaloisField p d ≃ₐ[ZMod p] GaloisField p d := NormCriterion.frob with hσ
  have hσd : σ ^ d = 1 := by
    have h := NormCriterion.frob_pow_finrank (K := ZMod p) (L := GaloisField p d)
    rwa [NormCriterion.finrank_galoisField p d hd] at h
  have hπd : NormCriterion.act σ ^ d = 1 := NormCriterion.act_pow_eq_one σ hσd
  have hfix : NormCriterion.act σ (X - C (algebraMap (ZMod p) (GaloisField p d) a)) =
      X - C (algebraMap (ZMod p) (GaloisField p d) a) := by
    have h := NormCriterion.act_map_algebraMap σ (X - C a : (ZMod p)[X])
    simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using h
  have hinj : Function.Injective (algebraMap (ZMod p) (GaloisField p d)) :=
    (algebraMap (ZMod p) (GaloisField p d)).injective
  have hF0' : F.map (algebraMap (ZMod p) (GaloisField p d)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr hF0
  have hroot : (F.map (algebraMap (ZMod p) (GaloisField p d))).IsRoot
      (algebraMap (ZMod p) (GaloisField p d) a) := ha.map
  have h := Obstruction.rootMultiplicity_orbProd_ge (NormCriterion.act σ) hfix hπd hmap hF0'
    hroot
  rwa [← eq_rootMultiplicity_map hinj a] at h

/-! ## 5. The `B` conditions on one scalar -/

section Conditions
variable {A : ZMod p} {B : ℕ} {Z : Finset (ZMod p)} {Q Q₁ Γ₁ : (ZMod p)[X]}

/-- (Theorem "Obstruction", multiplicity.)  Let `Q = g·Q₁` and `Γ = g·Γ₁`.  If a member
    `sQ + tΓ` of the span of `Q` and `Γ` is a norm form at `d ≥ 2`, then
    `s·Q₁(a) + t·Γ₁(a) = 0` at every root `a` of `g`. -/
theorem span_condition (hinj : Set.InjOn (phi A) (box (B : ℤ))) {d : ℕ} (hd2 : 2 ≤ d)
    (hQ : Q = g A B * Q₁) (hΓ : Gamma A B Z = g A B * Γ₁) {a : ZMod p}
    (ha : a ∈ gRoots A B) {s t : ZMod p}
    (hN : Monodromy.IsNormForm p d (C s * Q + C t * Gamma A B Z)) :
    s * Q₁.eval a + t * Γ₁.eval a = 0 := by
  have hF0 := isNormForm_ne_zero hN
  have hsplit : C s * Q + C t * Gamma A B Z = g A B * (C s * Q₁ + C t * Γ₁) := by
    rw [hΓ, hQ]; ring
  have hga : (g A B).eval a = 0 := (isRoot_g_iff hinj).mpr ha
  have hroot : (C s * Q + C t * Gamma A B Z).IsRoot a := by
    rw [IsRoot.def, hsplit, eval_mul, hga, zero_mul]
  have hmult := rootMultiplicity_ge_of_isNormForm (by omega) hN hroot
  rw [hsplit] at hF0 hmult
  rw [rootMultiplicity_mul hF0, g_eq_prod_gRoots hinj,
    Obstruction.rootMultiplicity_prod_X_sub_C _ ha] at hmult
  have hfac0 : C s * Q₁ + C t * Γ₁ ≠ 0 := right_ne_zero_of_mul hF0
  have hr2 : (C s * Q₁ + C t * Γ₁).IsRoot a := (rootMultiplicity_pos hfac0).mp (by omega)
  simpa [IsRoot.def] using hr2

/-- (Theorem "Obstruction", the condition.)  For `d ≥ 2`, a member `F = Q + cΓ` of the
    direct coset is a norm form only if `c = −Q₁(a)/Γ₁(a)` for every root `a` of `g`. -/
theorem scalar_eq (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    (hZ : Disjoint (Selection.foldedSupport A 2 (box (B : ℤ))) Z) {d : ℕ} (hd2 : 2 ≤ d)
    (hQ : Q = g A B * Q₁) (hΓ : Gamma A B Z = g A B * Γ₁) {c : ZMod p}
    (hN : Monodromy.IsNormForm p d (Q + C c * Gamma A B Z)) {a : ZMod p}
    (ha : a ∈ gRoots A B) : c = -(Q₁.eval a) / Γ₁.eval a := by
  have hN' : Monodromy.IsNormForm p d (C 1 * Q + C c * Gamma A B Z) := by
    simpa using hN
  have h := span_condition hinj hd2 hQ hΓ ha hN'
  have hne := eval_quot_ne_zero hinj hZ hΓ ha
  field_simp
  linear_combination h

/-- (Theorem "Obstruction", conclusion.)  When two of the `B` values `−Q₁(a)/Γ₁(a)` differ,
    no member `Q + cΓ` of the direct coset is a norm form at any `d ≥ 2`. -/
theorem no_norm_form (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    (hZ : Disjoint (Selection.foldedSupport A 2 (box (B : ℤ))) Z)
    (hQ : Q = g A B * Q₁) (hΓ : Gamma A B Z = g A B * Γ₁) {a b : ZMod p}
    (ha : a ∈ gRoots A B) (hb : b ∈ gRoots A B)
    (hdist : -(Q₁.eval a) / Γ₁.eval a ≠ -(Q₁.eval b) / Γ₁.eval b)
    {d : ℕ} (hd2 : 2 ≤ d) (c : ZMod p) :
    ¬ Monodromy.IsNormForm p d (Q + C c * Gamma A B Z) := by
  intro hN
  apply hdist
  rw [← scalar_eq hinj hZ hd2 hQ hΓ hN ha, ← scalar_eq hinj hZ hd2 hQ hΓ hN hb]

/-- The same conclusion for the monic members `Γ + uQ` of the pencil that the construction
    algorithm searches (`Monodromy.pencil Γ Q u`), including `u = 0`. -/
theorem no_norm_form_pencil (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    (hZ : Disjoint (Selection.foldedSupport A 2 (box (B : ℤ))) Z)
    (hQ : Q = g A B * Q₁) (hΓ : Gamma A B Z = g A B * Γ₁) {a b : ZMod p}
    (ha : a ∈ gRoots A B) (hb : b ∈ gRoots A B)
    (hdist : -(Q₁.eval a) / Γ₁.eval a ≠ -(Q₁.eval b) / Γ₁.eval b)
    {d : ℕ} (hd2 : 2 ≤ d) (u : ZMod p) :
    ¬ Monodromy.IsNormForm p d (Monodromy.pencil (Gamma A B Z) Q u) := by
  intro hN
  have hN' : Monodromy.IsNormForm p d (C u * Q + C 1 * Gamma A B Z) := by
    have h : C u * Q + C 1 * Gamma A B Z = Monodromy.pencil (Gamma A B Z) Q u := by
      simp only [Monodromy.pencil, C_1, one_mul]; ring
    rw [h]; exact hN
  have h1 := span_condition hinj hd2 hQ hΓ ha hN'
  have h2 := span_condition hinj hd2 hQ hΓ hb hN'
  have hna := eval_quot_ne_zero hinj hZ hΓ ha
  have hnb := eval_quot_ne_zero hinj hZ hΓ hb
  apply hdist
  rw [div_eq_div_iff hna hnb]
  linear_combination (Q₁.eval b) * h1 - (Q₁.eval a) * h2

/-- The paper's wording: when the `B ≥ 2` values `−Q₁(a)/Γ₁(a)` are pairwise distinct, no
    member of the direct coset is a norm form at any `d ≥ 2`.  (For `B = 1` there is a single
    condition and nothing to contradict, so `2 ≤ B` is needed.) -/
theorem no_norm_form_of_pairwise_distinct (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    (hZ : Disjoint (Selection.foldedSupport A 2 (box (B : ℤ))) Z)
    (hQ : Q = g A B * Q₁) (hΓ : Gamma A B Z = g A B * Γ₁) (hB : 2 ≤ B)
    (hpd : ∀ a ∈ gRoots A B, ∀ b ∈ gRoots A B, a ≠ b →
      -(Q₁.eval a) / Γ₁.eval a ≠ -(Q₁.eval b) / Γ₁.eval b)
    {d : ℕ} (hd2 : 2 ≤ d) (c : ZMod p) :
    ¬ Monodromy.IsNormForm p d (Q + C c * Gamma A B Z) := by
  have hcard : 1 < (gRoots A B).card := by rw [card_gRoots hinj]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  exact no_norm_form hinj hZ hQ hΓ ha hb (hpd a ha b hb hab) hd2 c

end Conditions

/-! ## 6. The theorem in one piece -/

/-- **Theorem "Obstruction for the direct coset at `r = 2`".**  Let `A` be `B`-injective on
    the box, let the odd filter `P = X·Q(X²)` interpolate the low digit on the box, and let
    `Γ` be the vanishing polynomial of the folded support padded by points `Z` off the folded
    support.  Then, with `g = ∏_{1 ≤ η ≤ B}(Y − (ηA)²)`:

    1. `g` has exactly `B` roots, `g ∣ Q`, `g ∣ Γ`, and `g` divides every member of `Q + (Γ)`;
    2. for the quotients `Q₁ = Q/g`, `Γ₁ = Γ/g`: `Γ₁(a) ≠ 0` at every root `a` of `g`, and for
       `d ≥ 2` a member `Q + cΓ` is a norm form only if `c = −Q₁(a)/Γ₁(a)` for every root `a`;
    3. when two of these values differ, no member of the direct coset is a norm form at any
       `d ≥ 2`. -/
theorem obstruction_r2 {A : ZMod p} {B : ℕ} (hinj : Set.InjOn (phi A) (box (B : ℤ)))
    {Q : (ZMod p)[X]}
    (hinterp : ∀ v ∈ box (B : ℤ),
      (X * expand (ZMod p) 2 Q).eval (phi A v) = (v.2 : ZMod p))
    {Z : Finset (ZMod p)}
    (hZ : Disjoint (Selection.foldedSupport A 2 (box (B : ℤ))) Z) :
    (gRoots A B).card = B ∧ g A B ∣ Q ∧ g A B ∣ Gamma A B Z ∧
      (∀ H : (ZMod p)[X], g A B ∣ Q + Gamma A B Z * H) ∧
      ∀ Q₁ Γ₁ : (ZMod p)[X], Q = g A B * Q₁ → Gamma A B Z = g A B * Γ₁ →
        (∀ a ∈ gRoots A B, Γ₁.eval a ≠ 0) ∧
        (∀ d : ℕ, 2 ≤ d → ∀ c : ZMod p,
          Monodromy.IsNormForm p d (Q + C c * Gamma A B Z) →
            ∀ a ∈ gRoots A B, c = -(Q₁.eval a) / Γ₁.eval a) ∧
        ((∃ a ∈ gRoots A B, ∃ b ∈ gRoots A B,
            -(Q₁.eval a) / Γ₁.eval a ≠ -(Q₁.eval b) / Γ₁.eval b) →
          ∀ d : ℕ, 2 ≤ d → ∀ c : ZMod p,
            ¬ Monodromy.IsNormForm p d (Q + C c * Gamma A B Z)) := by
  refine ⟨card_gRoots hinj, g_dvd_Q hinj hinterp, g_dvd_Gamma hinj Z,
    g_dvd_coset hinj hinterp Z, ?_⟩
  intro Q₁ Γ₁ hQ hΓ
  refine ⟨fun a ha => eval_quot_ne_zero hinj hZ hΓ ha,
    fun d hd2 c hN a ha => scalar_eq hinj hZ hd2 hQ hΓ hN ha, ?_⟩
  rintro ⟨a, ha, b, hb, hdist⟩ d hd2 c
  exact no_norm_form hinj hZ hQ hΓ ha hb hdist hd2 c

end GapObstruction
