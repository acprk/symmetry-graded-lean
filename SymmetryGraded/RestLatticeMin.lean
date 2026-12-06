/-
  RestLatticeMin.lean

  Lemma "Injectivity as a lattice minimum" (Appendix A.7) of
  "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping", for a general
  region.

  The paper states, for a symmetric convex digit region `T = {N_T ≤ B}`,

      φ_A injective on T  ⟺  L_A ∩ (T − T) = {0}  ⟺  λ₁^T(L_A) > 2B,

  and proves the second equivalence from "`T − T = 2T` for a symmetric convex `T`".  For
  sets of LATTICE POINTS that identity is not automatic: `T − T ⊆ 2T` holds for every
  norm, `2T ⊆ T − T` does not.

  * `injOn_iff_kernel_set`     the first equivalence, for an arbitrary set `T`;
  * `sub_sublevel_subset`, `injOn_of_min`
        for every subadditive `N` (in particular every norm):
        `λ₁ > 2B ⟹ φ_A injective on {N ≤ B}`.  This direction needs no extra hypothesis;
  * `skewNorm`, `skewNorm_sub_le`, `skewNorm_neg`, `skewNorm_smul`, `skewNorm_eq_zero`,
    `lemma6_second_equivalence_fails`
        COUNTEREXAMPLE to the converse.  `N(u, v) = max{|3u − v|, |v|}` is a norm on `ℤ²`
        (the restriction of a norm of `ℝ²` with a parallelogram as unit ball), `B = 1`,
        `p = 5`, `A = 4 = −1`: `T = {N ≤ 1} = {(0,0), (0,±1)}`, `φ_A` is injective on `T`,
        `L_A ∩ (T − T) = {0}`, and yet the nonzero kernel vector `(1, 1)` has
        `N(1,1) = 2 = 2B`.  So the lemma as worded (any symmetric convex region) is false;
  * `Halving`, `sub_sublevel_eq`, `lemma6`, `lemma6_of_sub_eq`
        the lemma under the hypothesis the proof uses: every lattice point of norm `≤ 2B`
        is a difference of two lattice points of norm `≤ B`;
  * `not_halving_skewNorm`     the counterexample violates exactly this hypothesis;
  * `halving_box`, `halving_hex`, `lemma6_box`, `lemma6_hex`
        the box and the hexagon satisfy it, so the lemma holds for them as worded;
  * `closNorm`, `mem_closure_iff_closNorm`, `closDiffGauge`, `mem_closure_sub_iff`,
    `lemma6_closure`
        the box closure `Ω_B = {N_Ω ≤ B}` (`N_Ω` the median of `|η|, |λ|, |η+λ|`, not a
        norm; `Ω_B` is not convex).  Its difference set is the sublevel set
        `Ω_B − Ω_B = {min(3·N_Ω, 2·N_hex) ≤ 6B}`, and injectivity on `Ω_B` is
        `min(3·N_Ω(w), 2·N_hex(w)) > 6B` for every nonzero `w ∈ L_A`;
  * `closure_not_two_T`
        for the closure the naive form `λ₁^Ω > 2B` is NOT sufficient: `p = 31`, `A = 6`,
        `B = 2` has `N_Ω(w) > 4` on every nonzero kernel vector while `φ_A` is not
        injective on `Ω_2`.  (The paper does not claim it: it treats the closure
        separately through `Ω − Ω`.)
-/
import Mathlib
import SymmetryGraded.Lattice
import SymmetryGraded.LatticeMin
import SymmetryGraded.Closure

namespace RestLatticeMin

open DigitLattice LatticeMin
open scoped Pointwise

/-! ## 1. The general statement -/
section General
variable {R : Type*} [CommRing R]

/-- The region `{N ≤ B}` of the digit lattice. -/
def sublevel (N : ℤ × ℤ → ℤ) (B : ℤ) : Set (ℤ × ℤ) := {v | N v ≤ B}

theorem mem_sublevel {N : ℤ × ℤ → ℤ} {B : ℤ} {v : ℤ × ℤ} : v ∈ sublevel N B ↔ N v ≤ B :=
  Iff.rfl

/-- First equivalence of the lemma, for an arbitrary set `T` of lattice points. -/
theorem injOn_iff_kernel_set (A : R) (T : Set (ℤ × ℤ)) :
    Set.InjOn (phi A) T ↔ ∀ u ∈ T - T, phi A u = 0 → u = 0 := by
  constructor
  · intro hinj u hu hu0
    obtain ⟨v, hv, w, hw, rfl⟩ := Set.mem_sub.mp hu
    rw [phi_sub, sub_eq_zero] at hu0
    rw [hinj hv hw hu0, sub_self]
  · intro hker v hv w hw hvw
    have hmem : v - w ∈ T - T := Set.sub_mem_sub hv hw
    have h0 : phi A (v - w) = 0 := by rw [phi_sub, hvw, sub_self]
    exact sub_eq_zero.mp (hker _ hmem h0)

/-- `T − T ⊆ 2T` for the sublevel sets of a subadditive function. -/
theorem sub_sublevel_subset {N : ℤ × ℤ → ℤ} (hsub : ∀ v w, N (v - w) ≤ N v + N w) (B : ℤ) :
    sublevel N B - sublevel N B ⊆ sublevel N (2 * B) := by
  intro u hu
  obtain ⟨v, hv, w, hw, rfl⟩ := Set.mem_sub.mp hu
  have h1 := hsub v w
  have hv' : N v ≤ B := hv
  have hw' : N w ≤ B := hw
  show N (v - w) ≤ 2 * B
  linarith

/-- **The direction of the lemma that holds for every norm.**  If every nonzero kernel
    vector has `N(w) > 2B`, then `φ_A` is injective on `{N ≤ B}`. -/
theorem injOn_of_min {N : ℤ × ℤ → ℤ} (hsub : ∀ v w, N (v - w) ≤ N v + N w) (A : R) (B : ℤ)
    (hmin : ∀ w ∈ kernelLattice A \ {0}, 2 * B < N w) :
    Set.InjOn (phi A) (sublevel N B) := by
  rw [injOn_iff_kernel_set]
  intro u hu hu0
  by_contra hne
  have h1 : N u ≤ 2 * B := sub_sublevel_subset hsub B hu
  have h2 := hmin u ⟨hu0, hne⟩
  linarith

/-- The extra hypothesis: every lattice point of norm `≤ 2B` is a difference of two
    lattice points of norm `≤ B` (`2T ⊆ T − T` on lattice points). -/
def Halving (N : ℤ × ℤ → ℤ) (B : ℤ) : Prop :=
  ∀ w, N w ≤ 2 * B → ∃ v v', N v ≤ B ∧ N v' ≤ B ∧ v - v' = w

theorem sub_sublevel_eq {N : ℤ × ℤ → ℤ} (hsub : ∀ v w, N (v - w) ≤ N v + N w) {B : ℤ}
    (hhalf : Halving N B) : sublevel N B - sublevel N B = sublevel N (2 * B) := by
  refine Set.Subset.antisymm (sub_sublevel_subset hsub B) ?_
  intro w hw
  obtain ⟨v, v', hv, hv', rfl⟩ := hhalf w hw
  exact Set.sub_mem_sub hv hv'

/-- **Lemma "Injectivity as a lattice minimum"**, with the hypothesis `T − T = 2T` on
    lattice points made explicit: for `T = {N ≤ B}` with `T − T = {N ≤ 2B}`,
    `φ_A` injective on `T ⟺ L_A ∩ (T − T) = {0} ⟺ N(w) > 2B` for all nonzero `w ∈ L_A`. -/
theorem lemma6_of_sub_eq {N : ℤ × ℤ → ℤ} {B : ℤ}
    (hTT : sublevel N B - sublevel N B = sublevel N (2 * B)) (A : R) :
    (Set.InjOn (phi A) (sublevel N B) ↔
      ∀ u ∈ sublevel N B - sublevel N B, phi A u = 0 → u = 0) ∧
    ((∀ u ∈ sublevel N B - sublevel N B, phi A u = 0 → u = 0) ↔
      ∀ w ∈ kernelLattice A \ {0}, 2 * B < N w) := by
  refine ⟨injOn_iff_kernel_set A _, ?_⟩
  rw [hTT]
  constructor
  · rintro h w ⟨hw, hw0⟩
    by_contra hle
    exact hw0 (h w (not_lt.mp hle) hw)
  · intro h u hu hu0
    by_contra hne
    have h1 : N u ≤ 2 * B := hu
    have h2 := h u ⟨hu0, hne⟩
    linarith

/-- **Lemma "Injectivity as a lattice minimum"** for a subadditive `N` (every norm) with
    the halving property. -/
theorem lemma6 {N : ℤ × ℤ → ℤ} (hsub : ∀ v w, N (v - w) ≤ N v + N w) {B : ℤ}
    (hhalf : Halving N B) (A : R) :
    (Set.InjOn (phi A) (sublevel N B) ↔
      ∀ u ∈ sublevel N B - sublevel N B, phi A u = 0 → u = 0) ∧
    ((∀ u ∈ sublevel N B - sublevel N B, phi A u = 0 → u = 0) ↔
      ∀ w ∈ kernelLattice A \ {0}, 2 * B < N w) :=
  lemma6_of_sub_eq (sub_sublevel_eq hsub hhalf) A

end General

/-! ## 2. A counterexample to the second equivalence -/
section Counterexample

/-- The norm `N(u, v) = max{|3u − v|, |v|}` on `ℤ²`; its unit ball is a parallelogram. -/
def skewNorm (v : ℤ × ℤ) : ℤ := max |3 * v.1 - v.2| |v.2|

/-- Triangle inequality. -/
theorem skewNorm_sub_le (v w : ℤ × ℤ) : skewNorm (v - w) ≤ skewNorm v + skewNorm w := by
  simp only [skewNorm, Prod.fst_sub, Prod.snd_sub]
  have e : 3 * (v.1 - w.1) - (v.2 - w.2) = (3 * v.1 - v.2) - (3 * w.1 - w.2) := by ring
  rw [e]
  have h1 := abs_sub (3 * v.1 - v.2) (3 * w.1 - w.2)
  have h2 := abs_sub v.2 w.2
  have h3 := le_max_left |3 * v.1 - v.2| |v.2|
  have h4 := le_max_right |3 * v.1 - v.2| |v.2|
  have h5 := le_max_left |3 * w.1 - w.2| |w.2|
  have h6 := le_max_right |3 * w.1 - w.2| |w.2|
  exact max_le (by linarith) (by linarith)

/-- Symmetry. -/
theorem skewNorm_neg (v : ℤ × ℤ) : skewNorm (-v) = skewNorm v := by
  simp only [skewNorm, Prod.fst_neg, Prod.snd_neg]
  have e : 3 * -v.1 - -v.2 = -(3 * v.1 - v.2) := by ring
  rw [e, abs_neg, abs_neg]

/-- Homogeneity. -/
theorem skewNorm_smul (k : ℤ) (v : ℤ × ℤ) : skewNorm (k • v) = |k| * skewNorm v := by
  simp only [skewNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e : 3 * (k * v.1) - k * v.2 = k * (3 * v.1 - v.2) := by ring
  rw [e, abs_mul, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg k)]

/-- Definiteness. -/
theorem skewNorm_eq_zero {v : ℤ × ℤ} (h : skewNorm v = 0) : v = 0 := by
  have h1 : |3 * v.1 - v.2| ≤ 0 := by
    have := le_max_left |3 * v.1 - v.2| |v.2|
    rw [skewNorm] at h
    linarith
  have h2 : |v.2| ≤ 0 := by
    have := le_max_right |3 * v.1 - v.2| |v.2|
    rw [skewNorm] at h
    linarith
  rw [abs_nonpos_iff] at h1 h2
  ext
  · show v.1 = 0
    omega
  · exact h2

/-- The region `{N ≤ 1}` consists of the three points `(0, 0)`, `(0, ±1)`. -/
theorem skewNorm_le_one_iff (v : ℤ × ℤ) : skewNorm v ≤ 1 ↔ v.1 = 0 ∧ -1 ≤ v.2 ∧ v.2 ≤ 1 := by
  simp only [skewNorm, max_le_iff, abs_le]
  omega

theorem phi_four_zmod_five (w : ℤ × ℤ) :
    phi (((4 : ℤ) : ZMod 5)) w = 0 ↔ (5 : ℤ) ∣ w.1 * 4 + w.2 := by
  have h := phi_zmod_eq_zero_iff 4 5 w
  simpa using h

/-- **Counterexample to the second equivalence of the lemma for a general symmetric convex
    region.**  For the norm `N(u, v) = max{|3u − v|, |v|}`, `B = 1`, `p = 5`, `A = 4`:
    `φ_A` is injective on `T = {N ≤ B}`, the kernel lattice meets `T − T` only in `0`, and
    still the nonzero kernel vector `(1, 1)` has `N = 2 = 2B`; so `λ₁^T(L_A) > 2B` fails. -/
theorem lemma6_second_equivalence_fails :
    Set.InjOn (phi (((4 : ℤ) : ZMod 5))) (sublevel skewNorm 1) ∧
    (∀ u ∈ sublevel skewNorm 1 - sublevel skewNorm 1,
      phi (((4 : ℤ) : ZMod 5)) u = 0 → u = 0) ∧
    ((1, 1) : ℤ × ℤ) ∈ kernelLattice (((4 : ℤ) : ZMod 5)) \ {0} ∧
    skewNorm (1, 1) = 2 * 1 ∧
    ¬ (∀ w ∈ kernelLattice (((4 : ℤ) : ZMod 5)) \ {0}, 2 * 1 < skewNorm w) := by
  have hker : ∀ u ∈ sublevel skewNorm 1 - sublevel skewNorm 1,
      phi (((4 : ℤ) : ZMod 5)) u = 0 → u = 0 := by
    intro u hu hu0
    obtain ⟨v, hv, w, hw, rfl⟩ := Set.mem_sub.mp hu
    rw [mem_sublevel, skewNorm_le_one_iff] at hv hw
    rw [phi_four_zmod_five] at hu0
    simp only [Prod.fst_sub, Prod.snd_sub] at hu0
    ext
    · show v.1 - w.1 = 0
      omega
    · show v.2 - w.2 = 0
      omega
  have hmem : ((1, 1) : ℤ × ℤ) ∈ kernelLattice (((4 : ℤ) : ZMod 5)) \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_kernelLattice, phi_four_zmod_five]
      norm_num
    · intro h
      have h1 := congrArg Prod.fst h
      simp at h1
  have hN : skewNorm (1, 1) = 2 * 1 := by
    simp only [skewNorm]
    norm_num
  refine ⟨(injOn_iff_kernel_set _ _).mpr hker, hker, hmem, hN, ?_⟩
  intro h
  have h1 := h _ hmem
  rw [hN] at h1
  exact lt_irrefl _ h1

/-- The counterexample violates exactly the halving hypothesis: `(1, 1)` has norm `2` and is
    not a difference of two points of norm `≤ 1`. -/
theorem not_halving_skewNorm : ¬ Halving skewNorm 1 := by
  intro h
  have hN : skewNorm (1, 1) ≤ 2 * 1 := by
    simp only [skewNorm]
    norm_num
  obtain ⟨v, v', hv, hv', hvv⟩ := h (1, 1) hN
  rw [skewNorm_le_one_iff] at hv hv'
  have h1 := congrArg Prod.fst hvv
  simp only [Prod.fst_sub] at h1
  omega

end Counterexample

/-! ## 3. The box and the hexagon satisfy the hypothesis -/
section BoxHex
variable {R : Type*} [CommRing R]

theorem sublevel_boxNorm (B : ℤ) : sublevel boxNorm B = ((box B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  ext v
  rw [mem_sublevel, Finset.mem_coe, mem_box_iff_boxNorm]

/-- The hexagon norm as a function on `ℤ²`. -/
def hexN (v : ℤ × ℤ) : ℤ := OrderSix.hexNorm v.1 v.2

theorem sublevel_hexN (B : ℤ) : sublevel hexN B = ((hex B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
  ext v
  rw [mem_sublevel, Finset.mem_coe, mem_hex_iff_hexNorm, hexN]

/-- The box has the halving property: `[−2B, 2B]² ⊆ [−B, B]² − [−B, B]²`. -/
theorem halving_box (B : ℤ) : Halving boxNorm B := by
  intro w hw
  have hmem : w ∈ box B - box B := by
    rw [box_sub_box]
    exact mem_box_iff_boxNorm.mpr hw
  obtain ⟨v, hv, v', hv', hvv⟩ := Finset.mem_sub.mp hmem
  exact ⟨v, v', mem_box_iff_boxNorm.mp hv, mem_box_iff_boxNorm.mp hv', hvv⟩

/-- The hexagon has the halving property: `T_{2B} ⊆ T_B − T_B`. -/
theorem halving_hex (B : ℤ) : Halving hexN B := by
  intro w hw
  have hmem : w ∈ hex B - hex B := by
    rw [hex_sub_hex]
    exact mem_hex_iff_hexNorm.mpr hw
  obtain ⟨v, hv, v', hv', hvv⟩ := Finset.mem_sub.mp hmem
  exact ⟨v, v', mem_hex_iff_hexNorm.mp hv, mem_hex_iff_hexNorm.mp hv', hvv⟩

theorem sub_sublevel_boxNorm (B : ℤ) :
    sublevel boxNorm B - sublevel boxNorm B = sublevel boxNorm (2 * B) := by
  rw [sublevel_boxNorm, sublevel_boxNorm, ← Finset.coe_sub, box_sub_box]

theorem sub_sublevel_hexN (B : ℤ) :
    sublevel hexN B - sublevel hexN B = sublevel hexN (2 * B) := by
  rw [sublevel_hexN, sublevel_hexN, ← Finset.coe_sub, hex_sub_hex]

/-- **Lemma "Injectivity as a lattice minimum" for the box**, both equivalences. -/
theorem lemma6_box (A : R) (B : ℤ) :
    (Set.InjOn (phi A) (sublevel boxNorm B) ↔
      ∀ u ∈ sublevel boxNorm B - sublevel boxNorm B, phi A u = 0 → u = 0) ∧
    ((∀ u ∈ sublevel boxNorm B - sublevel boxNorm B, phi A u = 0 → u = 0) ↔
      ∀ w ∈ kernelLattice A \ {0}, 2 * B < boxNorm w) :=
  lemma6_of_sub_eq (sub_sublevel_boxNorm B) A

/-- **Lemma "Injectivity as a lattice minimum" for the hexagon**, both equivalences. -/
theorem lemma6_hex (A : R) (B : ℤ) :
    (Set.InjOn (phi A) (sublevel hexN B) ↔
      ∀ u ∈ sublevel hexN B - sublevel hexN B, phi A u = 0 → u = 0) ∧
    ((∀ u ∈ sublevel hexN B - sublevel hexN B, phi A u = 0 → u = 0) ↔
      ∀ w ∈ kernelLattice A \ {0}, 2 * B < hexN w) :=
  lemma6_of_sub_eq (sub_sublevel_hexN B) A

end BoxHex

/-! ## 4. The box closure -/
section ClosureRegion
variable {R : Type*} [CommRing R]

/-- The gauge of the box closure: the median of `|η|, |λ|, |η + λ|`.  It is not a norm. -/
def closNorm (v : ℤ × ℤ) : ℤ :=
  max (min |v.1| |v.2|) (min (max |v.1| |v.2|) |v.1 + v.2|)

/-- `Ω_B = {N_Ω ≤ B}`. -/
theorem mem_closure_iff_closNorm {B : ℤ} {v : ℤ × ℤ} :
    v ∈ DigitLattice.closure B ↔ closNorm v ≤ B := by
  rw [mem_closure]
  simp only [closNorm, max_le_iff, min_le_iff]
  tauto

/-- The gauge of the difference set of the box closure. -/
def closDiffGauge (v : ℤ × ℤ) : ℤ := min (3 * closNorm v) (2 * hexN v)

/-- `Ω_B − Ω_B = {min(3·N_Ω, 2·N_hex) ≤ 6B}`. -/
theorem mem_closure_sub_iff {B : ℤ} {w : ℤ × ℤ} :
    w ∈ DigitLattice.closure B - DigitLattice.closure B ↔ closDiffGauge w ≤ 6 * B := by
  rw [Closure.closure_sub_closure, Finset.mem_union, mem_closure_iff_closNorm,
    mem_hex_iff_hexNorm, closDiffGauge, min_le_iff, hexN]
  constructor
  · rintro (h | h)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left; linarith
    · right; linarith

/-- **Lemma "Injectivity as a lattice minimum" for the box closure.**  `φ_A` is injective on
    `Ω_B` iff `L_A ∩ (Ω_B − Ω_B) = {0}` iff every nonzero kernel vector has
    `min(3·N_Ω(w), 2·N_hex(w)) > 6B`. -/
theorem lemma6_closure (A : R) (B : ℤ) :
    (Set.InjOn (phi A) (DigitLattice.closure B) ↔
      ∀ u ∈ DigitLattice.closure B - DigitLattice.closure B, phi A u = 0 → u = 0) ∧
    ((∀ u ∈ DigitLattice.closure B - DigitLattice.closure B, phi A u = 0 → u = 0) ↔
      ∀ w ∈ kernelLattice A \ {0}, 6 * B < closDiffGauge w) := by
  refine ⟨injOn_iff_kernel A _, ?_⟩
  constructor
  · rintro h w ⟨hw, hw0⟩
    by_contra hle
    exact hw0 (h w (mem_closure_sub_iff.mpr (not_lt.mp hle)) hw)
  · intro h u hu hu0
    by_contra hne
    have h1 := mem_closure_sub_iff.mp hu
    have h2 := h u ⟨hu0, hne⟩
    linarith

theorem phi_six_zmod_31 (w : ℤ × ℤ) :
    phi (((6 : ℤ) : ZMod 31)) w = 0 ↔ (31 : ℤ) ∣ w.1 * 6 + w.2 := by
  have h := phi_zmod_eq_zero_iff 6 31 w
  simpa using h

/-- **For the box closure `T − T ≠ 2T`, and the naive criterion `λ₁^Ω > 2B` is not
    sufficient.**  With `p = 31`, `A = 6` (an order-six radix: `6² − 6 + 1 = 31`) and `B = 2`:
    every nonzero kernel vector has `N_Ω(w) > 2B = 4`, but `φ_A` is not injective on `Ω_2`
    (`φ_A(3, −1) = φ_A(−2, −2)`). -/
theorem closure_not_two_T :
    (∀ w ∈ kernelLattice (((6 : ℤ) : ZMod 31)) \ {0}, 2 * 2 < closNorm w) ∧
    ¬ Set.InjOn (phi (((6 : ℤ) : ZMod 31))) (DigitLattice.closure 2) := by
  constructor
  · rintro ⟨u, v⟩ ⟨hw, hw0⟩
    by_contra hle
    have hmem : ((u, v) : ℤ × ℤ) ∈ DigitLattice.closure 4 :=
      mem_closure_iff_closNorm.mpr (by linarith [not_lt.mp hle])
    rw [mem_closure] at hmem
    simp only [abs_le] at hmem
    rw [mem_kernelLattice, phi_six_zmod_31] at hw
    simp only at hw
    apply hw0
    obtain ⟨k, hk⟩ := hw
    have hk' : k = 0 ∨ k = 1 ∨ k = -1 := by
      rcases hmem with h | h | h <;> omega
    have hu : u = 0 := by
      rcases hk' with rfl | rfl | rfl <;> rcases hmem with h | h | h <;> omega
    have hv : v = 0 := by
      rcases hk' with rfl | rfl | rfl <;> rcases hmem with h | h | h <;> omega
    rw [hu, hv]
    rfl
  · intro hinj
    have h1 : ((3, -1) : ℤ × ℤ) ∈ DigitLattice.closure 2 := by
      rw [mem_closure]; norm_num
    have h2 : ((-2, -2) : ℤ × ℤ) ∈ DigitLattice.closure 2 := by
      rw [mem_closure]; norm_num
    have h3 : phi (((6 : ℤ) : ZMod 31)) (3, -1) = phi (((6 : ℤ) : ZMod 31)) (-2, -2) := by
      have h4 : phi (((6 : ℤ) : ZMod 31)) ((3, -1) - (-2, -2)) = 0 := by
        rw [phi_six_zmod_31]
        norm_num
      rw [phi_sub] at h4
      exact sub_eq_zero.mp h4
    have h5 := hinj h1 h2 h3
    have h6 := congrArg Prod.fst h5
    norm_num at h6

end ClosureRegion

end RestLatticeMin
