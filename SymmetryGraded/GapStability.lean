/-
  GapStability.lean

  Formal verification (Lean 4 + Mathlib) of the clauses of

    Lemma "Order-six stability of the hexagon"       (`A · S_A = S_A`)
    Lemma "The order-six filter on the closed box"   (orbit closure, minimality, limit `3/2`)

  of "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping" that were not
  assembled in `Lattice.lean`.  With no unproved placeholders:

  * `image_rot_eq`, `image_mul_eq_of_stable`
        an `M_A`-stable finite region `T` is mapped onto itself by `M_A`, and
        `A · S_A = S_A` for `S_A = φ_A(T)` whenever `A² = τA − 1`.
  * `hex_mul_stable`, `closure_mul_stable`, `box_mul_stable`
        (Lemma "Order-six stability of the hexagon", last clause)  the set identity
        `A · S_A = S_A` for the hexagon and the box closure (`A² = A − 1`) and for the box
        at order four (`A² = −1`).  This is the hypothesis
        `S.image (fun a => A * a) = S` of `Isotypic.lean`.
  * `hex_isInternal`, `hex_finrank_Vcomp`, `box_isInternal`, `box_finrank_Vcomp`
        the isotypic decomposition of `Isotypic.lean` instantiated on the hexagon
        (`r = 6`) and on the box (`r = 4`): `V = ⊕_{j<r} V_j`, with
        `dim V_j = ⌈(|T| − j)/r⌉` when `φ_A` is injective.
  * `iterate_mem_closure`, `closure_eq_biUnion`
        (Lemma "closed box")  `Ω_B = ⋃_{i<6} M_A^i [−B, B]²`.
  * `closure_minimal`, `closure_isLeast`
        (Lemma "closed box", minimality)  every `M_A`-stable region containing the box
        contains `Ω_B`; `Ω_B` is the least such region.
  * `card_closure_eq`, `card_ratio`, `tendsto_card_ratio`
        (Lemma "closed box", count and limit)  `2·|Ω_B| = 3(2B+1)² − 1` and
        `|Ω_B| / |[−B, B]²| → 3/2` as `B → ∞`.
-/
import Mathlib
import SymmetryGraded.Lattice
import SymmetryGraded.OrderSix
import SymmetryGraded.Radix
import SymmetryGraded.Isotypic

namespace GapStability

open DigitLattice Filter Topology

/-! ## 1. `A · S_A = S_A` on a stable region -/
section Stable
variable {K : Type*} [Field K] [DecidableEq K]

/-- A finite region stable under the companion action `M_A = rot τ` is mapped onto itself:
    `M_A T = T`. -/
theorem image_rot_eq {τ : ℤ} {T : Finset (ℤ × ℤ)} (hT : ∀ v ∈ T, rot τ v ∈ T) :
    T.image (rot τ) = T := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hT v hv
  · rw [Finset.card_image_of_injective _ (rot_bijective τ).1]

/-- `A · S_A = A · φ_A(T) = φ_A(M_A T) = φ_A(T) = S_A` for an `M_A`-stable region `T`. -/
theorem image_mul_eq_of_stable {A : K} {τ : ℤ} (hA : A ^ 2 = τ * A - 1)
    {T : Finset (ℤ × ℤ)} (hT : ∀ v ∈ T, rot τ v ∈ T) :
    (T.image (phi A)).image (fun a => A * a) = T.image (phi A) := by
  have h : (fun a => A * a) ∘ phi A = phi A ∘ rot τ :=
    funext fun v => (phi_rot hA v).symm
  rw [Finset.image_image, h, ← Finset.image_image, image_rot_eq hT]

/-- **Lemma "Order-six stability of the hexagon", last clause.**  For `A² = A − 1` and
    `S_A = φ_A(T_B)`:  `A · S_A = S_A`. -/
theorem hex_mul_stable {A : K} (hA : A ^ 2 = A - 1) (B : ℤ) :
    ((hex B).image (phi A)).image (fun a => A * a) = (hex B).image (phi A) :=
  image_mul_eq_of_stable (τ := 1) (by push_cast; linear_combination hA)
    (fun v hv => (hex_rot_iff B v).mpr hv)

/-- The same on the orbit closure `Ω_B` of the box. -/
theorem closure_mul_stable {A : K} (hA : A ^ 2 = A - 1) (B : ℤ) :
    ((closure B).image (phi A)).image (fun a => A * a) = (closure B).image (phi A) :=
  image_mul_eq_of_stable (τ := 1) (by push_cast; linear_combination hA)
    (fun v hv => (closure_rot_iff B v).mpr hv)

/-- The box at order four: for `A² = −1` and `S_A = φ_A([−B, B]²)`:  `A · S_A = S_A`. -/
theorem box_mul_stable {A : K} (hA : A ^ 2 = -1) (B : ℤ) :
    ((box B).image (phi A)).image (fun a => A * a) = (box B).image (phi A) :=
  image_mul_eq_of_stable (τ := 0) (by push_cast; linear_combination hA)
    (fun v hv => (box_rot_iff B v).mpr hv)

/-! ## 2. The isotypic decomposition on the hexagon and on the box -/

/-- The isotypic decomposition `V = V₀ ⊕ ⋯ ⊕ V₅` of `V = K[X]/(G_{S_A})` on the hexagon,
    with the stability hypothesis of `Isotypic.lean` discharged by `hex_mul_stable`. -/
theorem hex_isInternal {A : K} (hA : A ^ 2 = A - 1) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (B : ℤ) :
    DirectSum.IsInternal (fun j : Fin 6 =>
      Isotypic.Vcomp (IsUnit.of_pow_eq_one (OrderSix.order_six_exact hA h2 h3).1 (by norm_num))
        (hex_mul_stable hA B) 6 (j : ℕ)) :=
  Isotypic.isInternal_Vcomp _ _ (OrderSix.order_six_exact hA h2 h3).1
    (OrderSix.order_six_exact hA h2 h3).2 (by norm_num)

/-- Dimensions on the hexagon: `dim V_j = ⌈(|T_B| − j)/6⌉` with `|T_B| = 3B² + 3B + 1`, when
    `φ_A` is injective on `T_B`. -/
theorem hex_finrank_Vcomp {A : K} (hA : A ^ 2 = A - 1) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (B : ℕ) (hinj : Set.InjOn (phi A) (hex (B : ℤ))) {j : ℕ} (hj : j < 6) :
    Module.finrank K
      (Isotypic.Vcomp (IsUnit.of_pow_eq_one (OrderSix.order_six_exact hA h2 h3).1 (by norm_num))
        (hex_mul_stable hA (B : ℤ)) 6 j) = (3 * B ^ 2 + 3 * B + 1 + 6 - 1 - j) / 6 := by
  rw [Isotypic.finrank_Vcomp _ _ (OrderSix.order_six_exact hA h2 h3).1
    (OrderSix.order_six_exact hA h2 h3).2 (by norm_num) hj,
    Finset.card_image_of_injOn hinj, card_hex]

/-- The isotypic decomposition `V = V₀ ⊕ V₁ ⊕ V₂ ⊕ V₃` on the box at order four. -/
theorem box_isInternal {A : K} (hA : A ^ 2 = -1) (h2 : (2 : K) ≠ 0) (B : ℤ) :
    DirectSum.IsInternal (fun j : Fin 4 =>
      Isotypic.Vcomp
        (IsUnit.of_pow_eq_one
          ((Radix.exact_order_four_iff h2).mp (by linear_combination hA)).1 (by norm_num))
        (box_mul_stable hA B) 4 (j : ℕ)) :=
  Isotypic.isInternal_Vcomp _ _
    ((Radix.exact_order_four_iff h2).mp (by linear_combination hA)).1
    ((Radix.exact_order_four_iff h2).mp (by linear_combination hA)).2 (by norm_num)

/-- Dimensions on the box at order four: `dim V_j = ⌈((2B+1)² − j)/4⌉`, when `φ_A` is
    injective on the box. -/
theorem box_finrank_Vcomp {A : K} (hA : A ^ 2 = -1) (h2 : (2 : K) ≠ 0)
    (B : ℕ) (hinj : Set.InjOn (phi A) (box (B : ℤ))) {j : ℕ} (hj : j < 4) :
    Module.finrank K
      (Isotypic.Vcomp
        (IsUnit.of_pow_eq_one
          ((Radix.exact_order_four_iff h2).mp (by linear_combination hA)).1 (by norm_num))
        (box_mul_stable hA (B : ℤ)) 4 j) = ((2 * B + 1) ^ 2 + 4 - 1 - j) / 4 := by
  rw [Isotypic.finrank_Vcomp _ _
    ((Radix.exact_order_four_iff h2).mp (by linear_combination hA)).1
    ((Radix.exact_order_four_iff h2).mp (by linear_combination hA)).2 (by norm_num) hj,
    Finset.card_image_of_injOn hinj, card_box]

end Stable

/-! ## 3. The orbit closure of the box -/
section Closure

/-- `Ω_B` is stable under every power of the sixth turn. -/
theorem iterate_mem_closure (B : ℤ) (i : ℕ) {v : ℤ × ℤ} (hv : v ∈ closure B) :
    (rot 1)^[i] v ∈ closure B := by
  induction i generalizing v with
  | zero => simpa using hv
  | succ i ih =>
      rw [Function.iterate_succ_apply]
      exact ih ((closure_rot_iff B v).mpr hv)

/-- (Lemma "closed box".)  `Ω_B = ⋃_{i<6} M_A^i [−B, B]²`: the region described by "at least
    two of `|η|, |λ|, |η+λ|` are `≤ B`" is the orbit closure of the box. -/
theorem closure_eq_biUnion (B : ℤ) :
    closure B = (Finset.range 6).biUnion (fun i => (box B).image ((rot 1)^[i])) := by
  apply Finset.Subset.antisymm
  · intro v hv
    rw [closure_eq_union] at hv
    rw [Finset.mem_biUnion]
    rcases Finset.mem_union.mp hv with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact ⟨0, by simp, Finset.mem_image.mpr ⟨v, h, rfl⟩⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
        exact ⟨1, by simp, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact ⟨2, by simp, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
  · intro v hv
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    exact iterate_mem_closure B i (box_subset_closure B ha)

/-- **Lemma "closed box", minimality.**  Every region that contains the box and is stable
    under `M_A` contains the orbit closure `Ω_B`. -/
theorem closure_minimal (B : ℤ) (S : Set (ℤ × ℤ)) (hbox : ∀ v ∈ box B, v ∈ S)
    (hS : ∀ v ∈ S, rot 1 v ∈ S) : ∀ v ∈ closure B, v ∈ S := by
  intro v hv
  rw [closure_eq_union] at hv
  rcases Finset.mem_union.mp hv with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact hbox v h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact hS a (hbox a ha)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact hS _ (hS a (hbox a ha))

/-- `Ω_B` is the smallest `M_A`-stable finite region containing the box. -/
theorem closure_isLeast (B : ℤ) :
    IsLeast {S : Finset (ℤ × ℤ) | box B ⊆ S ∧ ∀ v ∈ S, rot 1 v ∈ S} (closure B) := by
  refine ⟨⟨box_subset_closure B, fun v hv => (closure_rot_iff B v).mpr hv⟩, ?_⟩
  rintro S ⟨hbox, hS⟩
  intro v hv
  exact closure_minimal B (S : Set (ℤ × ℤ)) (fun w hw => hbox hw) hS v hv

/-- `|Ω_B| = (3(2B+1)² − 1)/2`, in the form `2·|Ω_B| = 3(2B+1)² − 1`. -/
theorem card_closure_eq (B : ℕ) : 2 * (closure (B : ℤ)).card = 3 * (2 * B + 1) ^ 2 - 1 := by
  rw [card_closure]
  have h : 3 * (2 * B + 1) ^ 2 = 12 * B ^ 2 + 12 * B + 3 := by ring
  omega

/-- The exact ratio: `|Ω_B| / |[−B, B]²| = 3/2 − 1/(2(2B+1)²)`. -/
theorem card_ratio (B : ℕ) :
    ((closure (B : ℤ)).card : ℝ) / ((box (B : ℤ)).card : ℝ) =
      3 / 2 - 1 / (2 * (2 * (B : ℝ) + 1) ^ 2) := by
  rw [card_closure, card_box]
  have h : (2 * (B : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Lemma "closed box", the limit.**  `|Ω_B| / (2B+1)² → 3/2` as `B → ∞`. -/
theorem tendsto_card_ratio :
    Tendsto (fun B : ℕ => ((closure (B : ℤ)).card : ℝ) / ((box (B : ℤ)).card : ℝ))
      atTop (𝓝 (3 / 2)) := by
  have h0 : Tendsto (fun B : ℕ => 1 / (2 * (2 * (B : ℝ) + 1) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun B => by positivity) (fun B => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply one_div_le_one_div_of_le (by positivity)
    have hB : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    nlinarith
  have h1 : Tendsto (fun B : ℕ => (3 : ℝ) / 2 - 1 / (2 * (2 * (B : ℝ) + 1) ^ 2)) atTop
      (𝓝 (3 / 2 - 0)) := tendsto_const_nhds.sub h0
  rw [sub_zero] at h1
  refine h1.congr fun B => ?_
  exact (card_ratio B).symm

/-- The same limit with the denominator written `(2B+1)²`, as in the paper. -/
theorem tendsto_card_closure_div :
    Tendsto (fun B : ℕ => ((closure (B : ℤ)).card : ℝ) / (2 * (B : ℝ) + 1) ^ 2)
      atTop (𝓝 (3 / 2)) := by
  refine tendsto_card_ratio.congr fun B => ?_
  rw [card_box]
  push_cast
  rfl

end Closure

end GapStability
