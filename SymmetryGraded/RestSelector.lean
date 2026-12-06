/-
  RestSelector.lean

  Corollary "Closed-form selector" (Section 3.3) and the two `r⋆` columns of
  Proposition "Available orders by the residue class of p" (Appendix A.2) of
  "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping".

  The paper defines `r⋆ = argmax_{r ∈ available(p)} ρ_T(r)`, ties broken by the alignment
  count `ν(r)`, and justifies it by "cost ∝ ρ^{-1/2} dominates the alignment term ν(r) ...
  at every degree arising here".

  * `sel`, `sel_spec`, `sel_eq_of`
        the selector as a function of `(ρ, ν, available set)`, with its uniqueness rule;
  * `availSet`, `mem_availSet_iff`, `availSet_one/five/seven/eleven`
        the available orders, tied to `Radix.HasOrder`;
  * `hex_union_quarter`, `rhoHex`, `rhoHex_four_eq`, `rhoBox`, `rhoBox_six_eq`,
    `rhoBox_three_eq`, and the bounds `rhoHex_four_bounds`, `rhoBox_six_bounds`,
    `rhoBox_three_bounds`
        the effective orders: on the hexagon `ρ = r` for `r ∈ {2, 3, 6}` and
        `ρ(4) = 4|T_B|/|[−B,B]²| ∈ (3, 4]` (the quarter-turn closure of the hexagon is the
        box); on the box `ρ = r` for `r ∈ {2, 4}`, `ρ(6) = 6|box|/|Ω_B| ∈ (4, 6]` and
        `ρ(3) = 3|box|/|Ω_B| ∈ (2, 3]`;
  * `rstar_hex_one/five/seven/eleven`
        the column "`r⋆` on the hexagon" of Proposition 6: `6, 4, 6, 2`, for every `B`;
  * `rstar_box_five/seven/eleven`
        the column "`r⋆` on the box" for `p ≡ 5, 7, 11 (mod 12)`: `4, 6, 2`, for every `B`;
  * `rstar_box_one_literal`
        NEGATIVE: for `p ≡ 1 (mod 12)` the selector as worded returns `6` on the box, at
        every `B`, because `ρ_box(6) = 4 + 2/|Ω_B| > 4 = ρ_box(4)` strictly.  The table of
        Proposition 6 says `4`;
  * `rhoBoxLead`, `rstar_box_one_leading`, `rstar_box_lead_five/seven/eleven`
        with the leading-order values `ρ̄_box(6) = 4`, `ρ̄_box(3) = 2` (the limits as
        `B → ∞`, the "ρ = 4" of the paper) the tie `ρ̄(4) = ρ̄(6)` is broken by `ν` and the
        box column is `4, 4, 6, 2` as printed;
  * `cost`, `box_cost_four_lt`
        the table entry `4` is the cost optimum: in the model
        `cost = 2√(|Ω|/r) + ν(r)` order four is strictly cheaper than orders `2, 3, 6` on
        the box at every `B`.  In particular `ρ(6) > ρ(4)` and `cost(6) > cost(4)`: for this
        pair "ρ^{-1/2} dominates ν" is false at every degree;
  * `dominance`
        the dominance claim in the form that is true: if two effective orders differ by
        the factor `4/3` of the paper (`ρ' ≥ (4/3)ρ`) and `|T| ≥ 14ρ`, then
        `2√(|T|/ρ') + 1 < 2√(|T|/ρ)`: the larger effective order wins against a full unit
        of alignment;
  * `dominance_fails_small`
        the bound is needed: on the hexagon at `B = 1` (`|T| = 7`) order three
        (`ρ = 3`, `ν = 0`) is cheaper than order six (`ρ = 6`, `ν = 1`);
  * `hex_cost_optimal`
        on the hexagon with `B ≥ 4` order six beats every effective order `ρ ≤ 4`.
-/
import Mathlib
import SymmetryGraded.Lattice
import SymmetryGraded.Radix
import SymmetryGraded.Cost
import SymmetryGraded.PSCount
import SymmetryGraded.Coverage

namespace RestSelector

open DigitLattice Finset

/-! ## 1. The selector as a function -/
section Selector

/-- **The selector of Corollary "Closed-form selector"**: an order of the available set `S`
    maximising the effective order `ρ` and, among the maximisers, minimising the alignment
    count `ν` (`0` on the empty set). -/
noncomputable def sel (ρ : ℕ → ℝ) (ν : ℕ → ℕ) (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then Classical.choose (Coverage.exists_argmax_tiebreak S h ρ ν) else 0

theorem sel_spec (ρ : ℕ → ℝ) (ν : ℕ → ℕ) {S : Finset ℕ} (h : S.Nonempty) :
    sel ρ ν S ∈ S ∧ (∀ r ∈ S, ρ r ≤ ρ (sel ρ ν S)) ∧
      ∀ r ∈ S, ρ r = ρ (sel ρ ν S) → ν (sel ρ ν S) ≤ ν r := by
  have hs := Classical.choose_spec (Coverage.exists_argmax_tiebreak S h ρ ν)
  unfold sel
  rw [dif_pos h]
  exact hs

/-- The value of the selector is forced as soon as one available order beats every other
    one, either by a strictly larger `ρ` or by an equal `ρ` and a strictly smaller `ν`. -/
theorem sel_eq_of (ρ : ℕ → ℝ) (ν : ℕ → ℕ) {S : Finset ℕ} {r₀ : ℕ} (h₀ : r₀ ∈ S)
    (hbest : ∀ r ∈ S, r ≠ r₀ → ρ r < ρ r₀ ∨ (ρ r = ρ r₀ ∧ ν r₀ < ν r)) :
    sel ρ ν S = r₀ := by
  obtain ⟨hmem, hmax, htie⟩ := sel_spec ρ ν ⟨r₀, h₀⟩
  by_contra hne
  rcases hbest _ hmem hne with hlt | ⟨heq, hν⟩
  · exact absurd (hmax r₀ h₀) (not_le.mpr hlt)
  · exact absurd (htie r₀ h₀ heq.symm) (not_le.mpr hν)

end Selector

/-! ## 2. The available orders -/
section Available

/-- The available orders among `{2, 3, 4, 6}`: order two always, order `r` iff
    `p ≡ 1 (mod r)`. -/
def availSet (p : ℕ) : Finset ℕ :=
  ({2, 3, 4, 6} : Finset ℕ).filter (fun r => r = 2 ∨ p % r = 1)

/-- `availSet p` is the set of orders `r ∈ {2, 3, 4, 6}` for which a radix of exact order
    `r` exists in `ZMod p` (`p > 3` prime). -/
theorem mem_availSet_iff (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (r : ℕ) :
    r ∈ availSet p ↔ r ∈ ({2, 3, 4, 6} : Finset ℕ) ∧ Radix.HasOrder p r := by
  have hodd : p % 2 = 1 := Radix.prime_odd p (by omega)
  simp only [availSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, h2⟩
    refine ⟨hr, ?_⟩
    rcases hr with rfl | rfl | rfl | rfl
    · rw [Radix.hasOrder_iff p 2 (by norm_num)]; exact hodd
    · rw [Radix.hasOrder_iff p 3 (by norm_num)]; omega
    · rw [Radix.hasOrder_iff p 4 (by norm_num)]; omega
    · rw [Radix.hasOrder_iff p 6 (by norm_num)]; omega
  · rintro ⟨hr, h2⟩
    refine ⟨hr, ?_⟩
    rcases hr with rfl | rfl | rfl | rfl
    · left; rfl
    · right; exact (Radix.hasOrder_iff p 3 (by norm_num)).mp h2
    · right; exact (Radix.hasOrder_iff p 4 (by norm_num)).mp h2
    · right; exact (Radix.hasOrder_iff p 6 (by norm_num)).mp h2

theorem availSet_one {p : ℕ} (h : p % 12 = 1) : availSet p = {2, 3, 4, 6} := by
  ext r
  simp only [availSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hr, _⟩
    exact hr
  · rintro (rfl | rfl | rfl | rfl) <;> omega

theorem availSet_five {p : ℕ} (h : p % 12 = 5) : availSet p = {2, 4} := by
  ext r
  simp only [availSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h2⟩ <;> omega
  · rintro (rfl | rfl) <;> omega

theorem availSet_seven {p : ℕ} (h : p % 12 = 7) : availSet p = {2, 3, 6} := by
  ext r
  simp only [availSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h2⟩ <;> omega
  · rintro (rfl | rfl | rfl) <;> omega

theorem availSet_eleven {p : ℕ} (h : p % 12 = 11) : availSet p = {2} := by
  ext r
  simp only [availSet, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, h2⟩ <;> omega
  · rintro rfl
    omega

end Available

/-! ## 3. The effective orders on the hexagon and on the box -/
section Rho

/-- The orbit closure of the hexagon under the quarter turn `(η, λ) ↦ (λ, −η)` is the box:
    `T_B ∪ M(T_B) = [−B, B]²`. -/
theorem hex_union_quarter (B : ℤ) : hex B ∪ (hex B).image (rot 0) = box B := by
  ext ⟨x, y⟩
  simp only [Finset.mem_union, Finset.mem_image, mem_hex, mem_box, rot, Prod.mk.injEq,
    Prod.exists, abs_le, zero_mul, zero_add]
  constructor
  · rintro (h | ⟨a, b, h, rfl, rfl⟩) <;> omega
  · intro h
    by_cases hxy : -B ≤ x + y ∧ x + y ≤ B
    · left; omega
    · right
      refine ⟨-y, x, ?_, rfl, by ring⟩
      omega

/-- The effective order on the hexagon `T_B`: `ρ = r` for the orders `2, 3, 6` that
    stabilise it, and `ρ(4) = 4|T_B|/|[−B,B]²|`. -/
noncomputable def rhoHex (B r : ℕ) : ℝ :=
  if r = 4 then 4 * (3 * (B : ℝ) ^ 2 + 3 * B + 1) / (2 * (B : ℝ) + 1) ^ 2 else r

/-- The effective order on the box `[−B,B]²`: `ρ = r` for the orders `2, 4` that stabilise
    it, and `ρ(r) = r|box|/|Ω_B|` for `r = 3, 6`. -/
noncomputable def rhoBox (B r : ℕ) : ℝ :=
  if r = 6 then 6 * (2 * (B : ℝ) + 1) ^ 2 / (6 * (B : ℝ) ^ 2 + 6 * B + 1)
  else if r = 3 then 3 * (2 * (B : ℝ) + 1) ^ 2 / (6 * (B : ℝ) ^ 2 + 6 * B + 1)
  else r

theorem rhoHex_four_eq (B : ℕ) :
    rhoHex B 4 = PSCount.rho 4 ((hex (B : ℤ)).card) ((box (B : ℤ)).card) := by
  rw [rhoHex, if_pos rfl, PSCount.rho, card_hex, card_box]
  push_cast
  ring

theorem rhoBox_six_eq (B : ℕ) :
    rhoBox B 6 = PSCount.rho 6 ((box (B : ℤ)).card) ((DigitLattice.closure (B : ℤ)).card) := by
  rw [rhoBox, if_pos rfl, PSCount.rho, card_box, card_closure]
  push_cast
  ring

theorem rhoBox_three_eq (B : ℕ) :
    rhoBox B 3 = PSCount.rho 3 ((box (B : ℤ)).card) ((DigitLattice.closure (B : ℤ)).card) := by
  rw [rhoBox, if_neg (by norm_num), if_pos rfl, PSCount.rho, card_box, card_closure]
  push_cast
  ring

theorem rhoHex_of_ne {B r : ℕ} (h : r ≠ 4) : rhoHex B r = r := by
  rw [rhoHex, if_neg h]

theorem rhoBox_two (B : ℕ) : rhoBox B 2 = 2 := by
  rw [rhoBox, if_neg (by norm_num), if_neg (by norm_num)]
  norm_num

theorem rhoBox_four (B : ℕ) : rhoBox B 4 = 4 := by
  rw [rhoBox, if_neg (by norm_num), if_neg (by norm_num)]
  norm_num

theorem rhoHex_four_bounds (B : ℕ) : 3 < rhoHex B 4 ∧ rhoHex B 4 ≤ 4 := by
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hpos : (0 : ℝ) < (2 * (B : ℝ) + 1) ^ 2 := by positivity
  rw [rhoHex, if_pos rfl]
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    nlinarith

theorem rhoBox_six_bounds (B : ℕ) : 4 < rhoBox B 6 ∧ rhoBox B 6 ≤ 6 := by
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hpos : (0 : ℝ) < 6 * (B : ℝ) ^ 2 + 6 * B + 1 := by positivity
  rw [rhoBox, if_pos rfl]
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    nlinarith

theorem rhoBox_three_bounds (B : ℕ) : 2 < rhoBox B 3 ∧ rhoBox B 3 ≤ 3 := by
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hpos : (0 : ℝ) < 6 * (B : ℝ) ^ 2 + 6 * B + 1 := by positivity
  rw [rhoBox, if_neg (by norm_num), if_pos rfl]
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    nlinarith

end Rho

/-! ## 4. The column "`r⋆` on the hexagon" of Proposition 6 -/
section HexColumn

/-- `p ≡ 1 (mod 12)`, hexagon: `r⋆ = 6`. -/
theorem rstar_hex_one {p : ℕ} (h : p % 12 = 1) (B : ℕ) :
    sel (rhoHex B) Cost.nu (availSet p) = 6 := by
  rw [availSet_one h]
  refine sel_eq_of _ _ (by simp) ?_
  intro r hr hne
  left
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  have h6 : rhoHex B 6 = 6 := by rw [rhoHex_of_ne (by norm_num)]; norm_num
  rcases hr with rfl | rfl | rfl | rfl
  · rw [h6, rhoHex_of_ne (by norm_num)]; norm_num
  · rw [h6, rhoHex_of_ne (by norm_num)]; norm_num
  · rw [h6]; linarith [(rhoHex_four_bounds B).2]
  · exact absurd rfl hne

/-- `p ≡ 5 (mod 12)`, hexagon: `r⋆ = 4`. -/
theorem rstar_hex_five {p : ℕ} (h : p % 12 = 5) (B : ℕ) :
    sel (rhoHex B) Cost.nu (availSet p) = 4 := by
  rw [availSet_five h]
  refine sel_eq_of _ _ (by simp) ?_
  intro r hr hne
  left
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · rw [rhoHex_of_ne (by norm_num)]
    have := (rhoHex_four_bounds B).1
    norm_num
    linarith
  · exact absurd rfl hne

/-- `p ≡ 7 (mod 12)`, hexagon: `r⋆ = 6`. -/
theorem rstar_hex_seven {p : ℕ} (h : p % 12 = 7) (B : ℕ) :
    sel (rhoHex B) Cost.nu (availSet p) = 6 := by
  rw [availSet_seven h]
  refine sel_eq_of _ _ (by simp) ?_
  intro r hr hne
  left
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  have h6 : rhoHex B 6 = 6 := by rw [rhoHex_of_ne (by norm_num)]; norm_num
  rcases hr with rfl | rfl | rfl
  · rw [h6, rhoHex_of_ne (by norm_num)]; norm_num
  · rw [h6, rhoHex_of_ne (by norm_num)]; norm_num
  · exact absurd rfl hne

/-- `p ≡ 11 (mod 12)`: `r⋆ = 2` on every region. -/
theorem rstar_eleven {p : ℕ} (h : p % 12 = 11) (ρ : ℕ → ℝ) :
    sel ρ Cost.nu (availSet p) = 2 := by
  rw [availSet_eleven h]
  refine sel_eq_of _ _ (by simp) ?_
  intro r hr hne
  simp only [Finset.mem_singleton] at hr
  exact absurd hr hne

theorem rstar_hex_eleven {p : ℕ} (h : p % 12 = 11) (B : ℕ) :
    sel (rhoHex B) Cost.nu (availSet p) = 2 := rstar_eleven h _

end HexColumn

/-! ## 5. The column "`r⋆` on the box" of Proposition 6 -/
section BoxColumn

/-- `p ≡ 5 (mod 12)`, box: `r⋆ = 4`. -/
theorem rstar_box_five {p : ℕ} (h : p % 12 = 5) (B : ℕ) :
    sel (rhoBox B) Cost.nu (availSet p) = 4 := by
  rw [availSet_five h]
  refine sel_eq_of _ _ (by simp) ?_
  intro r hr hne
  left
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · rw [rhoBox_two, rhoBox_four]; norm_num
  · exact absurd rfl hne

/-- `p ≡ 7 (mod 12)`, box: `r⋆ = 6` (through the closure). -/
theorem rstar_box_seven {p : ℕ} (h : p % 12 = 7) (B : ℕ) :
    sel (rhoBox B) Cost.nu (availSet p) = 6 := by
  rw [availSet_seven h]
  refine sel_eq_of _ _ (by simp) ?_
  intro r hr hne
  left
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  have h6 := (rhoBox_six_bounds B).1
  rcases hr with rfl | rfl | rfl
  · rw [rhoBox_two]; linarith
  · linarith [(rhoBox_three_bounds B).2]
  · exact absurd rfl hne

theorem rstar_box_eleven {p : ℕ} (h : p % 12 = 11) (B : ℕ) :
    sel (rhoBox B) Cost.nu (availSet p) = 2 := rstar_eleven h _

/-- **NEGATIVE: the selector as worded returns `6`, not `4`, on the box for
    `p ≡ 1 (mod 12)`.**  `ρ_box(6) = 4 + 2/|Ω_B|` is strictly larger than `ρ_box(4) = 4` at
    every `B`, so `argmax ρ` is `6` and the tie-break by `ν` never applies. -/
theorem rstar_box_one_literal {p : ℕ} (h : p % 12 = 1) (B : ℕ) :
    sel (rhoBox B) Cost.nu (availSet p) = 6 := by
  rw [availSet_one h]
  refine sel_eq_of _ _ (by simp) ?_
  intro r hr hne
  left
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  have h6 := (rhoBox_six_bounds B).1
  rcases hr with rfl | rfl | rfl | rfl
  · rw [rhoBox_two]; linarith
  · linarith [(rhoBox_three_bounds B).2]
  · rw [rhoBox_four]; exact h6
  · exact absurd rfl hne

/-- The leading-order effective orders on the box: `ρ̄(6) = 4` and `ρ̄(3) = 2`, the limits
    of `ρ_box(6) = 4 + 2/|Ω_B|` and `ρ_box(3) = 2 + 1/|Ω_B|` as `B → ∞`. -/
noncomputable def rhoBoxLead (r : ℕ) : ℝ :=
  if r = 6 then 4 else if r = 3 then 2 else r

/-- The exact effective orders differ from the leading-order ones by `O(B⁻²)`:
    `ρ_box(6) − 4 = 2/|Ω_B|` and `ρ_box(3) − 2 = 1/|Ω_B|`. -/
theorem rhoBox_sub_lead (B : ℕ) :
    rhoBox B 6 - rhoBoxLead 6 = 2 / (6 * (B : ℝ) ^ 2 + 6 * B + 1) ∧
    rhoBox B 3 - rhoBoxLead 3 = 1 / (6 * (B : ℝ) ^ 2 + 6 * B + 1) := by
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hpos : (6 * (B : ℝ) ^ 2 + 6 * B + 1) ≠ 0 := by positivity
  constructor
  · rw [rhoBox, if_pos rfl, rhoBoxLead, if_pos rfl]
    field_simp
    ring
  · rw [rhoBox, if_neg (by norm_num), if_pos rfl, rhoBoxLead, if_neg (by norm_num), if_pos rfl]
    field_simp
    ring

/-- **`p ≡ 1 (mod 12)`, box, with the leading-order `ρ̄`: `r⋆ = 4`.**  Orders four and six
    tie at `ρ̄ = 4` and the alignment count `ν(4) = 0 < ν(6) = 1` decides. -/
theorem rstar_box_one_leading {p : ℕ} (h : p % 12 = 1) :
    sel rhoBoxLead Cost.nu (availSet p) = 4 := by
  rw [availSet_one h]
  refine sel_eq_of _ _ (by simp) ?_
  intro r hr hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · left; simp only [rhoBoxLead]; norm_num
  · left; simp only [rhoBoxLead]; norm_num
  · exact absurd rfl hne
  · right
    refine ⟨by simp only [rhoBoxLead]; norm_num, ?_⟩
    rw [Cost.nu_four, Cost.nu_six]
    norm_num

theorem rstar_box_lead_five {p : ℕ} (h : p % 12 = 5) :
    sel rhoBoxLead Cost.nu (availSet p) = 4 := by
  rw [availSet_five h]
  refine sel_eq_of _ _ (by simp) ?_
  intro r hr hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · left; simp only [rhoBoxLead]; norm_num
  · exact absurd rfl hne

theorem rstar_box_lead_seven {p : ℕ} (h : p % 12 = 7) :
    sel rhoBoxLead Cost.nu (availSet p) = 6 := by
  rw [availSet_seven h]
  refine sel_eq_of _ _ (by simp) ?_
  intro r hr hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · left; simp only [rhoBoxLead]; norm_num
  · left; simp only [rhoBoxLead]; norm_num
  · exact absurd rfl hne

theorem rstar_box_lead_eleven {p : ℕ} (h : p % 12 = 11) :
    sel rhoBoxLead Cost.nu (availSet p) = 2 := rstar_eleven h _

end BoxColumn

/-! ## 6. Cost: where "ρ^{-1/2} dominates ν" holds and where it does not -/
section Dominance

/-- The modelled cost of an order-`r` filter whose orbit closure has `Ω` points:
    `2√(Ω/r) + ν(r)` (`Ω/r = |T|/ρ`). -/
noncomputable def cost (Ω : ℝ) (r : ℕ) : ℝ := 2 * Real.sqrt (Ω / r) + Cost.nu r

/-- **On the box, order four is the strict cost optimum among `{2, 3, 4, 6}` at every `B`.**
    In particular `cost(6) > cost(4)` although `ρ(6) > ρ(4)`: for this pair the alignment
    term decides against the larger effective order, at every degree. -/
theorem box_cost_four_lt (B : ℕ) :
    cost ((2 * (B : ℝ) + 1) ^ 2) 4 < cost ((2 * (B : ℝ) + 1) ^ 2) 2 ∧
    cost ((2 * (B : ℝ) + 1) ^ 2) 4 < cost (6 * (B : ℝ) ^ 2 + 6 * B + 1) 3 ∧
    cost ((2 * (B : ℝ) + 1) ^ 2) 4 < cost (6 * (B : ℝ) ^ 2 + 6 * B + 1) 6 := by
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have h4 : cost ((2 * (B : ℝ) + 1) ^ 2) 4 = 2 * (B : ℝ) + 1 := by
    have e : (2 * (B : ℝ) + 1) ^ 2 / ((4 : ℕ) : ℝ) = ((2 * (B : ℝ) + 1) / 2) ^ 2 := by
      push_cast; ring
    rw [cost, e, Real.sqrt_sq (by positivity), Cost.nu_four]
    push_cast
    ring
  rw [h4]
  refine ⟨?_, ?_, ?_⟩
  · have hs : (2 * (B : ℝ) + 1) / 2 < Real.sqrt ((2 * (B : ℝ) + 1) ^ 2 / ((2 : ℕ) : ℝ)) := by
      rw [Real.lt_sqrt (by positivity)]
      push_cast
      nlinarith
    rw [cost, Cost.nu_two]
    push_cast
    linarith
  · have hs : (2 * (B : ℝ) + 1) / 2
        < Real.sqrt ((6 * (B : ℝ) ^ 2 + 6 * B + 1) / ((3 : ℕ) : ℝ)) := by
      rw [Real.lt_sqrt (by positivity)]
      push_cast
      nlinarith
    rw [cost, Cost.nu_three]
    push_cast
    linarith
  · have hs : (B : ℝ) < Real.sqrt ((6 * (B : ℝ) ^ 2 + 6 * B + 1) / ((6 : ℕ) : ℝ)) := by
      rw [Real.lt_sqrt hB]
      push_cast
      nlinarith
    rw [cost, Cost.nu_six]
    push_cast
    linarith

/-- **Dominance of `ρ^{-1/2}` over the alignment term, with an explicit bound.**  If two
    effective orders satisfy `ρ' ≥ (4/3)ρ` (the smallest ratio between distinct effective
    orders in the paper) and the region has `|T| ≥ 14ρ` points, then
    `2√(|T|/ρ') + 1 < 2√(|T|/ρ)`: the larger effective order is cheaper even after paying a
    full unit of alignment. -/
theorem dominance {N ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 4 / 3 * ρ ≤ ρ') (hN : 14 * ρ ≤ N) :
    2 * Real.sqrt (N / ρ') + 1 < 2 * Real.sqrt (N / ρ) := by
  have hρ'pos : 0 < ρ' := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hq : 14 ≤ N / ρ := (le_div_iff₀ hρ).mpr hN
  have hq' : N / ρ' ≤ 3 / 4 * (N / ρ) := by
    rw [div_le_iff₀ hρ'pos]
    have h1 : N = 3 / 4 * (N / ρ) * (4 / 3 * ρ) := by
      field_simp
    have h2 : 3 / 4 * (N / ρ) * (4 / 3 * ρ) ≤ 3 / 4 * (N / ρ) * ρ' :=
      mul_le_mul_of_nonneg_left hρ' (by positivity)
    linarith
  have hx0 : 0 ≤ Real.sqrt (N / ρ) := Real.sqrt_nonneg _
  have hy0 : 0 ≤ Real.sqrt (N / ρ') := Real.sqrt_nonneg _
  have hx2 : Real.sqrt (N / ρ) ^ 2 = N / ρ := Real.sq_sqrt (by positivity)
  have hy2 : Real.sqrt (N / ρ') ^ 2 = N / ρ' := Real.sq_sqrt (by positivity)
  set x := Real.sqrt (N / ρ) with hx
  set y := Real.sqrt (N / ρ') with hy
  by_contra hcon
  have hle : 2 * x ≤ 2 * y + 1 := not_lt.mp hcon
  have hx1 : 1 ≤ x := by
    by_contra hlt
    have hlt' : x < 1 := not_le.mp hlt
    nlinarith
  have h1 : (2 * x - 1) ^ 2 ≤ (2 * y) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h2 : x ^ 2 - 4 * x + 1 ≤ 0 := by nlinarith
  have h3 : 15 / 4 ≤ x := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by linarith : (0 : ℝ) ≤ x - 1 / 4)]

/-- **The bound is needed.**  On the hexagon at `B = 1` (`|T| = 7`), order three
    (`ρ = 3`, `ν = 0`, cost `2√(7/3)`) is cheaper than order six (`ρ = 6`, `ν = 1`, cost
    `2√(7/6) + 1`), although order six has the larger effective order. -/
theorem dominance_fails_small :
    cost 7 3 < cost 7 6 := by
  have h1 : Real.sqrt ((7 : ℝ) / ((3 : ℕ) : ℝ)) < 15276 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2 : (27 : ℝ) / 25 < Real.sqrt ((7 : ℝ) / ((6 : ℕ) : ℝ)) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [cost, cost, Cost.nu_three, Cost.nu_six]
  push_cast
  push_cast at h1 h2
  linarith

/-- **On the hexagon with `B ≥ 4`, order six beats every effective order `ρ ≤ 4`**, the
    alignment unit of order six included (`|T_B| = 3B² + 3B + 1 ≥ 61 ≥ 14 · 4`). -/
theorem hex_cost_optimal {B : ℕ} (hB : 4 ≤ B) {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 4) :
    2 * Real.sqrt ((3 * (B : ℝ) ^ 2 + 3 * B + 1) / 6) + 1
      < 2 * Real.sqrt ((3 * (B : ℝ) ^ 2 + 3 * B + 1) / ρ) := by
  have hB' : (4 : ℝ) ≤ B := by exact_mod_cast hB
  refine dominance hρ (by linarith) ?_
  nlinarith

end Dominance

end RestSelector
