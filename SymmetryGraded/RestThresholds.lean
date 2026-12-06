/-
  RestThresholds.lean

  Theorem "Two-level feasibility" (Section 3.3) and Corollary "Coverage, independent of the
  region" (Appendix A.7) of
  "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping": what is true of the
  thresholds `p ≳ 8B²` (box, order four), `p ≳ 4B²` (hexagon, order six), `p ≳ 12B²` (box
  closure, order six), and of the band `4B² ≲ p ≲ 8B²`.

  `LatticeMin.box_constants`, `LatticeMin.hex_constants`, `Closure.closure_constants` prove
  that the constants `8, 4, 12` are SUFFICIENT (`cB² < p ⟹ φ_A` injective).  Here:

  * `box_family`, `hex_family`, `closure_family`
        explicit families just below each threshold where injectivity FAILS, for every
        `B ≥ 1`:
          `p = 8B² − 4B + 1`,  `A = 1 − 4B`  (`A² + 1 = 2p`),      box `[−B,B]²`;
          `p = 4B² − 2B + 1`,  `A = 1 − 2B`  (`A² − A + 1 = p`),   hexagon `T_B`;
          `p = 12B² − 6B + 1`, `A = 2 − 6B`  (`A² − A + 1 = 3p`),  box and box closure.
        No primality is used: these are statements about the modulus `p`;
  * `eight_optimal`, `four_optimal`, `twelve_optimal`
        hence no constant `c < 8` (resp. `4`, `12`) is sufficient for all moduli;
  * `box_prime_witness`, `hex_prime_witness`, `closure_prime_witness`
        the same failure at PRIMES: `p = 79601` (`B = 100`, `p/B² > 7.96`),
        `p = 4062241` (`B = 1008`, `p/B² > 3.998`), `p = 11994001` (`B = 1000`,
        `p/B² > 11.994`).  That the families contain infinitely many primes is a case of
        Bunyakovsky's conjecture and is not proved;
  * `box_family_inj`, `four_necessary_optimal`
        conversely, `p = 4B² + 8B + 5`, `A = 2B + 2` (`A² + 1 = p`) is injective on the box:
        the NECESSARY constant `4` of the box cannot be raised either.  So on the box the
        threshold is not a single constant: `p > 8B²` suffices, `p > 4B²` is necessary,
        and both are optimal;
  * `band_mixed`
        NEGATIVE for Corollary 4: "order four is not `B`-injective for `4B² ≲ p ≲ 8B²`" is
        false as a universal statement.  At `B = 4` the primes `101` and `113` both lie in
        `(4B², 8B²) = (64, 128)` and are `≡ 1 (mod 4)`; order four is injective on the box
        for `p = 101` (`A = 10`) and not injective for `p = 113` (`A = −15`);
  * `band_true`
        the band statement in its strongest true form: `p ≤ 4B²` ⟹ order four not
        injective on the box; `4B² < p` ⟹ order six injective on the hexagon;
        `8B² < p` ⟹ order four injective on the box;
  * `infinite_primes_mod_twelve`, `infinite_primes_seven_mod_twelve`,
    `coverage_seven_mod_twelve`
        Dirichlet (Mathlib `Nat.infinite_setOf_prime_and_eq_mod`): there are infinitely
        many primes in each class `1, 5, 7, 11 (mod 12)`; for the infinitely many primes
        `p ≡ 7 (mod 12)` no order-four radix exists and an order-six one does, and order
        six is injective on the hexagon as soon as `4B² < p`.

  NOT proved: that the primes `≡ 7 (mod 12)` have natural density `1/4` among the primes
  (Mathlib has Dirichlet's theorem in the form "infinitely many", not the prime number
  theorem for arithmetic progressions).
-/
import Mathlib
import SymmetryGraded.Lattice
import SymmetryGraded.LatticeMin
import SymmetryGraded.Closure
import SymmetryGraded.Radix
import SymmetryGraded.Coverage

namespace RestThresholds

open DigitLattice LatticeMin

/-! ## 1. Families just below the sufficient thresholds -/
section Families

/-- **Box, order four: failure just below `8B²`.**  For `p = 8B² − 4B + 1` and
    `A = 1 − 4B`: `A² + 1 = 2p`, `p < 8B²`, and `φ_A` is not injective on `[−B,B]²` (the
    kernel vector `(2B, 2B − 1)` has `‖·‖∞ = 2B`). -/
theorem box_family {B : ℤ} (hB : 1 ≤ B) {p : ℕ} (hp : (p : ℤ) = 8 * B ^ 2 - 4 * B + 1) :
    (p : ℤ) ∣ (1 - 4 * B) ^ 2 + 1 ∧ (p : ℤ) < 8 * B ^ 2 ∧
    ¬ Set.InjOn (phi (((1 - 4 * B : ℤ)) : ZMod p)) (box B) := by
  refine ⟨⟨2, by rw [hp]; ring⟩, by rw [hp]; linarith, ?_⟩
  intro hinj
  rw [injOn_box_iff] at hinj
  have hker : phi (((1 - 4 * B : ℤ)) : ZMod p) (2 * B, 2 * B - 1) = 0 := by
    rw [phi_zmod_eq_zero_iff]
    exact ⟨-1, by rw [hp]; ring⟩
  have hne : ((2 * B, 2 * B - 1) : ℤ × ℤ) ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.fst h0
    simp only [Prod.fst_zero] at h1
    linarith
  have h := hinj _ hker hne
  simp only [boxNorm] at h
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_left (by linarith)] at h
  exact lt_irrefl _ h

/-- **Hexagon, order six: failure just below `4B²`.**  For `p = 4B² − 2B + 1` and
    `A = 1 − 2B`: `A² − A + 1 = p`, `p < 4B²`, and `φ_A` is not injective on `T_B` (the
    kernel vector `(2B, −1)` has hexagon norm `2B`). -/
theorem hex_family {B : ℤ} (hB : 1 ≤ B) {p : ℕ} (hp : (p : ℤ) = 4 * B ^ 2 - 2 * B + 1) :
    (p : ℤ) ∣ (1 - 2 * B) ^ 2 - (1 - 2 * B) + 1 ∧ (p : ℤ) < 4 * B ^ 2 ∧
    ¬ Set.InjOn (phi (((1 - 2 * B : ℤ)) : ZMod p)) (hex B) := by
  refine ⟨⟨1, by rw [hp]; ring⟩, by rw [hp]; linarith, ?_⟩
  intro hinj
  rw [injOn_hex_iff] at hinj
  have hker : phi (((1 - 2 * B : ℤ)) : ZMod p) (2 * B, -1) = 0 := by
    rw [phi_zmod_eq_zero_iff]
    exact ⟨-1, by rw [hp]; ring⟩
  have hne : ((2 * B, -1) : ℤ × ℤ) ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.fst h0
    simp only [Prod.fst_zero] at h1
    linarith
  have h := hinj _ hker hne
  simp only [OrderSix.hexNorm] at h
  have e1 : |2 * B| = 2 * B := abs_of_nonneg (by linarith)
  have e2 : |(-1 : ℤ)| = 1 := by norm_num
  have e3 : |2 * B + -1| = 2 * B - 1 := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [e1, e2, e3, max_eq_left (max_le (by linarith) (by linarith))] at h
  exact lt_irrefl _ h

/-- **Box closure, order six: failure just below `12B²`.**  For `p = 12B² − 6B + 1` and
    `A = 2 − 6B`: `A² − A + 1 = 3p`, `p < 12B²`, and `φ_A` is not injective on the box
    `[−B,B]²`, hence not on its closure `Ω_B` (the kernel vector `(2B, 2B − 1)` lies in
    `[−2B, 2B]²`). -/
theorem closure_family {B : ℤ} (hB : 1 ≤ B) {p : ℕ}
    (hp : (p : ℤ) = 12 * B ^ 2 - 6 * B + 1) :
    (p : ℤ) ∣ (2 - 6 * B) ^ 2 - (2 - 6 * B) + 1 ∧ (p : ℤ) < 12 * B ^ 2 ∧
    ¬ Set.InjOn (phi (((2 - 6 * B : ℤ)) : ZMod p)) (box B) ∧
    ¬ Set.InjOn (phi (((2 - 6 * B : ℤ)) : ZMod p)) (DigitLattice.closure B) := by
  have hbox : ¬ Set.InjOn (phi (((2 - 6 * B : ℤ)) : ZMod p)) (box B) := by
    intro hinj
    rw [injOn_box_iff] at hinj
    have hker : phi (((2 - 6 * B : ℤ)) : ZMod p) (2 * B, 2 * B - 1) = 0 := by
      rw [phi_zmod_eq_zero_iff]
      exact ⟨-1, by rw [hp]; ring⟩
    have hne : ((2 * B, 2 * B - 1) : ℤ × ℤ) ≠ 0 := by
      intro h0
      have h1 := congrArg Prod.fst h0
      simp only [Prod.fst_zero] at h1
      linarith
    have h := hinj _ hker hne
    simp only [boxNorm] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      max_eq_left (by linarith)] at h
    exact lt_irrefl _ h
  refine ⟨⟨3, by rw [hp]; ring⟩, by rw [hp]; linarith, hbox, ?_⟩
  intro hinj
  apply hbox
  apply Set.InjOn.mono _ hinj
  intro v hv
  exact Finset.mem_coe.mpr (box_subset_closure B (Finset.mem_coe.mp hv))

/-- **Box, order four: injectivity just above `4B²`.**  For `p = 4B² + 8B + 5` and
    `A = 2B + 2`: `A² + 1 = p` and `φ_A` is injective on `[−B,B]²`. -/
theorem box_family_inj {B : ℤ} (hB : 0 ≤ B) {p : ℕ} (hp : (p : ℤ) = 4 * B ^ 2 + 8 * B + 5) :
    (p : ℤ) ∣ (2 * B + 2) ^ 2 + 1 ∧
    Set.InjOn (phi (((2 * B + 2 : ℤ)) : ZMod p)) (box B) := by
  refine ⟨⟨1, by rw [hp]; ring⟩, ?_⟩
  have habs : |2 * B + 2| = 2 * B + 2 := abs_of_nonneg (by linarith)
  rintro ⟨η₁, l₁⟩ h1 ⟨η₂, l₂⟩ h2 heq
  rw [Finset.mem_coe, mem_box] at h1 h2
  exact box_injective_zmod (2 * B + 2) p B (by rw [habs]; linarith)
    (by rw [habs, hp]; nlinarith) h1.1 h1.2 h2.1 h2.2 heq

end Families

/-! ## 2. The constants are optimal over all moduli -/
section Optimal

/-- **No constant below `8` is sufficient on the box.**  For every rational `c/d < 8` there
    are `B ≥ 1`, a modulus `p > (c/d)B²` and an `A` with `A² ≡ −1 (mod p)` such that `φ_A`
    is not injective on `[−B,B]²`. -/
theorem eight_optimal (c d : ℕ) (hd : 0 < d) (hc : c < 8 * d) :
    ∃ (B p : ℕ) (A : ℤ), 1 ≤ B ∧ c * B ^ 2 < d * p ∧ (p : ℤ) ∣ A ^ 2 + 1 ∧
      ¬ Set.InjOn (phi ((A : ℤ) : ZMod p)) (box (B : ℤ)) := by
  have hle : 4 * (4 * d) ≤ 8 * (4 * d) ^ 2 := by nlinarith
  have hpz : ((8 * (4 * d) ^ 2 - 4 * (4 * d) + 1 : ℕ) : ℤ)
      = 8 * ((4 * d : ℕ) : ℤ) ^ 2 - 4 * ((4 * d : ℕ) : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hle]
    push_cast
    ring
  have hB : (1 : ℤ) ≤ ((4 * d : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ 4 * d)
  obtain ⟨h1, _, h3⟩ := box_family hB hpz
  refine ⟨4 * d, 8 * (4 * d) ^ 2 - 4 * (4 * d) + 1, 1 - 4 * ((4 * d : ℕ) : ℤ),
    by omega, ?_, h1, h3⟩
  have hcz : (c : ℤ) ≤ 8 * d - 1 := by
    have : c + 1 ≤ 8 * d := hc
    have h' : ((c + 1 : ℕ) : ℤ) ≤ ((8 * d : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have h2 : (c : ℤ) * (16 * (d : ℤ) ^ 2) ≤ (8 * d - 1) * (16 * (d : ℤ) ^ 2) :=
    mul_le_mul_of_nonneg_right hcz (by positivity)
  have hz : (c : ℤ) * ((4 * d : ℕ) : ℤ) ^ 2
      < (d : ℤ) * ((8 * (4 * d) ^ 2 - 4 * (4 * d) + 1 : ℕ) : ℤ) := by
    rw [hpz]
    push_cast
    nlinarith
  exact_mod_cast hz

/-- **No constant below `4` is sufficient on the hexagon.** -/
theorem four_optimal (c d : ℕ) (hd : 0 < d) (hc : c < 4 * d) :
    ∃ (B p : ℕ) (A : ℤ), 1 ≤ B ∧ c * B ^ 2 < d * p ∧ (p : ℤ) ∣ A ^ 2 - A + 1 ∧
      ¬ Set.InjOn (phi ((A : ℤ) : ZMod p)) (hex (B : ℤ)) := by
  have hle : 2 * (2 * d) ≤ 4 * (2 * d) ^ 2 := by nlinarith
  have hpz : ((4 * (2 * d) ^ 2 - 2 * (2 * d) + 1 : ℕ) : ℤ)
      = 4 * ((2 * d : ℕ) : ℤ) ^ 2 - 2 * ((2 * d : ℕ) : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hle]
    push_cast
    ring
  have hB : (1 : ℤ) ≤ ((2 * d : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ 2 * d)
  obtain ⟨h1, _, h3⟩ := hex_family hB hpz
  refine ⟨2 * d, 4 * (2 * d) ^ 2 - 2 * (2 * d) + 1, 1 - 2 * ((2 * d : ℕ) : ℤ),
    by omega, ?_, h1, h3⟩
  have hcz : (c : ℤ) ≤ 4 * d - 1 := by
    have : c + 1 ≤ 4 * d := hc
    have h' : ((c + 1 : ℕ) : ℤ) ≤ ((4 * d : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have h2 : (c : ℤ) * (4 * (d : ℤ) ^ 2) ≤ (4 * d - 1) * (4 * (d : ℤ) ^ 2) :=
    mul_le_mul_of_nonneg_right hcz (by positivity)
  have hz : (c : ℤ) * ((2 * d : ℕ) : ℤ) ^ 2
      < (d : ℤ) * ((4 * (2 * d) ^ 2 - 2 * (2 * d) + 1 : ℕ) : ℤ) := by
    rw [hpz]
    push_cast
    nlinarith
  exact_mod_cast hz

/-- **No constant below `12` is sufficient on the box closure.** -/
theorem twelve_optimal (c d : ℕ) (hd : 0 < d) (hc : c < 12 * d) :
    ∃ (B p : ℕ) (A : ℤ), 1 ≤ B ∧ c * B ^ 2 < d * p ∧ (p : ℤ) ∣ A ^ 2 - A + 1 ∧
      ¬ Set.InjOn (phi ((A : ℤ) : ZMod p)) (DigitLattice.closure (B : ℤ)) := by
  have hle : 6 * (6 * d) ≤ 12 * (6 * d) ^ 2 := by nlinarith
  have hpz : ((12 * (6 * d) ^ 2 - 6 * (6 * d) + 1 : ℕ) : ℤ)
      = 12 * ((6 * d : ℕ) : ℤ) ^ 2 - 6 * ((6 * d : ℕ) : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hle]
    push_cast
    ring
  have hB : (1 : ℤ) ≤ ((6 * d : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ 6 * d)
  obtain ⟨h1, _, _, h4⟩ := closure_family hB hpz
  refine ⟨6 * d, 12 * (6 * d) ^ 2 - 6 * (6 * d) + 1, 2 - 6 * ((6 * d : ℕ) : ℤ),
    by omega, ?_, h1, h4⟩
  have hcz : (c : ℤ) ≤ 12 * d - 1 := by
    have : c + 1 ≤ 12 * d := hc
    have h' : ((c + 1 : ℕ) : ℤ) ≤ ((12 * d : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h'
    linarith
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have h2 : (c : ℤ) * (36 * (d : ℤ) ^ 2) ≤ (12 * d - 1) * (36 * (d : ℤ) ^ 2) :=
    mul_le_mul_of_nonneg_right hcz (by positivity)
  have hz : (c : ℤ) * ((6 * d : ℕ) : ℤ) ^ 2
      < (d : ℤ) * ((12 * (6 * d) ^ 2 - 6 * (6 * d) + 1 : ℕ) : ℤ) := by
    rw [hpz]
    push_cast
    nlinarith
  exact_mod_cast hz

/-- **The necessary constant `4` of the box cannot be raised.**  For every rational
    `c/d > 4` there are `B ≥ 1`, a modulus `p < (c/d)B²` and an `A` with
    `A² ≡ −1 (mod p)` such that `φ_A` IS injective on `[−B,B]²`. -/
theorem four_necessary_optimal (c d : ℕ) (hd : 0 < d) (hc : 4 * d < c) :
    ∃ (B p : ℕ) (A : ℤ), 1 ≤ B ∧ d * p < c * B ^ 2 ∧ (p : ℤ) ∣ A ^ 2 + 1 ∧
      Set.InjOn (phi ((A : ℤ) : ZMod p)) (box (B : ℤ)) := by
  have hpz : ((4 * (13 * d) ^ 2 + 8 * (13 * d) + 5 : ℕ) : ℤ)
      = 4 * ((13 * d : ℕ) : ℤ) ^ 2 + 8 * ((13 * d : ℕ) : ℤ) + 5 := by
    push_cast
    ring
  have hB : (0 : ℤ) ≤ ((13 * d : ℕ) : ℤ) := Int.natCast_nonneg _
  obtain ⟨h1, h2⟩ := box_family_inj hB hpz
  refine ⟨13 * d, 4 * (13 * d) ^ 2 + 8 * (13 * d) + 5, 2 * ((13 * d : ℕ) : ℤ) + 2,
    by omega, ?_, h1, h2⟩
  have hcz : (4 : ℤ) * d + 1 ≤ c := by
    have : 4 * d + 1 ≤ c := hc
    exact_mod_cast this
  have hdz : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have h3 : (4 * (d : ℤ) + 1) * (169 * (d : ℤ) ^ 2) ≤ (c : ℤ) * (169 * (d : ℤ) ^ 2) :=
    mul_le_mul_of_nonneg_right hcz (by positivity)
  have hz : (d : ℤ) * ((4 * (13 * d) ^ 2 + 8 * (13 * d) + 5 : ℕ) : ℤ)
      < (c : ℤ) * ((13 * d : ℕ) : ℤ) ^ 2 := by
    rw [hpz]
    push_cast
    nlinarith
  exact_mod_cast hz

end Optimal

/-! ## 3. Prime witnesses -/
section PrimeWitnesses

/-- **A prime just below `8B²` at which order four fails on the box.**  `p = 79601` is
    prime, `B = 100`, `7.96·B² < p < 8B²`, and `φ_A` is not injective on `[−100, 100]²` for
    the order-four radix `A = −399`. -/
theorem box_prime_witness :
    ∃ (B p : ℕ) (A : ℤ), B = 100 ∧ p = 79601 ∧ p.Prime ∧ 796 * B ^ 2 < 100 * p ∧
      p < 8 * B ^ 2 ∧ (p : ℤ) ∣ A ^ 2 + 1 ∧
      ¬ Set.InjOn (phi ((A : ℤ) : ZMod p)) (box (B : ℤ)) := by
  have h := box_family (B := ((100 : ℕ) : ℤ)) (p := 79601) (by norm_num) (by norm_num)
  exact ⟨100, 79601, 1 - 4 * ((100 : ℕ) : ℤ), rfl, rfl, by norm_num, by norm_num,
    by norm_num, h.1, h.2.2⟩

/-- **A prime just below `4B²` at which order six fails on the hexagon.**  `p = 4062241` is
    prime, `B = 1008`, `3.998·B² < p < 4B²`. -/
theorem hex_prime_witness :
    ∃ (B p : ℕ) (A : ℤ), B = 1008 ∧ p = 4062241 ∧ p.Prime ∧ 3998 * B ^ 2 < 1000 * p ∧
      p < 4 * B ^ 2 ∧ (p : ℤ) ∣ A ^ 2 - A + 1 ∧
      ¬ Set.InjOn (phi ((A : ℤ) : ZMod p)) (hex (B : ℤ)) := by
  have h := hex_family (B := ((1008 : ℕ) : ℤ)) (p := 4062241) (by norm_num) (by norm_num)
  exact ⟨1008, 4062241, 1 - 2 * ((1008 : ℕ) : ℤ), rfl, rfl, by norm_num, by norm_num,
    by norm_num, h.1, h.2.2⟩

/-- **A prime just below `12B²` at which order six fails on the box closure** (and already
    on the box).  `p = 11994001` is prime, `B = 1000`, `11.994·B² < p < 12B²`. -/
theorem closure_prime_witness :
    ∃ (B p : ℕ) (A : ℤ), B = 1000 ∧ p = 11994001 ∧ p.Prime ∧ 11994 * B ^ 2 < 1000 * p ∧
      p < 12 * B ^ 2 ∧ (p : ℤ) ∣ A ^ 2 - A + 1 ∧
      ¬ Set.InjOn (phi ((A : ℤ) : ZMod p)) (DigitLattice.closure (B : ℤ)) := by
  have h := closure_family (B := ((1000 : ℕ) : ℤ)) (p := 11994001) (by norm_num)
    (by norm_num)
  exact ⟨1000, 11994001, 2 - 6 * ((1000 : ℕ) : ℤ), rfl, rfl, by norm_num, by norm_num,
    by norm_num, h.1, h.2.2.2⟩

/-- **The band `4B² < p < 8B²` is mixed.**  At `B = 4` the band is `(64, 128)`.  The primes
    `101` and `113` lie in it and are `≡ 1 (mod 4)`.  Order four is injective on the box
    `[−4, 4]²` at `p = 101` (`A = 10`, `10² + 1 = 101`) and not injective at `p = 113`
    (`A = −15`, `15² + 1 = 2·113`).  So "order four is not `B`-injective on
    `4B² ≲ p ≲ 8B²`" does not hold for every prime of the band. -/
theorem band_mixed :
    ∃ (B p₁ p₂ : ℕ) (A₁ A₂ : ℤ), B = 4 ∧ p₁ = 101 ∧ p₂ = 113 ∧ p₁.Prime ∧ p₂.Prime ∧
      4 * B ^ 2 < p₁ ∧ p₁ < 8 * B ^ 2 ∧ 4 * B ^ 2 < p₂ ∧ p₂ < 8 * B ^ 2 ∧
      (p₁ : ℤ) ∣ A₁ ^ 2 + 1 ∧ Set.InjOn (phi ((A₁ : ℤ) : ZMod p₁)) (box (B : ℤ)) ∧
      (p₂ : ℤ) ∣ A₂ ^ 2 + 1 ∧ ¬ Set.InjOn (phi ((A₂ : ℤ) : ZMod p₂)) (box (B : ℤ)) := by
  have h1 := box_family_inj (B := ((4 : ℕ) : ℤ)) (p := 101) (by norm_num) (by norm_num)
  have h2 := box_family (B := ((4 : ℕ) : ℤ)) (p := 113) (by norm_num) (by norm_num)
  exact ⟨4, 101, 113, 2 * ((4 : ℕ) : ℤ) + 2, 1 - 4 * ((4 : ℕ) : ℤ), rfl, rfl, rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    h1.1, h1.2, h2.1, h2.2.2⟩

end PrimeWitnesses

/-! ## 4. Corollary "Coverage": the true form -/
section Coverage

/-- **The band statement in its strongest true form.**  For a prime `p` with an order-four
    radix `A₄` and an order-six radix `A₆`:
    `p ≤ 4B²` ⟹ order four is not injective on the box;
    `4B² < p` ⟹ order six is injective on the hexagon;
    `8B² < p` ⟹ order four is injective on the box.
    Between `4B²` and `8B²` order four may or may not be injective (`band_mixed`). -/
theorem band_true {A₄ A₆ : ℤ} {p : ℕ} {B : ℤ} (hp : p.Prime) (hA₄ : (p : ℤ) ∣ A₄ ^ 2 + 1)
    (hA₆ : (p : ℤ) ∣ A₆ ^ 2 - A₆ + 1) (hB : 0 ≤ B) :
    ((p : ℤ) ≤ 4 * B ^ 2 → ¬ Set.InjOn (phi (A₄ : ZMod p)) (box B)) ∧
    (4 * B ^ 2 < (p : ℤ) → Set.InjOn (phi (A₆ : ZMod p)) (hex B)) ∧
    (8 * B ^ 2 < (p : ℤ) → Set.InjOn (phi (A₄ : ZMod p)) (box B)) :=
  ⟨(Coverage.coverage_band hp hA₄ hA₆ hB).2, (Coverage.coverage_band hp hA₄ hA₆ hB).1,
    (box_constants hp hA₄ hB).1⟩

/-- **Dirichlet for the classes modulo 12.**  For a residue `r < 12` with `r² ≡ 1 (mod 12)`
    (that is, `r ∈ {1, 5, 7, 11}`) there are infinitely many primes `p ≡ r (mod 12)`. -/
theorem infinite_primes_mod_twelve {r : ℕ} (hr : r < 12)
    (hsq : ((r : ℕ) : ZMod 12) * ((r : ℕ) : ZMod 12) = 1) :
    {p : ℕ | p.Prime ∧ p % 12 = r}.Infinite := by
  have hunit : IsUnit ((r : ℕ) : ZMod 12) := IsUnit.of_mul_eq_one _ hsq
  refine Set.Infinite.mono ?_ (Nat.infinite_setOf_prime_and_eq_mod hunit)
  rintro p ⟨hp, hpr⟩
  refine ⟨hp, ?_⟩
  have h := (ZMod.natCast_eq_natCast_iff' p r 12).mp hpr
  rwa [Nat.mod_eq_of_lt hr] at h

/-- There are infinitely many primes `p ≡ 7 (mod 12)`. -/
theorem infinite_primes_seven_mod_twelve : {p : ℕ | p.Prime ∧ p % 12 = 7}.Infinite :=
  infinite_primes_mod_twelve (by norm_num) (by decide)

theorem infinite_primes_one_mod_twelve : {p : ℕ | p.Prime ∧ p % 12 = 1}.Infinite :=
  infinite_primes_mod_twelve (by norm_num) (by decide)

theorem infinite_primes_five_mod_twelve : {p : ℕ | p.Prime ∧ p % 12 = 5}.Infinite :=
  infinite_primes_mod_twelve (by norm_num) (by decide)

theorem infinite_primes_eleven_mod_twelve : {p : ℕ | p.Prime ∧ p % 12 = 11}.Infinite :=
  infinite_primes_mod_twelve (by norm_num) (by decide)

/-- **Corollary "Coverage", the class `p ≡ 7 (mod 12)`.**  There are infinitely many primes
    `p ≡ 7 (mod 12)`; for each of them no order-four radix exists, an order-six radix
    exists, and every order-six radix is injective on the hexagon `T_B` whenever
    `4B² < p`. -/
theorem coverage_seven_mod_twelve :
    {p : ℕ | p.Prime ∧ p % 12 = 7}.Infinite ∧
    ∀ p : ℕ, p.Prime → p % 12 = 7 →
      (¬ ∃ A : ZMod p, A ^ 2 = -1) ∧
      (∃ A : ZMod p, A ^ 6 = 1 ∧ ∀ j, 0 < j → j < 6 → A ^ j ≠ 1) ∧
      ∀ (A₆ B : ℤ), (p : ℤ) ∣ A₆ ^ 2 - A₆ + 1 → 0 ≤ B → 4 * B ^ 2 < (p : ℤ) →
        Set.InjOn (phi (A₆ : ZMod p)) (hex B) := by
  refine ⟨infinite_primes_seven_mod_twelve, ?_⟩
  intro p hp h7
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, h4, _, _, h6⟩ := Coverage.no_order_four_mod_twelve_seven p h7
  exact ⟨h4, h6, fun A₆ B hA hB h => hex_injective_of_lt A₆ p hA hB h⟩

end Coverage

end RestThresholds
