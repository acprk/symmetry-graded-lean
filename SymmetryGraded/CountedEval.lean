/-
  CountedEval.lean

  Value-carrying counted evaluation for

    "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping".

  The earlier files prove the operation counts of the paper either as arithmetic on a
  defined expression (`PSCount.lean`, `Cost.lean`) or for a program over value-free
  ciphertexts `⟨noise, level⟩` (`Noise.lean`).  This file gives programs that carry the
  value, the number of non-scalar multiplications, the number of automorphism
  applications and the multiplicative depth at the same time.

  Model.
  * `Counted α` is a writer monad `⟨val, mults, auts⟩`.  The only two primitives with a
    non-zero cost are `cmul` (one non-scalar product) and `caut` (one application of a
    power of the ring endomorphism `φ`).
  * Every program is written for an abstract carrier `V` and an interface `Ops R V`
    (`mul`, `aut`, `add`, `smul`, `one`, `zero`).  It cannot inspect a value, so a
    product of two carriers can only be formed through `O.mul`; every program below
    calls `O.mul` only inside `cmul` and `O.aut` only inside `caut`.  Additions,
    multiplications by a scalar of `R` and the constants `0`, `1` are free, as in the
    paper.
  * `valOps φ : Ops R (DVal R)` is the instance on which the theorems are stated: a
    `DVal R` is a ring element together with its multiplicative depth
    (`mul` gives `max + 1`, `add` gives `max`, `smul` and `aut` keep the depth).
    The counts `mults`, `auts` are proved for every `Ops`.

  Contents (no unproved placeholders):

  * `orbit`, `orbit_val`, `orbit_mults`, `orbit_auts`, `orbit_depth`
        the halve/peel orbit-product schedule: value `∏_{i<d} φⁱ(x)`, and
        `Galois.orbSteps d` products, automorphisms and levels.
  * `orbSteps_two_pow`, `orbSteps_add_one`, `orbit_two_pow`, `orbit_cost_le`
        (Proposition "Orbit-product evaluation")  `orbSteps (2^ℓ) = ℓ`;
        `orbSteps d = ⌊log₂ d⌋ + wt(d) − 1`; at `d = 2^ℓ` the program computes
        `∏_{i<2^ℓ} φⁱ(x)` with exactly `ℓ` products, `ℓ` automorphisms and `ℓ` levels;
        for every `d ≥ 1` at most `2⌈log₂ d⌉` of each.
  * `runChain`, `chainSem`, `runChain_get`, `runChain_mults`
        addition chains as data (a list of register-index pairs); the program that runs
        a chain, with the exponent and depth of every register and one product per step.
  * `PowChain`, `chain2`, `chain3`, `chain4`, `chain6`, `seqChain`, `*_reaches`
        the chains `𝒞_r` of the paper and the sequential chain `x², …, x^r`.
  * `PowChain.nu`, `PowChain.nuVerbal`, `nu_two`, `nu_three`, `nu_four`, `nu_six`
        (Proposition "Base-two alignment cost")  `ν(r)` computed from the chain.
  * `babyTable`, `giantTable`, `linComb`, `block`, `psRec`, `psEval`
        Paterson–Stockmeyer with baby-step parameter `k` and `g` blocks, and
        `psEval_val`, `psEval_mults`, `psEval_auts`, `psEval_depth_bal`.
-/
import Mathlib
import SymmetryGraded.NormSchedule
import SymmetryGraded.Noise

namespace CountedEval

universe u

/-! ## 1. The counting monad and the operation interface -/

/-- A value together with the number of non-scalar multiplications and of automorphism
    applications spent to obtain it. -/
structure Counted (α : Type u) where
  val : α
  mults : ℕ
  auts : ℕ

namespace Counted

variable {α β : Type u}

instance : Monad Counted.{u} where
  pure a := ⟨a, 0, 0⟩
  bind x f := ⟨(f x.val).val, x.mults + (f x.val).mults, x.auts + (f x.val).auts⟩

@[simp] theorem pure_val (a : α) : (pure a : Counted α).val = a := rfl
@[simp] theorem pure_mults (a : α) : (pure a : Counted α).mults = 0 := rfl
@[simp] theorem pure_auts (a : α) : (pure a : Counted α).auts = 0 := rfl
@[simp] theorem bind_val (x : Counted α) (f : α → Counted β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] theorem bind_mults (x : Counted α) (f : α → Counted β) :
    (x >>= f).mults = x.mults + (f x.val).mults := rfl
@[simp] theorem bind_auts (x : Counted α) (f : α → Counted β) :
    (x >>= f).auts = x.auts + (f x.val).auts := rfl

end Counted

/-- The operations available to a program on an abstract carrier `V` with scalars `R`. -/
structure Ops (R : Type u) (V : Type u) where
  /-- non-scalar product (counted through `cmul`) -/
  mul : V → V → V
  /-- application of `φ^e` (counted through `caut`) -/
  aut : ℕ → V → V
  /-- addition (free) -/
  add : V → V → V
  /-- multiplication by a scalar (free) -/
  smul : R → V → V
  /-- the constant `1` (free) -/
  one : V
  /-- the constant `0` (free) -/
  zero : V

variable {R : Type u} {V : Type u}

/-- One non-scalar multiplication. -/
def cmul (O : Ops R V) (a b : V) : Counted V := ⟨O.mul a b, 1, 0⟩

/-- One application of `φ^e`. -/
def caut (O : Ops R V) (e : ℕ) (a : V) : Counted V := ⟨O.aut e a, 0, 1⟩

@[simp] theorem cmul_val (O : Ops R V) (a b : V) : (cmul O a b).val = O.mul a b := rfl
@[simp] theorem cmul_mults (O : Ops R V) (a b : V) : (cmul O a b).mults = 1 := rfl
@[simp] theorem cmul_auts (O : Ops R V) (a b : V) : (cmul O a b).auts = 0 := rfl
@[simp] theorem caut_val (O : Ops R V) (e : ℕ) (a : V) : (caut O e a).val = O.aut e a := rfl
@[simp] theorem caut_mults (O : Ops R V) (e : ℕ) (a : V) : (caut O e a).mults = 0 := rfl
@[simp] theorem caut_auts (O : Ops R V) (e : ℕ) (a : V) : (caut O e a).auts = 1 := rfl

/-- A ring element together with its multiplicative depth. -/
structure DVal (R : Type u) where
  v : R
  depth : ℕ

/-- The interpretation in a commutative ring `R` with endomorphism `φ`, tracking the
    multiplicative depth. -/
def valOps [CommRing R] (φ : R →+* R) : Ops R (DVal R) where
  mul a b := ⟨a.v * b.v, max a.depth b.depth + 1⟩
  aut e a := ⟨(φ ^ e) a.v, a.depth⟩
  add a b := ⟨a.v + b.v, max a.depth b.depth⟩
  smul c a := ⟨c * a.v, a.depth⟩
  one := ⟨1, 0⟩
  zero := ⟨0, 0⟩

section ValOps
variable [CommRing R] (φ : R →+* R)

@[simp] theorem valOps_mul (a b : DVal R) :
    (valOps φ).mul a b = ⟨a.v * b.v, max a.depth b.depth + 1⟩ := rfl
@[simp] theorem valOps_aut (e : ℕ) (a : DVal R) :
    (valOps φ).aut e a = ⟨(φ ^ e) a.v, a.depth⟩ := rfl
@[simp] theorem valOps_add (a b : DVal R) :
    (valOps φ).add a b = ⟨a.v + b.v, max a.depth b.depth⟩ := rfl
@[simp] theorem valOps_smul (c : R) (a : DVal R) :
    (valOps φ).smul c a = ⟨c * a.v, a.depth⟩ := rfl
@[simp] theorem valOps_one : (valOps φ).one = ⟨1, 0⟩ := rfl
@[simp] theorem valOps_zero : (valOps φ).zero = ⟨0, 0⟩ := rfl

end ValOps

/-! ## 2. The orbit product (Proposition "Orbit-product evaluation") -/

/-- The halve/peel schedule for `Orb_d(x) = ∏_{i<d} φⁱ(x)`: at even `d`,
    `Orb_{2m}(x) = Orb_m(x)·φ^m(Orb_m(x))`; at odd `d`, `Orb_{m+1}(x) = Orb_m(x)·φ^m(x)`.
    Each step issues one `caut` and one `cmul`.  For `d = 2^ℓ` this is the doubling
    loop of Algorithm 2, Phase 5. -/
def orbit (O : Ops R V) (x : V) : ℕ → Counted V
  | 0 => pure O.one
  | 1 => pure x
  | (d + 2) =>
      if (d + 2) % 2 = 0 then do
        let N ← orbit O x ((d + 2) / 2)
        let t ← caut O ((d + 2) / 2) N
        cmul O N t
      else do
        let N ← orbit O x (d + 1)
        let t ← caut O (d + 1) x
        cmul O N t
  decreasing_by
    · omega
    · omega

/-- The number of products of `orbit` is `Galois.orbSteps d`, for every interpretation. -/
theorem orbit_mults (O : Ops R V) (x : V) (d : ℕ) :
    (orbit O x d).mults = Galois.orbSteps d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      match d with
      | 0 => simp [orbit, Galois.orbSteps]
      | 1 => simp [orbit, Galois.orbSteps]
      | (e + 2) =>
          rw [orbit, Galois.orbSteps]
          by_cases hpar : (e + 2) % 2 = 0
          · rw [if_pos hpar, if_pos hpar]
            simp only [Counted.bind_mults, cmul_mults, caut_mults]
            rw [ih ((e + 2) / 2) (by omega)]
          · rw [if_neg hpar, if_neg hpar]
            simp only [Counted.bind_mults, cmul_mults, caut_mults]
            rw [ih (e + 1) (by omega)]

/-- The number of automorphism applications of `orbit` is `Galois.orbSteps d`. -/
theorem orbit_auts (O : Ops R V) (x : V) (d : ℕ) :
    (orbit O x d).auts = Galois.orbSteps d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      match d with
      | 0 => simp [orbit, Galois.orbSteps]
      | 1 => simp [orbit, Galois.orbSteps]
      | (e + 2) =>
          rw [orbit, Galois.orbSteps]
          by_cases hpar : (e + 2) % 2 = 0
          · rw [if_pos hpar, if_pos hpar]
            simp only [Counted.bind_auts, cmul_auts, caut_auts]
            rw [ih ((e + 2) / 2) (by omega)]
          · rw [if_neg hpar, if_neg hpar]
            simp only [Counted.bind_auts, cmul_auts, caut_auts]
            rw [ih (e + 1) (by omega)]

section OrbitVal
variable [CommRing R] (φ : R →+* R)

/-- The value of `orbit` is the orbit product `∏_{i<d} φⁱ(x)`, for every `d`. -/
theorem orbit_val (x : DVal R) (d : ℕ) :
    ((orbit (valOps φ) x d).val).v = Galois.orbProd φ d x.v := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      match d with
      | 0 => simp [orbit]
      | 1 => simp [orbit]
      | (e + 2) =>
          rw [orbit]
          by_cases hpar : (e + 2) % 2 = 0
          · rw [if_pos hpar]
            simp only [Counted.bind_val, cmul_val, caut_val, valOps_mul, valOps_aut]
            rw [ih ((e + 2) / 2) (by omega)]
            have hsplit : e + 2 = (e + 2) / 2 + (e + 2) / 2 := by omega
            conv_rhs => rw [hsplit]
            rw [Galois.orbProd_add]
          · rw [if_neg hpar]
            simp only [Counted.bind_val, cmul_val, caut_val, valOps_mul, valOps_aut]
            rw [ih (e + 1) (by omega)]
            exact (Galois.orbProd_succ φ (e + 1) x.v).symm

/-- The multiplicative depth of `orbit` is `Galois.orbSteps d` above its input. -/
theorem orbit_depth (x : DVal R) {d : ℕ} (hd : 1 ≤ d) :
    ((orbit (valOps φ) x d).val).depth = x.depth + Galois.orbSteps d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      match d with
      | 0 => omega
      | 1 => simp [orbit, Galois.orbSteps]
      | (e + 2) =>
          rw [orbit, Galois.orbSteps]
          by_cases hpar : (e + 2) % 2 = 0
          · rw [if_pos hpar, if_pos hpar]
            simp only [Counted.bind_val, cmul_val, caut_val, valOps_mul, valOps_aut]
            rw [ih ((e + 2) / 2) (by omega) (by omega)]
            omega
          · rw [if_neg hpar, if_neg hpar]
            simp only [Counted.bind_val, cmul_val, caut_val, valOps_mul, valOps_aut]
            rw [ih (e + 1) (by omega) (by omega)]
            omega

end OrbitVal

/-- `orbSteps (2m) = orbSteps m + 1`. -/
theorem orbSteps_even {m : ℕ} (hm : 1 ≤ m) :
    Galois.orbSteps (2 * m) = Galois.orbSteps m + 1 := by
  obtain ⟨e, he⟩ : ∃ e, 2 * m = e + 2 := ⟨2 * m - 2, by omega⟩
  rw [he, Galois.orbSteps, if_pos (by omega)]
  have h2 : (e + 2) / 2 = m := by omega
  rw [h2]

/-- `orbSteps (2m + 1) = orbSteps (2m) + 1`. -/
theorem orbSteps_odd {m : ℕ} (hm : 1 ≤ m) :
    Galois.orbSteps (2 * m + 1) = Galois.orbSteps (2 * m) + 1 := by
  obtain ⟨e, he⟩ : ∃ e, 2 * m + 1 = e + 2 := ⟨2 * m - 1, by omega⟩
  rw [he, Galois.orbSteps, if_neg (by omega)]
  have h2 : e + 1 = 2 * m := by omega
  rw [h2]

/-- At a power of two the schedule has exactly `ℓ = log₂ d` steps. -/
theorem orbSteps_two_pow (ℓ : ℕ) : Galois.orbSteps (2 ^ ℓ) = ℓ := by
  induction ℓ with
  | zero => simp [Galois.orbSteps]
  | succ ℓ ih => rw [pow_succ, mul_comm, orbSteps_even Nat.one_le_two_pow, ih]

/-- The paper's `ℓ_d = ⌊log₂ d⌋ + wt(d) − 1`, with `wt(d)` the binary weight
    `(Nat.digits 2 d).sum`, stated without truncated subtraction. -/
theorem orbSteps_add_one {d : ℕ} (hd : 1 ≤ d) :
    Galois.orbSteps d + 1 = Nat.log 2 d + (Nat.digits 2 d).sum := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      rcases Nat.lt_or_ge d 2 with h | h
      · have h1 : d = 1 := by omega
        subst h1
        norm_num [Galois.orbSteps]
      · obtain ⟨m, hm | hm⟩ : ∃ m, d = 2 * m ∨ d = 2 * m + 1 := ⟨d / 2, by omega⟩
        · subst hm
          have hm1 : 1 ≤ m := by omega
          have hlog := Nat.log_of_one_lt_of_le (b := 2) (n := 2 * m) (by norm_num) h
          have hdig := Nat.digits_def' (b := 2) (n := 2 * m) (by norm_num) (by omega)
          have hdiv : 2 * m / 2 = m := by omega
          have hmod : 2 * m % 2 = 0 := by omega
          have hIH := ih m (by omega) hm1
          rw [hlog, hdig, hdiv, hmod, List.sum_cons, orbSteps_even hm1]
          omega
        · subst hm
          have hm1 : 1 ≤ m := by omega
          have hlog := Nat.log_of_one_lt_of_le (b := 2) (n := 2 * m + 1) (by norm_num) h
          have hdig := Nat.digits_def' (b := 2) (n := 2 * m + 1) (by norm_num) (by omega)
          have hdiv : (2 * m + 1) / 2 = m := by omega
          have hmod : (2 * m + 1) % 2 = 1 := by omega
          have hIH := ih m (by omega) hm1
          rw [hlog, hdig, hdiv, hmod, List.sum_cons, orbSteps_odd hm1, orbSteps_even hm1]
          omega

/-- **Proposition "Orbit-product evaluation", `d = 2^ℓ`.**  One program, four facts:
    its value is `∏_{i<2^ℓ} φⁱ(x)`, it uses exactly `ℓ` non-scalar multiplications and
    exactly `ℓ` automorphism applications, and its depth is `ℓ` above the input. -/
theorem orbit_two_pow [CommRing R] (φ : R →+* R) (x : DVal R) (ℓ : ℕ) :
    ((orbit (valOps φ) x (2 ^ ℓ)).val).v = ∏ i ∈ Finset.range (2 ^ ℓ), (φ ^ i) x.v ∧
      (orbit (valOps φ) x (2 ^ ℓ)).mults = ℓ ∧
      (orbit (valOps φ) x (2 ^ ℓ)).auts = ℓ ∧
      ((orbit (valOps φ) x (2 ^ ℓ)).val).depth = x.depth + ℓ := by
  refine ⟨orbit_val φ x _, ?_, ?_, ?_⟩
  · rw [orbit_mults, orbSteps_two_pow]
  · rw [orbit_auts, orbSteps_two_pow]
  · rw [orbit_depth φ x Nat.one_le_two_pow, orbSteps_two_pow]

/-- **Proposition "Orbit-product evaluation", general `d ≥ 1`.**  The same program
    computes `∏_{i<d} φⁱ(x)` with `ℓ_d` products and `ℓ_d` automorphisms, where
    `ℓ_d + 1 = ⌊log₂ d⌋ + wt(d)` and `ℓ_d ≤ 2⌈log₂ d⌉`. -/
theorem orbit_cost_le [CommRing R] (φ : R →+* R) (x : DVal R) {d : ℕ} (hd : 1 ≤ d) :
    ((orbit (valOps φ) x d).val).v = ∏ i ∈ Finset.range d, (φ ^ i) x.v ∧
      (orbit (valOps φ) x d).mults = (orbit (valOps φ) x d).auts ∧
      (orbit (valOps φ) x d).mults + 1 = Nat.log 2 d + (Nat.digits 2 d).sum ∧
      (orbit (valOps φ) x d).mults ≤ 2 * Nat.clog 2 d := by
  refine ⟨orbit_val φ x _, ?_, ?_, ?_⟩
  · rw [orbit_mults, orbit_auts]
  · rw [orbit_mults, orbSteps_add_one hd]
  · rw [orbit_mults]
    exact le_trans (Galois.orbSteps_le_two_mul_log d hd).1
      (Nat.mul_le_mul_left 2 (Nat.log_le_clog 2 d))

/-! ## 3. Addition chains (power chain, Proposition "Base-two alignment cost") -/

/-- One step of the exponent/depth semantics of an addition chain: the step `(i, j)`
    appends the register `reg i · reg j`, of exponent `e_i + e_j` and depth
    `max d_i d_j + 1`.  Out-of-range indices read register `0` (the input, `(1, 0)`). -/
def chainStep (acc : List (ℕ × ℕ)) (s : ℕ × ℕ) : List (ℕ × ℕ) :=
  acc ++ [((acc.getD s.1 (1, 0)).1 + (acc.getD s.2 (1, 0)).1,
           max (acc.getD s.1 (1, 0)).2 (acc.getD s.2 (1, 0)).2 + 1)]

/-- The list of `(exponent, depth)` of the registers after running a chain from the
    single register `x = x¹` at depth `0`. -/
def chainSem (steps : List (ℕ × ℕ)) : List (ℕ × ℕ) := steps.foldl chainStep [(1, 0)]

/-- The program that runs an addition chain: one `cmul` per step. -/
def runChain (O : Ops R V) (x : V) : List (ℕ × ℕ) → List V → Counted (List V)
  | [], regs => pure regs
  | s :: t, regs => do
      let p ← cmul O (regs.getD s.1 x) (regs.getD s.2 x)
      runChain O x t (regs ++ [p])

/-- Running a chain costs one non-scalar multiplication per step. -/
theorem runChain_mults (O : Ops R V) (x : V) (steps : List (ℕ × ℕ)) :
    ∀ regs : List V, (runChain O x steps regs).mults = steps.length := by
  induction steps with
  | nil => intro regs; simp [runChain]
  | cons s t ih =>
      intro regs
      simp only [runChain, Counted.bind_mults, cmul_mults, ih, List.length_cons]
      omega

/-- Running a chain uses no automorphism. -/
theorem runChain_auts (O : Ops R V) (x : V) (steps : List (ℕ × ℕ)) :
    ∀ regs : List V, (runChain O x steps regs).auts = 0 := by
  induction steps with
  | nil => intro regs; simp [runChain]
  | cons s t ih =>
      intro regs
      simp only [runChain, Counted.bind_auts, cmul_auts, ih]

/-- `(value, depth)` of a register. -/
def DVal.tag (a : DVal R) : R × ℕ := (a.v, a.depth)

/-- `(x^e, depth x + δ)` for an `(exponent, depth)` pair `(e, δ)`. -/
def semTag [CommRing R] (x : DVal R) (p : ℕ × ℕ) : R × ℕ := (x.v ^ p.1, x.depth + p.2)

section ChainVal
variable [CommRing R] (φ : R →+* R)

theorem getD_of_map_eq (x : DVal R) {regs : List (DVal R)} {acc : List (ℕ × ℕ)}
    (h : regs.map DVal.tag = acc.map (semTag x)) (i : ℕ) :
    (regs.getD i x).v = x.v ^ (acc.getD i (1, 0)).1 ∧
      (regs.getD i x).depth = x.depth + (acc.getD i (1, 0)).2 := by
  have h1 : (regs.map DVal.tag).getD i (DVal.tag x) = DVal.tag (regs.getD i x) :=
    List.getD_map regs x DVal.tag
  have h2 : (acc.map (semTag x)).getD i (semTag x (1, 0)) = semTag x (acc.getD i (1, 0)) :=
    List.getD_map acc (1, 0) (semTag x)
  have h3 : DVal.tag x = semTag x (1, 0) := by simp [DVal.tag, semTag]
  rw [h, h3, h2] at h1
  exact ⟨congrArg Prod.fst h1.symm, congrArg Prod.snd h1.symm⟩

/-- Invariant of `runChain`: the registers carry the powers and depths predicted by the
    exponent/depth semantics. -/
theorem runChain_tag (x : DVal R) (steps : List (ℕ × ℕ)) :
    ∀ (regs : List (DVal R)) (acc : List (ℕ × ℕ)),
      regs.map DVal.tag = acc.map (semTag x) →
      (runChain (valOps φ) x steps regs).val.map DVal.tag =
        (steps.foldl chainStep acc).map (semTag x) := by
  induction steps with
  | nil => intro regs acc h; simpa [runChain] using h
  | cons s t ih =>
      intro regs acc h
      simp only [runChain, Counted.bind_val, List.foldl_cons]
      apply ih
      obtain ⟨h1v, h1d⟩ := getD_of_map_eq x h s.1
      obtain ⟨h2v, h2d⟩ := getD_of_map_eq x h s.2
      simp only [chainStep, List.map_append, h, List.map_cons, List.map_nil, cmul_val,
        valOps_mul]
      congr 1
      simp only [DVal.tag, semTag, h1v, h2v, h1d, h2d, List.cons.injEq, Prod.mk.injEq,
        and_true]
      exact ⟨by rw [pow_add], by omega⟩

/-- Register `i` of the chain run from `[x]` holds `x^{e_i}` at depth `depth x + δ_i`,
    with `(e_i, δ_i) = (chainSem steps)[i]`. -/
theorem runChain_get (x : DVal R) (steps : List (ℕ × ℕ)) (i : ℕ) :
    (((runChain (valOps φ) x steps [x]).val).getD i x).v =
        x.v ^ ((chainSem steps).getD i (1, 0)).1 ∧
      (((runChain (valOps φ) x steps [x]).val).getD i x).depth =
        x.depth + ((chainSem steps).getD i (1, 0)).2 :=
  getD_of_map_eq x
    (runChain_tag φ x steps [x] [(1, 0)] (by simp [DVal.tag, semTag])) i

end ChainVal

/-- A power chain: an addition chain together with the registers holding `Y = x^r` and
    the assembly power `u`. -/
structure PowChain where
  steps : List (ℕ × ℕ)
  /-- index of the register `Y` -/
  iY : ℕ
  /-- index of the register `u` -/
  iU : ℕ

namespace PowChain

/-- `|𝒞|`: the number of products of the chain. -/
def len (c : PowChain) : ℕ := c.steps.length

/-- The number of squarings (steps `(i, i)`) of the chain. -/
def squarings (c : PowChain) : ℕ := c.steps.countP (fun s => s.1 == s.2)

/-- The number of products of the chain that produce the assembly power `u`: `1`, or
    `0` when `u` is the input register. -/
def assemblyProducts (c : PowChain) : ℕ := if c.iU = 0 then 0 else 1

/-- The displayed formula of Proposition "Base-two alignment cost":
    `ν = |𝒞| − #squarings − 1`, the `1` being the product that forms the assembly
    power (absent when the assembly power is `x` itself). -/
def nu (c : PowChain) : ℕ := c.len - c.squarings - c.assemblyProducts

/-- The verbal definition of the same proposition: the number of products of the chain
    that are neither a squaring nor the product forming the assembly power.
    Step `n` forms register `n + 1`. -/
def nuVerbal (c : PowChain) : ℕ :=
  (c.steps.zip (List.range c.steps.length)).countP
    (fun p => p.1.1 != p.1.2 && p.2 + 1 != c.iU)

/-- The chain reaches `Y = x^r` at depth `dY` and `u = x^s` at depth `dU`. -/
def Reaches (c : PowChain) (r s dY dU : ℕ) : Prop :=
  (chainSem c.steps).getD c.iY (1, 0) = (r, dY) ∧
    (chainSem c.steps).getD c.iU (1, 0) = (s, dU)

end PowChain

/-- `𝒞₂ = {x²}`; `u = x`. -/
def chain2 : PowChain := ⟨[(0, 0)], 1, 0⟩
/-- `𝒞₃ = {x², x³ = x²·x}`; `u = x²`. -/
def chain3 : PowChain := ⟨[(0, 0), (1, 0)], 2, 1⟩
/-- `𝒞₄ = {x², x⁴ = (x²)², x³ = x²·x}`; `u = x³`. -/
def chain4 : PowChain := ⟨[(0, 0), (1, 1), (1, 0)], 2, 3⟩
/-- `𝒞₆ = {x², x³ = x²·x, x⁶ = (x³)², x⁵ = x²·x³}`; `u = x⁵`. -/
def chain6 : PowChain := ⟨[(0, 0), (1, 0), (2, 2), (1, 2)], 3, 4⟩

/-- The sequential chain `x², x³, …, x^r` of Theorem "Factored order-r evaluation":
    `r − 1` products, `Y = x^r`, `u = x^{r−1}`. -/
def seqChain (r : ℕ) : PowChain :=
  ⟨(List.range (r - 1)).map (fun i => (i, 0)), r - 1, r - 2⟩

theorem chain2_reaches : chain2.Reaches 2 1 1 0 := ⟨by decide, by decide⟩
theorem chain3_reaches : chain3.Reaches 3 2 2 1 := ⟨by decide, by decide⟩
/-- `𝒞₄` reaches `x⁴` and `x³`, both at depth `δ₄ = 2`. -/
theorem chain4_reaches : chain4.Reaches 4 3 2 2 := ⟨by decide, by decide⟩
/-- `𝒞₆` reaches `x⁶` and `x⁵`, both at depth `δ₆ = 3`. -/
theorem chain6_reaches : chain6.Reaches 6 5 3 3 := ⟨by decide, by decide⟩

theorem chain2_len : chain2.len = 1 := rfl
theorem chain3_len : chain3.len = 2 := rfl
theorem chain4_len : chain4.len = 3 := rfl
theorem chain6_len : chain6.len = 4 := rfl
theorem seqChain_len (r : ℕ) : (seqChain r).len = r - 1 := by
  simp [seqChain, PowChain.len]

theorem chainSem_seq (n : ℕ) :
    chainSem ((List.range n).map (fun i => (i, 0))) =
      (List.range (n + 1)).map (fun i => (i + 1, i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold chainSem at ih ⊢
      rw [List.range_succ, List.map_append, List.foldl_append, ih]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, chainStep]
      have hlen : n < ((List.range (n + 1)).map (fun i => (i + 1, i))).length := by simp
      have hlen0 : 0 < ((List.range (n + 1)).map (fun i => (i + 1, i))).length := by simp
      rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hlen0]
      conv_rhs => rw [List.range_succ, List.map_append]
      simp

/-- The sequential chain reaches `x^r` at depth `r − 1` and `x^{r−1}` at depth `r − 2`. -/
theorem seqChain_reaches {r : ℕ} (hr : 2 ≤ r) :
    (seqChain r).Reaches r (r - 1) (r - 1) (r - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  unfold PowChain.Reaches seqChain
  simp only [Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega]
  rw [chainSem_seq]
  have h1 : n + 1 < ((List.range (n + 1 + 1)).map (fun i => (i + 1, i))).length := by simp
  have h2 : n < ((List.range (n + 1 + 1)).map (fun i => (i + 1, i))).length := by simp
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
  simp

/-! ### Proposition "Base-two alignment cost" -/

/-- `ν(2) = 1 − 1 − 0 = 0`, computed from the chain `𝒞₂`. -/
theorem nu_two : chain2.nu = 0 := by decide
/-- `ν(3) = 2 − 1 − 1 = 0`, computed from the chain `𝒞₃`. -/
theorem nu_three : chain3.nu = 0 := by decide
/-- `ν(4) = 3 − 2 − 1 = 0`, computed from the chain `𝒞₄`. -/
theorem nu_four : chain4.nu = 0 := by decide
/-- `ν(6) = 4 − 2 − 1 = 1`, computed from the chain `𝒞₆`. -/
theorem nu_six : chain6.nu = 1 := by decide

/-- The three ingredients of `ν` for the four chains, computed from the chains. -/
theorem nu_ingredients :
    (chain2.len, chain2.squarings, chain2.assemblyProducts) = (1, 1, 0) ∧
      (chain3.len, chain3.squarings, chain3.assemblyProducts) = (2, 1, 1) ∧
      (chain4.len, chain4.squarings, chain4.assemblyProducts) = (3, 2, 1) ∧
      (chain6.len, chain6.squarings, chain6.assemblyProducts) = (4, 2, 1) := by decide

/-- The verbal definition ("products that are neither squarings nor the assembly
    power") agrees with the displayed formula at `r = 2, 4, 6`. -/
theorem nuVerbal_two_four_six :
    chain2.nuVerbal = 0 ∧ chain4.nuVerbal = 0 ∧ chain6.nuVerbal = 1 := by decide

/-- At `r = 3` the assembly power `x²` is itself the squaring of `𝒞₃`, so the displayed
    formula subtracts the same product twice: the verbal definition gives `1` (the
    product `x³ = x²·x`), the formula gives `0`. -/
theorem nuVerbal_three : chain3.nuVerbal = 1 ∧ chain3.nu = 0 := by decide

/-- Alignment is at most one product for each of the four chains, under either reading. -/
theorem nu_le_one :
    ∀ c ∈ [chain2, chain3, chain4, chain6], c.nu ≤ 1 ∧ c.nuVerbal ≤ 1 := by decide

/-! ## 4. Paterson–Stockmeyer -/

/-- A recipe `rec` splits every exponent `i ≥ 2` into two positive parts. -/
def ValidRec (rec : ℕ → ℕ × ℕ) : Prop :=
  ∀ i, 2 ≤ i → 1 ≤ (rec i).1 ∧ 1 ≤ (rec i).2 ∧ (rec i).1 + (rec i).2 = i

/-- The balanced recipe `i ↦ (⌊i/2⌋, ⌈i/2⌉)` (product tree). -/
def bal (i : ℕ) : ℕ × ℕ := (i / 2, i - i / 2)

/-- The sequential recipe `i ↦ (i − 1, 1)` (the literal loop of Algorithm 2). -/
def seq (i : ℕ) : ℕ × ℕ := (i - 1, 1)

theorem validRec_bal : ValidRec bal := by
  intro i hi; simp only [bal]; omega

theorem validRec_seq : ValidRec seq := by
  intro i hi; simp only [seq]; omega

/-- The baby-step table: `T 0 = 1` (a constant), `T 1 = Y`, and for `2 ≤ i ≤ n + 1`
    `T i = T (rec i).1 · T (rec i).2`, one `cmul` per entry. -/
def babyTable (O : Ops R V) (rec : ℕ → ℕ × ℕ) (Y : V) : ℕ → Counted (ℕ → V)
  | 0 => pure (fun i => if i = 0 then O.one else Y)
  | n + 1 => do
      let T ← babyTable O rec Y n
      let p ← cmul O (T (rec (n + 2)).1) (T (rec (n + 2)).2)
      pure (Function.update T (n + 2) p)

theorem babyTable_mults (O : Ops R V) (rec : ℕ → ℕ × ℕ) (Y : V) (n : ℕ) :
    (babyTable O rec Y n).mults = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [babyTable, Counted.bind_mults, cmul_mults, Counted.pure_mults, ih]

theorem babyTable_auts (O : Ops R V) (rec : ℕ → ℕ × ℕ) (Y : V) (n : ℕ) :
    (babyTable O rec Y n).auts = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [babyTable, Counted.bind_auts, cmul_auts, Counted.pure_auts, ih]

/-- The giant-step table: `P i = Z^{2^i}` for `i ≤ m`, by `m` squarings. -/
def giantTable (O : Ops R V) (Z : V) : ℕ → Counted (ℕ → V)
  | 0 => pure (fun _ => Z)
  | m + 1 => do
      let P ← giantTable O Z m
      let s ← cmul O (P m) (P m)
      pure (Function.update P (m + 1) s)

theorem giantTable_mults (O : Ops R V) (Z : V) (m : ℕ) :
    (giantTable O Z m).mults = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [giantTable, Counted.bind_mults, cmul_mults, Counted.pure_mults, ih]

theorem giantTable_auts (O : Ops R V) (Z : V) (m : ℕ) :
    (giantTable O Z m).auts = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [giantTable, Counted.bind_auts, cmul_auts, Counted.pure_auts, ih]

/-- The free linear combination `Σ_{i<n} c_i · T i` (scalar multiplications and
    additions only). -/
def linComb (O : Ops R V) (T : ℕ → V) (c : ℕ → R) : ℕ → V
  | 0 => O.zero
  | n + 1 => O.add (linComb O T c n) (O.smul (c n) (T n))

/-- The `j`-th block `C^{(j)} = Σ_{i<k} q_{jk+i} · Yⁱ` (free). -/
def block (O : Ops R V) (T : ℕ → V) (k : ℕ) (q : ℕ → R) (j : ℕ) : V :=
  linComb O T (fun i => q (j * k + i)) k

theorem two_pow_pred_clog_lt {n : ℕ} (h : 1 < n) : 2 ^ (Nat.clog 2 n - 1) < n := by
  have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
  simpa [Nat.pred_eq_sub_one] using this

/-- The Paterson–Stockmeyer recursion on `n` consecutive blocks starting at `off`:
    `PS(n, off) = PS(h, off) + Z^h · PS(n − h, off + h)` with `h = 2^{⌈log₂ n⌉ − 1}`,
    where `Zp i` holds `Z^{2^i}`.  One `cmul` per recursion node. -/
def psRec (O : Ops R V) (Zp : ℕ → V) (blk : ℕ → V) (n off : ℕ) : Counted V :=
  if h : n ≤ 1 then pure (blk off) else do
    let L ← psRec O Zp blk (2 ^ (Nat.clog 2 n - 1)) off
    let Rr ← psRec O Zp blk (n - 2 ^ (Nat.clog 2 n - 1)) (off + 2 ^ (Nat.clog 2 n - 1))
    let p ← cmul O (Zp (Nat.clog 2 n - 1)) Rr
    pure (O.add L p)
termination_by n
decreasing_by
  all_goals
    have h1 := two_pow_pred_clog_lt (show 1 < n by omega)
    have h2 : 0 < 2 ^ (Nat.clog 2 n - 1) := by positivity
    omega

/-- The recursion on `n ≥ 1` blocks costs `n − 1` non-scalar multiplications. -/
theorem psRec_mults (O : Ops R V) (Zp : ℕ → V) (blk : ℕ → V) :
    ∀ n off, 1 ≤ n → (psRec O Zp blk n off).mults = n - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro off hn
      rcases Nat.lt_or_ge 1 n with h | h
      · rw [psRec, dif_neg (by omega)]
        have hlt := two_pow_pred_clog_lt h
        have hpos : 0 < 2 ^ (Nat.clog 2 n - 1) := by positivity
        simp only [Counted.bind_mults, Counted.pure_mults, cmul_mults]
        rw [ih _ hlt _ hpos, ih _ (by omega) _ (by omega)]
        omega
      · have h1 : n = 1 := by omega
        subst h1
        rw [psRec, dif_pos le_rfl]
        rfl

theorem psRec_auts (O : Ops R V) (Zp : ℕ → V) (blk : ℕ → V) :
    ∀ n off, (psRec O Zp blk n off).auts = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro off
      rcases Nat.lt_or_ge 1 n with h | h
      · rw [psRec, dif_neg (by omega)]
        have hlt := two_pow_pred_clog_lt h
        have hpos : 0 < 2 ^ (Nat.clog 2 n - 1) := by positivity
        simp only [Counted.bind_auts, Counted.pure_auts, cmul_auts]
        rw [ih _ hlt, ih _ (by omega)]
      · rw [psRec, dif_pos h]
        rfl

/-- **Paterson–Stockmeyer** with baby-step parameter `k` and `g` blocks, for the
    polynomial with coefficients `q`:
    1. baby steps `Y², …, Y^{k−1}` (`k − 2` products, recipe `rec`);
    2. `Z = Y^k = Y^{(rec k).1} · Y^{(rec k).2}` (one product) and the squarings
       `Z², …, Z^{2^{⌈log₂ g⌉−1}}` (`⌈log₂ g⌉ − 1` products);
    3. the blocks `C^{(j)} = Σ_{i<k} q_{jk+i} Yⁱ` (free) and the recursion
       `Σ_{j<g} C^{(j)} Z^j` (`g − 1` products). -/
def psEval (O : Ops R V) (rec : ℕ → ℕ × ℕ) (k g : ℕ) (q : ℕ → R) (Y : V) : Counted V := do
  let T ← babyTable O rec Y (k - 2)
  let Z ← cmul O (T (rec k).1) (T (rec k).2)
  let Zp ← giantTable O Z (Nat.clog 2 g - 1)
  psRec O Zp (block O T k q) g 0

/-- **PS count.**  For `g ≥ 2` blocks the evaluator uses exactly
    `(k − 2) + ⌈log₂ g⌉ + (g − 1)` non-scalar multiplications, for every
    interpretation, recipe and coefficient sequence. -/
theorem psEval_mults (O : Ops R V) (rec : ℕ → ℕ × ℕ) (k g : ℕ) (q : ℕ → R) (Y : V)
    (hg : 2 ≤ g) :
    (psEval O rec k g q Y).mults = (k - 2) + Nat.clog 2 g + (g - 1) := by
  have hc : 1 ≤ Nat.clog 2 g := Nat.clog_pos (by norm_num) hg
  simp only [psEval, Counted.bind_mults, cmul_mults, babyTable_mults, giantTable_mults]
  rw [psRec_mults O _ _ g 0 (by omega)]
  omega

/-- PS uses no automorphism. -/
theorem psEval_auts (O : Ops R V) (rec : ℕ → ℕ × ℕ) (k g : ℕ) (q : ℕ → R) (Y : V) :
    (psEval O rec k g q Y).auts = 0 := by
  simp only [psEval, Counted.bind_auts, cmul_auts, babyTable_auts, giantTable_auts, psRec_auts]

section PSVal
variable [CommRing R] (φ : R →+* R)

/-- Values of the baby-step table: `T i = Yⁱ` for `i ≤ n + 1`. -/
theorem babyTable_val {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) (Y : DVal R) (n : ℕ) :
    ∀ i, i ≤ n + 1 → (((babyTable (valOps φ) rec Y n).val) i).v = Y.v ^ i := by
  induction n with
  | zero =>
      intro i hi
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simp [babyTable]
      · have h1 : i = 1 := by omega
        subst h1; simp [babyTable]
  | succ n ih =>
      intro i hi
      simp only [babyTable, Counted.bind_val, Counted.pure_val, cmul_val, valOps_mul]
      rcases Nat.lt_or_ge i (n + 2) with h | h
      · rw [Function.update_of_ne (by omega)]
        exact ih i (by omega)
      · have h2 : i = n + 2 := by omega
        subst h2
        obtain ⟨ha, hb, hab⟩ := hrec (n + 2) (by omega)
        rw [Function.update_self]
        simp only
        rw [ih _ (by omega), ih _ (by omega), ← pow_add, hab]

/-- `T 0` is a constant, at depth `0`. -/
theorem babyTable_depth_zero (rec : ℕ → ℕ × ℕ) (Y : DVal R) (n : ℕ) :
    (((babyTable (valOps φ) rec Y n).val) 0).depth = 0 := by
  induction n with
  | zero => simp [babyTable]
  | succ n ih =>
      simp only [babyTable, Counted.bind_val, Counted.pure_val]
      rw [Function.update_of_ne (by omega)]
      exact ih

/-- Depths of the balanced baby-step table: `Yⁱ` sits `⌈log₂ i⌉` levels above `Y`. -/
theorem babyTable_depth_bal (Y : DVal R) (n : ℕ) :
    ∀ i, 1 ≤ i → i ≤ n + 1 →
      (((babyTable (valOps φ) bal Y n).val) i).depth = Y.depth + Nat.clog 2 i := by
  induction n with
  | zero =>
      intro i h1 hi
      have h : i = 1 := by omega
      subst h; simp [babyTable]
  | succ n ih =>
      intro i h1 hi
      simp only [babyTable, Counted.bind_val, Counted.pure_val, cmul_val, valOps_mul]
      rcases Nat.lt_or_ge i (n + 2) with h | h
      · rw [Function.update_of_ne (by omega)]
        exact ih i h1 (by omega)
      · have h2 : i = n + 2 := by omega
        subst h2
        rw [Function.update_self]
        simp only [bal]
        rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega),
          BGVNoise.clog_two_half (i := n + 2) (by omega)]
        have hmono : Nat.clog 2 ((n + 2) / 2) ≤ Nat.clog 2 (n + 2 - (n + 2) / 2) :=
          Nat.clog_mono_right 2 (by omega)
        omega

/-- Values of the giant-step table: `P i = Z^{2^i}` for `i ≤ m`. -/
theorem giantTable_val (Z : DVal R) (m : ℕ) :
    ∀ i, i ≤ m → (((giantTable (valOps φ) Z m).val) i).v = Z.v ^ 2 ^ i := by
  induction m with
  | zero => intro i hi; have h : i = 0 := by omega
            subst h; simp [giantTable]
  | succ m ih =>
      intro i hi
      simp only [giantTable, Counted.bind_val, Counted.pure_val, cmul_val, valOps_mul]
      rcases Nat.lt_or_ge i (m + 1) with h | h
      · rw [Function.update_of_ne (by omega)]
        exact ih i (by omega)
      · have h2 : i = m + 1 := by omega
        subst h2
        rw [Function.update_self]
        simp only
        rw [ih m le_rfl, ← pow_add, ← two_mul, ← pow_succ']

/-- Depths of the giant-step table: `Z^{2^i}` sits `i` levels above `Z`. -/
theorem giantTable_depth (Z : DVal R) (m : ℕ) :
    ∀ i, i ≤ m → (((giantTable (valOps φ) Z m).val) i).depth = Z.depth + i := by
  induction m with
  | zero => intro i hi; have h : i = 0 := by omega
            subst h; simp [giantTable]
  | succ m ih =>
      intro i hi
      simp only [giantTable, Counted.bind_val, Counted.pure_val, cmul_val, valOps_mul]
      rcases Nat.lt_or_ge i (m + 1) with h | h
      · rw [Function.update_of_ne (by omega)]
        exact ih i (by omega)
      · have h2 : i = m + 1 := by omega
        subst h2
        rw [Function.update_self]
        simp only
        rw [ih m le_rfl]
        omega

theorem linComb_val (T : ℕ → DVal R) (c : ℕ → R) (n : ℕ) :
    (linComb (valOps φ) T c n).v = ∑ i ∈ Finset.range n, c i * (T i).v := by
  induction n with
  | zero => simp [linComb]
  | succ n ih => simp only [linComb, valOps_add, valOps_smul, ih, Finset.sum_range_succ]

theorem linComb_depth_le (T : ℕ → DVal R) (c : ℕ → R) (b : ℕ) (n : ℕ)
    (h : ∀ i, i < n → (T i).depth ≤ b) : (linComb (valOps φ) T c n).depth ≤ b := by
  induction n with
  | zero => simp [linComb]
  | succ n ih =>
      simp only [linComb, valOps_add, valOps_smul]
      have h1 := ih (fun i hi => h i (by omega))
      have h2 := h n (by omega)
      omega

/-- Value of the recursion: `Σ_{j<n} blk(off + j) · z^j`, when `Zp i = z^{2^i}` for the
    indices the recursion reads. -/
theorem psRec_val (Zp : ℕ → DVal R) (blk : ℕ → DVal R) (z : R) (N : ℕ)
    (hZ : ∀ i, i < Nat.clog 2 N → (Zp i).v = z ^ 2 ^ i) :
    ∀ n, n ≤ N → 1 ≤ n → ∀ off,
      ((psRec (valOps φ) Zp blk n off).val).v =
        ∑ j ∈ Finset.range n, (blk (off + j)).v * z ^ j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hN hn off
      rcases Nat.lt_or_ge 1 n with h | h
      · rw [psRec, dif_neg (by omega)]
        have hlt := two_pow_pred_clog_lt h
        have hpos : 0 < 2 ^ (Nat.clog 2 n - 1) := by positivity
        have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) h
        have hcN : Nat.clog 2 n ≤ Nat.clog 2 N := Nat.clog_mono_right 2 hN
        simp only [Counted.bind_val, Counted.pure_val, cmul_val, valOps_mul, valOps_add]
        rw [ih _ hlt (by omega) hpos off, ih _ (by omega) (by omega) (by omega),
          hZ _ (by omega)]
        have hsplit : n = 2 ^ (Nat.clog 2 n - 1) + (n - 2 ^ (Nat.clog 2 n - 1)) := by omega
        conv_rhs => rw [hsplit, Finset.sum_range_add]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add, add_assoc]
        ring
      · have h1 : n = 1 := by omega
        subst h1
        rw [psRec, dif_pos le_rfl]
        simp

/-- Depth of the recursion, upper bound. -/
theorem psRec_depth_le (Zp : ℕ → DVal R) (blk : ℕ → DVal R) (b N : ℕ)
    (hZ : ∀ i, i < Nat.clog 2 N → (Zp i).depth = b + i) (hb : ∀ j, (blk j).depth ≤ b) :
    ∀ n, n ≤ N → ∀ off,
      ((psRec (valOps φ) Zp blk n off).val).depth ≤ b + Nat.clog 2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hN off
      rcases Nat.lt_or_ge 1 n with h | h
      · rw [psRec, dif_neg (by omega)]
        have hlt := two_pow_pred_clog_lt h
        have hpos : 0 < 2 ^ (Nat.clog 2 n - 1) := by positivity
        have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) h
        have hcN : Nat.clog 2 n ≤ Nat.clog 2 N := Nat.clog_mono_right 2 hN
        simp only [Counted.bind_val, Counted.pure_val, cmul_val, valOps_mul, valOps_add]
        rw [hZ _ (by omega)]
        have hL := ih _ hlt (by omega) off
        have hR := ih (n - 2 ^ (Nat.clog 2 n - 1)) (by omega) (by omega)
          (off + 2 ^ (Nat.clog 2 n - 1))
        rw [Nat.clog_pow 2 _ (by norm_num)] at hL
        have hR' : Nat.clog 2 (n - 2 ^ (Nat.clog 2 n - 1)) ≤ Nat.clog 2 n - 1 := by
          apply Nat.clog_le_of_le_pow
          have h1 := Nat.le_pow_clog (b := 2) (by norm_num) n
          have h2 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
            rw [← pow_succ']; congr 1; omega
          omega
        omega
      · rw [psRec, dif_pos h]
        exact (hb off).trans (by simp)

/-- Depth of the recursion on `n ≥ 2` blocks: exactly `⌈log₂ n⌉` above `Z`. -/
theorem psRec_depth (Zp : ℕ → DVal R) (blk : ℕ → DVal R) (b N : ℕ)
    (hZ : ∀ i, i < Nat.clog 2 N → (Zp i).depth = b + i) (hb : ∀ j, (blk j).depth ≤ b)
    {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (off : ℕ) :
    ((psRec (valOps φ) Zp blk n off).val).depth = b + Nat.clog 2 n := by
  apply le_antisymm (psRec_depth_le φ Zp blk b N hZ hb n hN off)
  rw [psRec, dif_neg (by omega)]
  have hc : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have hcN : Nat.clog 2 n ≤ Nat.clog 2 N := Nat.clog_mono_right 2 hN
  simp only [Counted.bind_val, Counted.pure_val, cmul_val, valOps_mul, valOps_add]
  rw [hZ _ (by omega)]
  omega

/-- Regrouping `Σ_{j<g} (Σ_{i<k} q_{jk+i} yⁱ)(y^k)^j = Σ_{e<kg} q_e y^e`. -/
theorem sum_blocks (q : ℕ → R) (y : R) (k g : ℕ) :
    ∑ j ∈ Finset.range g, (∑ i ∈ Finset.range k, q (j * k + i) * y ^ i) * (y ^ k) ^ j =
      ∑ e ∈ Finset.range (k * g), q e * y ^ e := by
  induction g with
  | zero => simp
  | succ g ih =>
      rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm g k, pow_add, ← pow_mul]
      ring

/-- **PS value.**  For `k ≥ 2`, `g ≥ 1` and a valid recipe, the evaluator returns
    `Σ_{e<kg} q_e · Y^e`. -/
theorem psEval_val {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ} (hk : 2 ≤ k)
    (hg : 1 ≤ g) (q : ℕ → R) (Y : DVal R) :
    ((psEval (valOps φ) rec k g q Y).val).v =
      ∑ e ∈ Finset.range (k * g), q e * Y.v ^ e := by
  obtain ⟨ha, hb, hab⟩ := hrec k hk
  simp only [psEval, Counted.bind_val, cmul_val]
  rw [psRec_val φ _ _ (Y.v ^ k) g ?_ g le_rfl hg 0]
  · rw [← sum_blocks]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [zero_add]
    simp only [block]
    rw [linComb_val]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [babyTable_val φ hrec Y (k - 2) i (by omega)]
  · intro i hi
    rw [giantTable_val φ _ _ i (by omega)]
    simp only [valOps_mul]
    rw [babyTable_val φ hrec Y (k - 2) _ (by omega),
      babyTable_val φ hrec Y (k - 2) _ (by omega), ← pow_add, hab]

/-- **PS value on a polynomial.**  If `natDegree Q < k·g` the evaluator returns
    `Q(Y)`. -/
theorem psEval_val_poly {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ} (hk : 2 ≤ k)
    (hg : 1 ≤ g) (Q : Polynomial R) (hQ : Q.natDegree < k * g) (Y : DVal R) :
    ((psEval (valOps φ) rec k g Q.coeff Y).val).v = Q.eval Y.v := by
  rw [psEval_val φ hrec hk hg, Polynomial.eval_eq_sum_range' hQ]

/-- **PS depth, balanced recipe.**  For `k ≥ 2`, `g ≥ 2`, with the baby steps formed as
    a product tree and `Z = Y^{⌊k/2⌋}·Y^{⌈k/2⌉}`, the result sits exactly
    `⌈log₂ k⌉ + ⌈log₂ g⌉` levels above `Y`. -/
theorem psEval_depth_bal {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g) (q : ℕ → R) (Y : DVal R) :
    ((psEval (valOps φ) bal k g q Y).val).depth =
      Y.depth + Nat.clog 2 k + Nat.clog 2 g := by
  have hc : 1 ≤ Nat.clog 2 g := Nat.clog_pos (by norm_num) hg
  have hZd : ((valOps φ).mul (((babyTable (valOps φ) bal Y (k - 2)).val) (bal k).1)
      (((babyTable (valOps φ) bal Y (k - 2)).val) (bal k).2)).depth =
      Y.depth + Nat.clog 2 k := by
    simp only [valOps_mul, bal]
    rw [babyTable_depth_bal φ Y (k - 2) _ (by omega) (by omega),
      babyTable_depth_bal φ Y (k - 2) _ (by omega) (by omega),
      BGVNoise.clog_two_half hk]
    have hmono : Nat.clog 2 (k / 2) ≤ Nat.clog 2 (k - k / 2) :=
      Nat.clog_mono_right 2 (by omega)
    omega
  simp only [psEval, Counted.bind_val, cmul_val]
  rw [psRec_depth φ _ _ (Y.depth + Nat.clog 2 k) g ?_ ?_ hg le_rfl 0]
  · intro i hi
    rw [giantTable_depth φ _ _ i (by omega), hZd]
  · intro j
    simp only [block]
    apply linComb_depth_le
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      rw [babyTable_depth_zero]
      omega
    · rw [babyTable_depth_bal φ Y (k - 2) i h0 (by omega)]
      have : Nat.clog 2 i ≤ Nat.clog 2 k := Nat.clog_mono_right 2 (by omega)
      omega

end PSVal

end CountedEval
