/-
  HomScheme.lean

  An abstract homomorphic layer for the counted programs of `CountedEval.lean` and
  `CountedCost.lean`, for

    "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping".

  The paper states Proposition "Orbit-product evaluation" and Lemma "Correctness" (of
  Algorithm 2) for ENCRYPTIONS.  The earlier files prove them for the ring elements the
  ciphertexts carry.  This file supplies the missing layer.

  What "encryption" means here.  `HomEval.Scheme R φ` is an EXACT homomorphic evaluation
  interface over a commutative ring `R` with a ring endomorphism `φ`: a ciphertext type
  `Ct`, a decryption map `dec : Ct → R` and operations `mul`, `aut`, `add`, `smul`, `one`,
  `zero` on `Ct` that commute with `dec`.  "`ct` is an encryption of `x`" means
  `dec ct = x`, nothing more.  There is no key, no randomness, no security notion and no
  noise: every operation is assumed to decrypt correctly.  So the theorems below are
  correctness statements RELATIVE to an evaluation interface that decrypts correctly; the
  noise budget under which a concrete BGV/BFV instantiation does so is the subject of
  `Noise.lean` and is not re-proved here.

  Contents (no unproved placeholders):

  * `cmap`, `cmap_bind`, `OpsHom`
        a morphism of operation interfaces `f : V → W`, `O₁ → O₂`;
  * `orbit_hom`, `runChain_hom`, `babyTable_hom`, `giantTable_hom`, `linComb_hom`,
    `psRec_hom`, `psEval_hom`, `factoredEval_hom`, `composedEval_hom`
        **general transfer**: every counted program commutes with a morphism of
        interfaces, with the same numbers of products and automorphisms
        (`cmap f (prog O₁ x) = prog O₂ (f x)` is an equality of the triples
        `⟨value, mults, auts⟩`);
  * `ringOps`, `valOps_hom`
        the plain interpretation on `R`, and `DVal.v` as a morphism `valOps φ → ringOps φ`;
  * `Scheme`, `Scheme.ops`, `Scheme.dec_hom`
        the scheme structure, its `Ops R Ct`, and `dec` as a morphism to `ringOps φ`;
  * `Scheme.idScheme`, `Scheme.depthScheme`, `Scheme.masked`, `Scheme.masked_dec_not_injective`
        three instances; the third has `Ct = R × R`, `dec (a, b) = a − b`, a product that
        is not the componentwise one and a non-injective `dec`;
  * `transfer_orbit`, `transfer_psEval`, `transfer_factoredEval`, `transfer_composedEval`
        `dec` of the program run on ciphertexts = the program on the decrypted inputs,
        with the same counts;
  * `orbit_encrypted`, `orbit_encrypted_two_pow`, `orbit_encrypted_general`
        **Proposition "Orbit-product evaluation" on ciphertexts**;
  * `composedEval_encrypted`, `composedEval_encrypted_four`, `composedEval_encrypted_six`,
    `composedEval_encrypted_seq`, `pipeline_encrypted`
        **Lemma "Correctness" of Algorithm 2 on ciphertexts**, for `r = 4`, `r = 6` and
        every `r ≥ 2`, and Algorithm 6 followed by Algorithm 2 for every `x ∈ S`.
-/
import Mathlib
import SymmetryGraded.CountedCost
import SymmetryGraded.AlgConstruction

namespace HomEval

open CountedEval Polynomial

universe u

/-! ## 1. Morphisms of operation interfaces and the general transfer -/

section Transfer

/-- Apply a function to the value of a counted computation, keeping both counters. -/
def cmap {α β : Type u} (f : α → β) (c : Counted α) : Counted β := ⟨f c.val, c.mults, c.auts⟩

@[simp] theorem cmap_val {α β : Type u} (f : α → β) (c : Counted α) :
    (cmap f c).val = f c.val := rfl
@[simp] theorem cmap_mults {α β : Type u} (f : α → β) (c : Counted α) :
    (cmap f c).mults = c.mults := rfl
@[simp] theorem cmap_auts {α β : Type u} (f : α → β) (c : Counted α) :
    (cmap f c).auts = c.auts := rfl

theorem cmap_pure {α β : Type u} (f : α → β) (a : α) (b : β) (h : f a = b) :
    cmap f (pure a) = pure b := by
  subst h; rfl

/-- `cmap` through a bind: map the first computation by `h`, the continuation by `f`. -/
theorem cmap_bind {α α' β β' : Type u} (f : β → β') (h : α → α') (x : Counted α)
    (x' : Counted α') (g : α → Counted β) (g' : α' → Counted β')
    (hx : cmap h x = x') (hg : ∀ a, cmap f (g a) = g' (h a)) :
    cmap f (x >>= g) = x' >>= g' := by
  subst hx
  have hgx := hg x.val
  show (⟨f (g x.val).val, x.mults + (g x.val).mults, x.auts + (g x.val).auts⟩ : Counted β') =
    ⟨(g' (h x.val)).val, x.mults + (g' (h x.val)).mults, x.auts + (g' (h x.val)).auts⟩
  rw [← hgx]
  rfl

variable {R V W : Type u}

/-- `f : V → W` is a morphism from the interface `O₁` on `V` to the interface `O₂` on `W`. -/
structure OpsHom (O₁ : Ops R V) (O₂ : Ops R W) (f : V → W) : Prop where
  map_mul : ∀ a b, f (O₁.mul a b) = O₂.mul (f a) (f b)
  map_aut : ∀ e a, f (O₁.aut e a) = O₂.aut e (f a)
  map_add : ∀ a b, f (O₁.add a b) = O₂.add (f a) (f b)
  map_smul : ∀ c a, f (O₁.smul c a) = O₂.smul c (f a)
  map_one : f O₁.one = O₂.one
  map_zero : f O₁.zero = O₂.zero

variable {O₁ : Ops R V} {O₂ : Ops R W} {f : V → W} (H : OpsHom O₁ O₂ f)
include H

theorem cmul_hom (a b : V) : cmap f (cmul O₁ a b) = cmul O₂ (f a) (f b) := by
  show (⟨f (O₁.mul a b), 1, 0⟩ : Counted W) = ⟨O₂.mul (f a) (f b), 1, 0⟩
  rw [H.map_mul]

theorem caut_hom (e : ℕ) (a : V) : cmap f (caut O₁ e a) = caut O₂ e (f a) := by
  show (⟨f (O₁.aut e a), 0, 1⟩ : Counted W) = ⟨O₂.aut e (f a), 0, 1⟩
  rw [H.map_aut]

/-- **Transfer, orbit product.** -/
theorem orbit_hom (x : V) (d : ℕ) : cmap f (orbit O₁ x d) = orbit O₂ (f x) d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      match d with
      | 0 =>
          rw [orbit, orbit]
          exact cmap_pure f _ _ H.map_one
      | 1 =>
          rw [orbit, orbit]
          exact cmap_pure f _ _ rfl
      | (e + 2) =>
          rw [orbit, orbit]
          by_cases hpar : (e + 2) % 2 = 0
          · rw [if_pos hpar, if_pos hpar]
            refine cmap_bind f f _ _ _ _ (ih _ (by omega)) (fun N => ?_)
            refine cmap_bind f f _ _ _ _ (caut_hom H _ _) (fun t => ?_)
            exact cmul_hom H _ _
          · rw [if_neg hpar, if_neg hpar]
            refine cmap_bind f f _ _ _ _ (ih _ (by omega)) (fun N => ?_)
            refine cmap_bind f f _ _ _ _ (caut_hom H _ _) (fun t => ?_)
            exact cmul_hom H _ _

/-- **Transfer, addition chains.** -/
theorem runChain_hom (x : V) (steps : List (ℕ × ℕ)) :
    ∀ regs : List V,
      cmap (List.map f) (runChain O₁ x steps regs) = runChain O₂ (f x) steps (regs.map f) := by
  induction steps with
  | nil => intro regs; rfl
  | cons s t ih =>
      intro regs
      simp only [runChain]
      refine cmap_bind (List.map f) f _ _ _ _ ?_ (fun p => ?_)
      · rw [cmul_hom H, List.getD_map, List.getD_map]
      · rw [ih]
        simp

/-- **Transfer, baby-step table.** -/
theorem babyTable_hom (rec : ℕ → ℕ × ℕ) (Y : V) (n : ℕ) :
    cmap (fun T : ℕ → V => f ∘ T) (babyTable O₁ rec Y n) = babyTable O₂ rec (f Y) n := by
  induction n with
  | zero =>
      simp only [babyTable]
      apply cmap_pure
      funext i
      by_cases h : i = 0 <;> simp [h, H.map_one]
  | succ n ih =>
      simp only [babyTable]
      refine cmap_bind _ (fun T : ℕ → V => f ∘ T) _ _ _ _ ih (fun T => ?_)
      refine cmap_bind _ f _ _ _ _ (cmul_hom H _ _) (fun p => ?_)
      exact cmap_pure _ _ _ (Function.comp_update f T (n + 2) p)

/-- **Transfer, giant-step table.** -/
theorem giantTable_hom (Z : V) (m : ℕ) :
    cmap (fun P : ℕ → V => f ∘ P) (giantTable O₁ Z m) = giantTable O₂ (f Z) m := by
  induction m with
  | zero =>
      simp only [giantTable]
      exact cmap_pure _ _ _ rfl
  | succ m ih =>
      simp only [giantTable]
      refine cmap_bind _ (fun P : ℕ → V => f ∘ P) _ _ _ _ ih (fun P => ?_)
      refine cmap_bind _ f _ _ _ _ (cmul_hom H _ _) (fun s => ?_)
      exact cmap_pure _ _ _ (Function.comp_update f P (m + 1) s)

/-- **Transfer, free linear combinations.** -/
theorem linComb_hom (T : ℕ → V) (c : ℕ → R) (n : ℕ) :
    f (linComb O₁ T c n) = linComb O₂ (f ∘ T) c n := by
  induction n with
  | zero => exact H.map_zero
  | succ n ih =>
      simp only [linComb]
      rw [H.map_add, H.map_smul, ih]
      rfl

theorem block_hom (T : ℕ → V) (k : ℕ) (q : ℕ → R) :
    f ∘ block O₁ T k q = block O₂ (f ∘ T) k q := by
  funext j
  exact linComb_hom H T _ k

/-- **Transfer, Paterson–Stockmeyer recursion.** -/
theorem psRec_hom (Zp blk : ℕ → V) :
    ∀ n off, cmap f (psRec O₁ Zp blk n off) = psRec O₂ (f ∘ Zp) (f ∘ blk) n off := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro off
      rcases Nat.lt_or_ge 1 n with h | h
      · conv_lhs => rw [psRec, dif_neg (by omega)]
        conv_rhs => rw [psRec, dif_neg (by omega)]
        have hlt := two_pow_pred_clog_lt h
        have hpos : 0 < 2 ^ (Nat.clog 2 n - 1) := by positivity
        refine cmap_bind f f _ _ _ _ (ih _ hlt _) (fun L => ?_)
        refine cmap_bind f f _ _ _ _ (ih _ (by omega) _) (fun Rr => ?_)
        refine cmap_bind f f _ _ _ _ (cmul_hom H _ _) (fun p => ?_)
        exact cmap_pure _ _ _ (H.map_add _ _)
      · conv_lhs => rw [psRec, dif_pos h]
        conv_rhs => rw [psRec, dif_pos h]
        exact cmap_pure _ _ _ rfl

/-- **Transfer, Paterson–Stockmeyer.** -/
theorem psEval_hom (rec : ℕ → ℕ × ℕ) (k g : ℕ) (q : ℕ → R) (Y : V) :
    cmap f (psEval O₁ rec k g q Y) = psEval O₂ rec k g q (f Y) := by
  unfold psEval
  refine cmap_bind f (fun T : ℕ → V => f ∘ T) _ _ _ _ (babyTable_hom H rec Y (k - 2))
    (fun T => ?_)
  refine cmap_bind f f _ _ _ _ (cmul_hom H _ _) (fun Z => ?_)
  refine cmap_bind f (fun P : ℕ → V => f ∘ P) _ _ _ _ (giantTable_hom H Z _) (fun Zp => ?_)
  exact (psRec_hom H Zp (block O₁ T k q) g 0).trans (by rw [block_hom H])

/-- **Transfer, factored evaluation.** -/
theorem factoredEval_hom (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g : ℕ) (c1 : R) (q : ℕ → R)
    (x : V) :
    cmap f (factoredEval O₁ c rec k g c1 q x) = factoredEval O₂ c rec k g c1 q (f x) := by
  unfold factoredEval
  refine cmap_bind f (List.map f) _ _ _ _ (runChain_hom H x c.steps [x]) (fun regs => ?_)
  refine cmap_bind f f _ _ _ _
    ((psEval_hom H rec k g q _).trans (by rw [List.getD_map])) (fun Qv => ?_)
  refine cmap_bind f f _ _ _ _
    ((cmul_hom H _ _).trans (by rw [List.getD_map])) (fun p => ?_)
  exact cmap_pure _ _ _ (by rw [H.map_add, H.map_smul])

/-- **Transfer, ComposedEval (Algorithm 2).** -/
theorem composedEval_hom (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g d : ℕ) (c1 cc : R)
    (q : ℕ → R) (x : V) :
    cmap f (composedEval O₁ c rec k g d c1 cc q x) =
      composedEval O₂ c rec k g d c1 cc q (f x) := by
  unfold composedEval
  refine cmap_bind f (List.map f) _ _ _ _ (runChain_hom H x c.steps [x]) (fun regs => ?_)
  refine cmap_bind f f _ _ _ _
    ((psEval_hom H rec k g q _).trans (by rw [List.getD_map])) (fun Cv => ?_)
  refine cmap_bind f f _ _ _ _ (orbit_hom H Cv d) (fun o => ?_)
  refine cmap_bind f f _ _ _ _
    ((cmul_hom H _ _).trans (by rw [List.getD_map])) (fun p => ?_)
  exact cmap_pure _ _ _ (by rw [H.map_add, H.map_smul, H.map_smul])

end Transfer

/-! ## 2. The plain interpretation and the scheme structure -/

section SchemeDef

variable {R : Type u} [CommRing R]

/-- The interpretation of the interface on the ring `R` itself. -/
def ringOps (φ : R →+* R) : Ops R R where
  mul a b := a * b
  aut e a := (φ ^ e) a
  add a b := a + b
  smul c a := c * a
  one := 1
  zero := 0

/-- Forgetting the depth is a morphism `valOps φ → ringOps φ`. -/
theorem valOps_hom (φ : R →+* R) : OpsHom (valOps φ) (ringOps φ) DVal.v :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- **A correct homomorphic evaluation interface** over `(R, φ)`.

    `Ct` is the ciphertext type and `dec` the decryption map; the operations on
    ciphertexts decrypt to the corresponding operations of `R`, EXACTLY.  Noise is
    abstracted away: the structure describes an evaluation interface that decrypts
    correctly, and every theorem stated for a `Scheme` is relative to that assumption.
    The conditions under which a BGV/BFV instantiation satisfies it (the noise budget and
    the level count) are the subject of `Noise.lean`.  The structure carries no key, no
    randomness and no security statement. -/
structure Scheme (R : Type u) [CommRing R] (φ : R →+* R) where
  /-- ciphertexts -/
  Ct : Type u
  /-- decryption -/
  dec : Ct → R
  /-- homomorphic product of two ciphertexts -/
  mul : Ct → Ct → Ct
  /-- homomorphic application of `φ^e` -/
  aut : ℕ → Ct → Ct
  /-- homomorphic sum -/
  add : Ct → Ct → Ct
  /-- product by a plaintext constant -/
  smul : R → Ct → Ct
  /-- an encoding of the constant `1` -/
  one : Ct
  /-- an encoding of the constant `0` -/
  zero : Ct
  dec_mul : ∀ a b, dec (mul a b) = dec a * dec b
  dec_aut : ∀ e a, dec (aut e a) = (φ ^ e) (dec a)
  dec_add : ∀ a b, dec (add a b) = dec a + dec b
  dec_smul : ∀ c a, dec (smul c a) = c * dec a
  dec_one : dec one = 1
  dec_zero : dec zero = 0

namespace Scheme

variable {φ : R →+* R}

/-- The operation interface of a scheme, on which the counted programs run. -/
def ops (S : Scheme R φ) : Ops R S.Ct := ⟨S.mul, S.aut, S.add, S.smul, S.one, S.zero⟩

/-- Decryption is a morphism from the scheme's interface to the plain one. -/
theorem dec_hom (S : Scheme R φ) : OpsHom S.ops (ringOps φ) S.dec :=
  ⟨S.dec_mul, S.dec_aut, S.dec_add, S.dec_smul, S.dec_one, S.dec_zero⟩

/-- `ct` is an encryption of `x`: it decrypts to `x`. -/
def Encrypts (S : Scheme R φ) (ct : S.Ct) (x : R) : Prop := S.dec ct = x

variable (φ)

/-- Instance 1: the identity scheme, `Ct = R`, `dec = id`. -/
def idScheme : Scheme R φ where
  Ct := R
  dec := id
  mul a b := a * b
  aut e a := (φ ^ e) a
  add a b := a + b
  smul c a := c * a
  one := 1
  zero := 0
  dec_mul _ _ := rfl
  dec_aut _ _ := rfl
  dec_add _ _ := rfl
  dec_smul _ _ := rfl
  dec_one := rfl
  dec_zero := rfl

/-- Instance 2: ciphertexts carry a value and a multiplicative depth (`valOps φ`);
    decryption forgets the depth. -/
def depthScheme : Scheme R φ where
  Ct := DVal R
  dec := DVal.v
  mul := (valOps φ).mul
  aut := (valOps φ).aut
  add := (valOps φ).add
  smul := (valOps φ).smul
  one := (valOps φ).one
  zero := (valOps φ).zero
  dec_mul _ _ := rfl
  dec_aut _ _ := rfl
  dec_add _ _ := rfl
  dec_smul _ _ := rfl
  dec_one := rfl
  dec_zero := rfl

/-- Instance 3: the masked representation.  A ciphertext is a pair `(a, b)` decrypting to
    `a − b`; the product is `(a, b)·(c, d) = (ac + bd, ad + bc)`, which is not the
    componentwise product, and `dec` is not injective. -/
def masked : Scheme R φ where
  Ct := R × R
  dec ct := ct.1 - ct.2
  mul a b := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
  aut e a := ((φ ^ e) a.1, (φ ^ e) a.2)
  add a b := (a.1 + b.1, a.2 + b.2)
  smul c a := (c * a.1, c * a.2)
  one := (1, 0)
  zero := (0, 0)
  dec_mul a b := by ring
  dec_aut e a := by simp only [map_sub]
  dec_add a b := by ring
  dec_smul c a := by ring
  dec_one := by simp
  dec_zero := by simp

/-- In the masked scheme two different ciphertexts decrypt to the same value. -/
theorem masked_dec_not_injective [Nontrivial R] : ¬ Function.Injective (masked φ).dec := by
  intro hinj
  have h : ((1 : R), (1 : R)) = ((0 : R), (0 : R)) :=
    hinj (show (1 : R) - 1 = (0 : R) - 0 by simp)
  exact one_ne_zero (congrArg Prod.fst h)

/-- In the masked scheme the product of `(0, 1)` (an encryption of `−1`) with itself is
    `(1, 0)`, not the componentwise square `(0, 1)`. -/
theorem masked_mul_example :
    (masked φ).mul ((0 : R), (1 : R)) ((0 : R), (1 : R)) = ((1 : R), (0 : R)) := by
  show ((0 : R) * 0 + 1 * 1, (0 : R) * 1 + 1 * 0) = ((1 : R), (0 : R))
  simp

end Scheme

end SchemeDef

/-! ## 3. Transfer to a scheme: `dec (program on ciphertexts) = program on plaintexts` -/

section SchemeTransfer

variable {R : Type u} [CommRing R] {φ : R →+* R} (S : Scheme R φ)

/-- **Transfer, orbit product.**  The triple `⟨dec value, products, automorphisms⟩` of the
    program run on a ciphertext equals the triple of the program run on the plaintext. -/
theorem transfer_orbit (ct : S.Ct) (x : DVal R) (hx : S.dec ct = x.v) (d : ℕ) :
    cmap S.dec (orbit S.ops ct d) = cmap DVal.v (orbit (valOps φ) x d) := by
  rw [orbit_hom S.dec_hom, orbit_hom (valOps_hom φ), hx]

/-- **Transfer, Paterson–Stockmeyer.** -/
theorem transfer_psEval (rec : ℕ → ℕ × ℕ) (k g : ℕ) (q : ℕ → R) (ct : S.Ct) (x : DVal R)
    (hx : S.dec ct = x.v) :
    cmap S.dec (psEval S.ops rec k g q ct) = cmap DVal.v (psEval (valOps φ) rec k g q x) := by
  rw [psEval_hom S.dec_hom, psEval_hom (valOps_hom φ), hx]

/-- **Transfer, factored evaluation.** -/
theorem transfer_factoredEval (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g : ℕ) (c1 : R)
    (q : ℕ → R) (ct : S.Ct) (x : DVal R) (hx : S.dec ct = x.v) :
    cmap S.dec (factoredEval S.ops c rec k g c1 q ct) =
      cmap DVal.v (factoredEval (valOps φ) c rec k g c1 q x) := by
  rw [factoredEval_hom S.dec_hom, factoredEval_hom (valOps_hom φ), hx]

/-- **Transfer, ComposedEval.** -/
theorem transfer_composedEval (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g d : ℕ) (c1 cc : R)
    (q : ℕ → R) (ct : S.Ct) (x : DVal R) (hx : S.dec ct = x.v) :
    cmap S.dec (composedEval S.ops c rec k g d c1 cc q ct) =
      cmap DVal.v (composedEval (valOps φ) c rec k g d c1 cc q x) := by
  rw [composedEval_hom S.dec_hom, composedEval_hom (valOps_hom φ), hx]

/-- The unpacked form of the transfer for ComposedEval: decrypted value, number of
    products and number of automorphisms. -/
theorem transfer_composedEval_fields (c : PowChain) (rec : ℕ → ℕ × ℕ) (k g d : ℕ)
    (c1 cc : R) (q : ℕ → R) (ct : S.Ct) :
    S.dec (composedEval S.ops c rec k g d c1 cc q ct).val =
        ((composedEval (valOps φ) c rec k g d c1 cc q ⟨S.dec ct, 0⟩).val).v ∧
      (composedEval S.ops c rec k g d c1 cc q ct).mults =
        (composedEval (valOps φ) c rec k g d c1 cc q ⟨S.dec ct, 0⟩).mults ∧
      (composedEval S.ops c rec k g d c1 cc q ct).auts =
        (composedEval (valOps φ) c rec k g d c1 cc q ⟨S.dec ct, 0⟩).auts := by
  have h := transfer_composedEval S c rec k g d c1 cc q ct ⟨S.dec ct, 0⟩ rfl
  exact ⟨congrArg Counted.val h, congrArg Counted.mults h, congrArg Counted.auts h⟩

/-! ## 4. Proposition "Orbit-product evaluation" on ciphertexts -/

/-- The orbit program on a ciphertext: the output decrypts to `∏_{i<d} φⁱ(dec ct)`, with
    `Galois.orbSteps d` products and as many automorphisms. -/
theorem orbit_encrypted (ct : S.Ct) (d : ℕ) :
    S.dec (orbit S.ops ct d).val = ∏ i ∈ Finset.range d, (φ ^ i) (S.dec ct) ∧
      (orbit S.ops ct d).mults = Galois.orbSteps d ∧
      (orbit S.ops ct d).auts = Galois.orbSteps d := by
  have h := transfer_orbit S ct ⟨S.dec ct, 0⟩ rfl d
  exact ⟨(congrArg Counted.val h).trans (orbit_val φ ⟨S.dec ct, 0⟩ d), orbit_mults _ _ _,
    orbit_auts _ _ _⟩

/-- **Proposition "Orbit-product evaluation", `d = 2^ℓ`, on ciphertexts.**  Let `t` be
    Frobenius-fixed and `ct` an encryption of `C(t)` (`dec ct = C(t)`).  The orbit program
    outputs a ciphertext that decrypts to `Orb_d(C)(t) = ∏_{i<d} φⁱ(C(t))`, using exactly
    `ℓ = ⌈log₂ d⌉` non-scalar multiplications and exactly `ℓ` automorphisms. -/
theorem orbit_encrypted_two_pow {Cp : R[X]} {t : R} (ht : φ t = t) {ct : S.Ct}
    (hct : S.dec ct = Cp.eval t) (ℓ : ℕ) :
    S.dec (orbit S.ops ct (2 ^ ℓ)).val = (Galois.orbProd (mapRingHom φ) (2 ^ ℓ) Cp).eval t ∧
      S.dec (orbit S.ops ct (2 ^ ℓ)).val = ∏ i ∈ Finset.range (2 ^ ℓ), (φ ^ i) (Cp.eval t) ∧
      (orbit S.ops ct (2 ^ ℓ)).mults = ℓ ∧
      (orbit S.ops ct (2 ^ ℓ)).auts = ℓ ∧
      Nat.clog 2 (2 ^ ℓ) = ℓ := by
  obtain ⟨h1, h2, h3⟩ := orbit_encrypted S ct (2 ^ ℓ)
  rw [hct] at h1
  rw [orbSteps_two_pow] at h2 h3
  refine ⟨?_, h1, h2, h3, Nat.clog_pow 2 ℓ (by norm_num)⟩
  rw [Galois.eval_orbProd φ ht]
  exact h1

/-- **Proposition "Orbit-product evaluation", general `d ≥ 1`, on ciphertexts.**  Same
    program: the output decrypts to `Orb_d(C)(t)`, with `ℓ_d` products and `ℓ_d`
    automorphisms, where `ℓ_d + 1 = ⌊log₂ d⌋ + wt(d)` and `ℓ_d ≤ 2⌈log₂ d⌉`. -/
theorem orbit_encrypted_general {Cp : R[X]} {t : R} (ht : φ t = t) {ct : S.Ct}
    (hct : S.dec ct = Cp.eval t) {d : ℕ} (hd : 1 ≤ d) :
    S.dec (orbit S.ops ct d).val = (Galois.orbProd (mapRingHom φ) d Cp).eval t ∧
      S.dec (orbit S.ops ct d).val = ∏ i ∈ Finset.range d, (φ ^ i) (Cp.eval t) ∧
      (orbit S.ops ct d).mults = (orbit S.ops ct d).auts ∧
      (orbit S.ops ct d).mults + 1 = Nat.log 2 d + (Nat.digits 2 d).sum ∧
      (orbit S.ops ct d).mults ≤ 2 * Nat.clog 2 d := by
  obtain ⟨h1, h2, h3⟩ := orbit_encrypted S ct d
  rw [hct] at h1
  refine ⟨?_, h1, by rw [h2, h3], by rw [h2, orbSteps_add_one hd], ?_⟩
  · rw [Galois.eval_orbProd φ ht]
    exact h1
  · rw [h2]
    exact le_trans (Galois.orbSteps_le_two_mul_log d hd).1
      (Nat.mul_le_mul_left 2 (Nat.log_le_clog 2 d))

/-! ## 5. Lemma "Correctness" of Algorithm 2 on ciphertexts -/

/-- **Lemma "Correctness" (of Algorithm 2) on ciphertexts.**  Let
    `P = c₁X + X^{r−1}Q(X^r)` and `c·Orb_d(C) = Q + Γ·H`, with `natDegree C < k·g`, and let
    the power chain reach `x^r` and `x^{r−1}`.  Let `ct` be an encryption of `x`
    (`x = dec ct`) with `x^r` Frobenius-fixed and `Γ(x^r) = 0`.  Then ComposedEval run on
    `ct` outputs a ciphertext that decrypts to `P(x)`, with
    `|𝒞| + (k−2) + ⌈log₂ g⌉ + (g−1) + ℓ_d + 1` non-scalar multiplications and `ℓ_d`
    automorphisms. -/
theorem composedEval_encrypted {c : PowChain} {r dY dU : ℕ}
    (hc : c.Reaches r (r - 1) dY dU) {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ}
    (hk : 2 ≤ k) (hg : 2 ≤ g) {c1 cc : R} {d : ℕ} {P Q Γ H Cp : R[X]}
    (hP : P = C c1 * X + X ^ (r - 1) * expand R r Q)
    (hcoset : C cc * Galois.orbProd (mapRingHom φ) d Cp = Q + Γ * H)
    (hdeg : Cp.natDegree < k * g) (ct : S.Ct)
    (hx : φ (S.dec ct ^ r) = S.dec ct ^ r) (hΓ : Γ.eval (S.dec ct ^ r) = 0) :
    S.dec (composedEval S.ops c rec k g d c1 cc Cp.coeff ct).val = P.eval (S.dec ct) ∧
      (composedEval S.ops c rec k g d c1 cc Cp.coeff ct).mults =
        c.len + (k - 2) + Nat.clog 2 g + (g - 1) + Galois.orbSteps d + 1 ∧
      (composedEval S.ops c rec k g d c1 cc Cp.coeff ct).auts = Galois.orbSteps d := by
  obtain ⟨hv, -, -⟩ := transfer_composedEval_fields S c rec k g d c1 cc Cp.coeff ct
  refine ⟨hv.trans ?_, composedEval_mults _ _ _ _ _ _ _ _ _ _ hg,
    composedEval_auts _ _ _ _ _ _ _ _ _ _⟩
  exact (composedEval_correct φ hc hrec hk hg hP hcoset hdeg ⟨S.dec ct, 0⟩ hx hΓ).1

/-- Lemma "Correctness" on ciphertexts at `r = 4` (chain `𝒞₄`, 3 products). -/
theorem composedEval_encrypted_four {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ}
    (hk : 2 ≤ k) (hg : 2 ≤ g) {c1 cc : R} {d : ℕ} {P Q Γ H Cp : R[X]}
    (hP : P = C c1 * X + X ^ 3 * expand R 4 Q)
    (hcoset : C cc * Galois.orbProd (mapRingHom φ) d Cp = Q + Γ * H)
    (hdeg : Cp.natDegree < k * g) (ct : S.Ct)
    (hx : φ (S.dec ct ^ 4) = S.dec ct ^ 4) (hΓ : Γ.eval (S.dec ct ^ 4) = 0) :
    S.dec (composedEval S.ops chain4 rec k g d c1 cc Cp.coeff ct).val = P.eval (S.dec ct) ∧
      (composedEval S.ops chain4 rec k g d c1 cc Cp.coeff ct).mults =
        3 + (k - 2) + Nat.clog 2 g + (g - 1) + Galois.orbSteps d + 1 ∧
      (composedEval S.ops chain4 rec k g d c1 cc Cp.coeff ct).auts = Galois.orbSteps d :=
  composedEval_encrypted S chain4_reaches hrec hk hg hP hcoset hdeg ct hx hΓ

/-- Lemma "Correctness" on ciphertexts at `r = 6` (chain `𝒞₆`, 4 products). -/
theorem composedEval_encrypted_six {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ}
    (hk : 2 ≤ k) (hg : 2 ≤ g) {c1 cc : R} {d : ℕ} {P Q Γ H Cp : R[X]}
    (hP : P = C c1 * X + X ^ 5 * expand R 6 Q)
    (hcoset : C cc * Galois.orbProd (mapRingHom φ) d Cp = Q + Γ * H)
    (hdeg : Cp.natDegree < k * g) (ct : S.Ct)
    (hx : φ (S.dec ct ^ 6) = S.dec ct ^ 6) (hΓ : Γ.eval (S.dec ct ^ 6) = 0) :
    S.dec (composedEval S.ops chain6 rec k g d c1 cc Cp.coeff ct).val = P.eval (S.dec ct) ∧
      (composedEval S.ops chain6 rec k g d c1 cc Cp.coeff ct).mults =
        4 + (k - 2) + Nat.clog 2 g + (g - 1) + Galois.orbSteps d + 1 ∧
      (composedEval S.ops chain6 rec k g d c1 cc Cp.coeff ct).auts = Galois.orbSteps d :=
  composedEval_encrypted S chain6_reaches hrec hk hg hP hcoset hdeg ct hx hΓ

/-- Lemma "Correctness" on ciphertexts for every `r ≥ 2`, with the sequential chain
    `x², …, x^r` (`r − 1` products). -/
theorem composedEval_encrypted_seq {r : ℕ} (hr : 2 ≤ r) {rec : ℕ → ℕ × ℕ}
    (hrec : ValidRec rec) {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g) {c1 cc : R} {d : ℕ}
    {P Q Γ H Cp : R[X]} (hP : P = C c1 * X + X ^ (r - 1) * expand R r Q)
    (hcoset : C cc * Galois.orbProd (mapRingHom φ) d Cp = Q + Γ * H)
    (hdeg : Cp.natDegree < k * g) (ct : S.Ct)
    (hx : φ (S.dec ct ^ r) = S.dec ct ^ r) (hΓ : Γ.eval (S.dec ct ^ r) = 0) :
    S.dec (composedEval S.ops (seqChain r) rec k g d c1 cc Cp.coeff ct).val =
        P.eval (S.dec ct) ∧
      (composedEval S.ops (seqChain r) rec k g d c1 cc Cp.coeff ct).mults =
        (r - 1) + (k - 2) + Nat.clog 2 g + (g - 1) + Galois.orbSteps d + 1 ∧
      (composedEval S.ops (seqChain r) rec k g d c1 cc Cp.coeff ct).auts =
        Galois.orbSteps d := by
  have h := composedEval_encrypted S (seqChain_reaches hr) hrec hk hg hP hcoset hdeg ct hx hΓ
  rwa [seqChain_len] at h

/-- **Algorithm 6 followed by Algorithm 2, on ciphertexts.**  Let `(c, C)` be returned by
    `AlgConstruction.construct` for the padded vanishing polynomial of the folded support
    of `Sup`, under the specification `hfactor` of Phase 4, and let
    `P = c₁X + X^{r−1}Q(X^r)`, `r ≥ 2`.  For every encryption `ct` of a Frobenius-fixed
    `x ∈ Sup` (the point `x = 0` included), ComposedEval outputs a ciphertext that decrypts
    to `P(x)`, with the counts of `composedEval_encrypted`. -/
theorem pipeline_encrypted [DecidableEq R] {c : PowChain} {r dY dU : ℕ} (hr : 2 ≤ r)
    (hc : c.Reaches r (r - 1) dY dU) {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec) {k g : ℕ}
    (hk : 2 ≤ k) (hg : 2 ≤ g) {d : ℕ} {accept : R[X] → Bool} {factor : R[X] → R[X]}
    (hfactor : ∀ F, accept F = true → Galois.orbProd (mapRingHom φ) d (factor F) = F)
    {Sup Z : Finset R} {c₁ : R} {P Q : R[X]} {cands : List Rˣ} {cu : Rˣ} {Cp : R[X]}
    (hP : P = C c₁ * X + X ^ (r - 1) * expand R r Q)
    (hcons : AlgConstruction.construct accept factor
      (AlgConstruction.Gamma (AlgConstruction.folded Sup r) Z) Q cands = some (cu, Cp))
    (hdeg : Cp.natDegree < k * g) (ct : S.Ct) (hx : S.dec ct ∈ Sup)
    (hφx : φ (S.dec ct) = S.dec ct) :
    S.dec (composedEval S.ops c rec k g d c₁ (cu : R) Cp.coeff ct).val = P.eval (S.dec ct) ∧
      (composedEval S.ops c rec k g d c₁ (cu : R) Cp.coeff ct).mults =
        c.len + (k - 2) + Nat.clog 2 g + (g - 1) + Galois.orbSteps d + 1 ∧
      (composedEval S.ops c rec k g d c₁ (cu : R) Cp.coeff ct).auts = Galois.orbSteps d := by
  by_cases hx0 : S.dec ct = 0
  · obtain ⟨hv, -, -⟩ := transfer_composedEval_fields S c rec k g d c₁ (cu : R) Cp.coeff ct
    refine ⟨hv.trans ?_, composedEval_mults _ _ _ _ _ _ _ _ _ _ hg,
      composedEval_auts _ _ _ _ _ _ _ _ _ _⟩
    have hr1 : r - 1 ≠ 0 := by omega
    rw [composedEval_val φ hc hrec hk (by omega), hP]
    simp [hx0, zero_pow hr1]
  · exact composedEval_encrypted S hc hrec hk hg hP
      (AlgConstruction.construct_congruence φ d hfactor hcons) hdeg ct
      (by rw [map_pow, hφx])
      (AlgConstruction.Gamma_eval_eq_zero
        (Finset.mem_union_left _ (AlgConstruction.pow_mem_folded hx hx0 r)))

end SchemeTransfer

end HomEval
