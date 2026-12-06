/-
  HomConstruct.lean

  Lemma "Correctness of Algorithm 6" (Appendix C.2) of

    "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping",

  with Phase 3 (the acceptance test) and Phase 4 (the factoring step) instantiated by the
  norm criterion, so that no hypothesis on Phase 4 remains.

  `AlgConstruction.construct accept factor Γ Q cands` takes the test `accept` and the
  routine `factor` as parameters, and `AlgConstruction.construct_congruence` assumes
  `hfactor : accept F = true → Orb_d(factor F) = F`.  Here both are defined and `hfactor`
  is proved.

  Types.  The construction runs in `L[Y]` with `L = F_{p^d} = GaloisField p d` and
  `φ = frobL p d` the Frobenius `x ↦ x^p` of `L` (the base change: a polynomial of
  `F_p[Y]` is represented by its image in `L[Y]`).

  * `NormTest p d F₀`     the criterion of Lemma "Norm criterion" on `F₀ ∈ F_p[Y]`: every
                          irreducible factor `h` of `F₀`, of multiplicity `μ`, satisfies
                          `d ∣ deg h · μ`  (`h` ranges over `normalizedFactors F₀`, `μ` is
                          its count);
  * `eq_prod_pow_count`   `F₀ = ∏ h^{μ_h}` for monic `F₀`;
  * `normTest_iff`        for monic `F₀`: `NormTest` holds iff `F₀ = Orb_d(C)` for some
                          `C ≠ 0` over `L` (the test is exact);
  * `exists_factor_of_normTest`
                          under the test, a monic `C` with `d · deg C = deg F₀` and
                          `F₀ = Orb_d(C)`;
  * `accept p d F`        the Boolean test on `F ∈ L[Y]`: `F` is the image of a monic
                          `F₀ ∈ F_p[Y]` that passes `NormTest` (decided classically);
  * `factor p d F`        a monic `C` with `Orb_d(C) = F` when one exists (chosen by
                          `Classical.choose`: the routine is specified, not computed);
  * `hfactor`             **`accept F = true → Orb_d(factor F) = F`**;
  * `accept_iff`, `accept_X_pow`
                          the test accepts exactly the monic norm forms defined over
                          `F_p`; it accepts `Y^d` (so it is not identically `false`);
  * `lemma11_congruence`, `lemma11_root`, `lemma11_support`, `lemma11_support_Fp`
                          **Lemma "Correctness of Algorithm 6"** with no hypothesis on
                          Phase 4;
  * `pipeline_encrypted_Fpd`
                          Algorithm 6 followed by Algorithm 2 on ciphertexts of any
                          `HomEval.Scheme` over `(L, frobL)`.

  Correction to the paper's statement.  The lemma says "for every `x ∈ S_A`".  The folded
  support is `{x^r : x ∈ S_A, x ≠ 0}`, so `Γ(0)` need not vanish and the identity
  `Q(x^r) = c·∏ Frobⁱ(C(x^r))` is proved for `x ≠ 0` (`lemma11_support`), and for every
  Frobenius-fixed root of `Γ` (`lemma11_root`), which covers `0` when `0` is a pad point.
-/
import Mathlib
import SymmetryGraded.NormCriterion
import SymmetryGraded.AlgConstruction
import SymmetryGraded.HomScheme

open Polynomial UniqueFactorizationMonoid

noncomputable section

namespace HomConstruct

open NormCriterion

variable (p : ℕ) [Fact p.Prime] (d : ℕ)

/-- The Frobenius `x ↦ x^p` of `F_{p^d}` as a ring endomorphism. -/
abbrev frobL : GaloisField p d →+* GaloisField p d :=
  toHom (frob : GaloisField p d ≃ₐ[ZMod p] GaloisField p d)

theorem frobL_apply (x : GaloisField p d) : frobL p d x = x ^ p := by
  show (frob : GaloisField p d ≃ₐ[ZMod p] GaloisField p d) x = x ^ p
  rw [frob_apply, ZMod.card]

/-- Elements of the prime field are Frobenius-fixed. -/
theorem frobL_algebraMap (x : ZMod p) :
    frobL p d (algebraMap (ZMod p) (GaloisField p d) x) =
      algebraMap (ZMod p) (GaloisField p d) x :=
  (frob : GaloisField p d ≃ₐ[ZMod p] GaloisField p d).commutes x

/-! ## 1. The criterion on `F_p[Y]` -/

open scoped Classical in
/-- **The test of Lemma "Norm criterion".**  Every irreducible factor `h` of `F₀`, of
    multiplicity `μ_h`, satisfies `d ∣ deg h · μ_h`. -/
def NormTest (F₀ : (ZMod p)[X]) : Prop :=
  ∀ h ∈ normalizedFactors F₀, d ∣ h.natDegree * (normalizedFactors F₀).count h

open scoped Classical in
/-- A monic polynomial is the product of its irreducible factors with multiplicities. -/
theorem eq_prod_pow_count {F₀ : (ZMod p)[X]} (hmon : F₀.Monic) :
    ∏ h ∈ (normalizedFactors F₀).toFinset, h ^ (normalizedFactors F₀).count h = F₀ := by
  rw [← Finset.prod_multiset_count, prod_normalizedFactors_eq hmon.ne_zero,
    hmon.normalize_eq_self]

theorem irreducible_of_mem {F₀ h : (ZMod p)[X]} (hh : h ∈ normalizedFactors F₀) :
    Irreducible h := irreducible_of_normalized_factor h hh

theorem monic_of_mem {F₀ h : (ZMod p)[X]} (hh : h ∈ normalizedFactors F₀) : h.Monic := by
  rw [← normalize_normalized_factor h hh]
  exact monic_normalize (irreducible_of_mem p hh).ne_zero

open scoped Classical in
/-- **The test is exact.**  For monic `F₀ ∈ F_p[Y]`, `NormTest` holds iff `F₀` is a norm
    form `Orb_d(C)` over `F_{p^d}`. -/
theorem normTest_iff (hd : d ≠ 0) {F₀ : (ZMod p)[X]} (hmon : F₀.Monic) :
    NormTest p d F₀ ↔
      ∃ Cp : (GaloisField p d)[X], Cp ≠ 0 ∧
        F₀.map (algebraMap (ZMod p) (GaloisField p d)) =
          Galois.orbProd (mapRingHom (frobL p d)) d Cp := by
  have key : (∃ Cp : (GaloisField p d)[X], Cp ≠ 0 ∧
        (∏ h ∈ (normalizedFactors F₀).toFinset, h ^ (normalizedFactors F₀).count h).map
            (algebraMap (ZMod p) (GaloisField p d)) =
          Galois.orbProd (mapRingHom (frobL p d)) d Cp) ↔
      ∀ h ∈ (normalizedFactors F₀).toFinset,
        d ∣ h.natDegree * (normalizedFactors F₀).count h :=
    normForm_iff_galoisField p d hd (normalizedFactors F₀).toFinset (fun h => h)
      (fun h => (normalizedFactors F₀).count h)
      (fun h hh => irreducible_of_mem p (Multiset.mem_toFinset.mp hh))
      (fun h hh => monic_of_mem p (Multiset.mem_toFinset.mp hh))
      (fun _ _ _ _ hij => hij)
  rw [eq_prod_pow_count p hmon] at key
  rw [key]
  unfold NormTest
  simp only [Multiset.mem_toFinset]

open scoped Classical in
/-- Under the test, `F₀ = Orb_d(C)` for a monic `C ∈ F_{p^d}[Y]` with
    `d · deg C = deg F₀`. -/
theorem exists_factor_of_normTest (hd : d ≠ 0) {F₀ : (ZMod p)[X]} (hmon : F₀.Monic)
    (ht : NormTest p d F₀) :
    ∃ Cp : (GaloisField p d)[X], Cp.Monic ∧ d * Cp.natDegree = F₀.natDegree ∧
      F₀.map (algebraMap (ZMod p) (GaloisField p d)) =
        Galois.orbProd (mapRingHom (frobL p d)) d Cp := by
  obtain ⟨Cp, hCm, -, hF⟩ := normForm_of_dvd_galoisField p d hd
    (normalizedFactors F₀).toFinset (fun h => h) (fun h => (normalizedFactors F₀).count h)
    (fun h hh => irreducible_of_mem p (Multiset.mem_toFinset.mp hh))
    (fun h hh => monic_of_mem p (Multiset.mem_toFinset.mp hh))
    (fun h hh => ht h (Multiset.mem_toFinset.mp hh))
  have hF' : (∏ h ∈ (normalizedFactors F₀).toFinset,
        h ^ (normalizedFactors F₀).count h).map (algebraMap (ZMod p) (GaloisField p d)) =
      Galois.orbProd (mapRingHom (frobL p d)) d Cp := hF
  rw [eq_prod_pow_count p hmon] at hF'
  refine ⟨Cp, hCm, ?_, hF'⟩
  have h1 := natDegree_orbProd_of_monic
    (frob : GaloisField p d ≃ₐ[ZMod p] GaloisField p d) d hCm
  rw [← h1, ← hF', natDegree_map]

/-! ## 2. Phases 3 and 4 of Algorithm 6 -/

open scoped Classical in
/-- **Phase 3, the acceptance test** on `F ∈ F_{p^d}[Y]`: `F` is the image of a monic
    `F₀ ∈ F_p[Y]` that satisfies the norm criterion. -/
def accept (F : (GaloisField p d)[X]) : Bool :=
  decide (∃ F₀ : (ZMod p)[X], F₀.Monic ∧
    F₀.map (algebraMap (ZMod p) (GaloisField p d)) = F ∧ NormTest p d F₀)

open scoped Classical in
/-- **Phase 4, the factoring step**: a monic `C` with `Orb_d(C) = F` if there is one
    (and `1` otherwise).  The factor is specified by its property and obtained by choice;
    no factoring algorithm is modelled. -/
def factor (F : (GaloisField p d)[X]) : (GaloisField p d)[X] :=
  if h : ∃ Cp : (GaloisField p d)[X], Cp.Monic ∧
      Galois.orbProd (mapRingHom (frobL p d)) d Cp = F then Classical.choose h else 1

theorem accept_eq_true_iff (F : (GaloisField p d)[X]) :
    accept p d F = true ↔ ∃ F₀ : (ZMod p)[X], F₀.Monic ∧
      F₀.map (algebraMap (ZMod p) (GaloisField p d)) = F ∧ NormTest p d F₀ := by
  unfold accept
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- An accepted `F` is the orbit product of a monic polynomial. -/
theorem exists_of_accept (hd : d ≠ 0) {F : (GaloisField p d)[X]} (h : accept p d F = true) :
    ∃ Cp : (GaloisField p d)[X], Cp.Monic ∧
      Galois.orbProd (mapRingHom (frobL p d)) d Cp = F := by
  obtain ⟨F₀, hmon, hmap, ht⟩ := (accept_eq_true_iff p d F).mp h
  obtain ⟨Cp, hCm, -, hF⟩ := exists_factor_of_normTest p d hd hmon ht
  exact ⟨Cp, hCm, by rw [← hF, hmap]⟩

/-- **The specification of Phase 4, proved**: an accepted `F` is the orbit product of its
    returned factor.  This is the hypothesis `hfactor` of
    `AlgConstruction.construct_congruence`. -/
theorem hfactor (hd : d ≠ 0) :
    ∀ F, accept p d F = true →
      Galois.orbProd (mapRingHom (frobL p d)) d (factor p d F) = F := by
  intro F h
  have hex := exists_of_accept p d hd h
  unfold factor
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).2

/-- The returned factor of an accepted `F` is monic of degree `deg F / d`. -/
theorem factor_spec (hd : d ≠ 0) {F : (GaloisField p d)[X]} (h : accept p d F = true) :
    (factor p d F).Monic ∧ d * (factor p d F).natDegree = F.natDegree := by
  have hex := exists_of_accept p d hd h
  have hm : (factor p d F).Monic := by
    unfold factor
    rw [dif_pos hex]
    exact (Classical.choose_spec hex).1
  refine ⟨hm, ?_⟩
  have h1 := natDegree_orbProd_of_monic
    (frob : GaloisField p d ≃ₐ[ZMod p] GaloisField p d) d hm
  have h2 := hfactor p d hd F h
  rw [← h1]
  exact congrArg natDegree h2

/-- **The test accepts exactly the monic norm forms defined over `F_p`.** -/
theorem accept_iff (hd : d ≠ 0) (F : (GaloisField p d)[X]) :
    accept p d F = true ↔ ∃ F₀ : (ZMod p)[X], F₀.Monic ∧
      F₀.map (algebraMap (ZMod p) (GaloisField p d)) = F ∧
      ∃ Cp : (GaloisField p d)[X], Cp ≠ 0 ∧
        F = Galois.orbProd (mapRingHom (frobL p d)) d Cp := by
  rw [accept_eq_true_iff]
  constructor
  · rintro ⟨F₀, hmon, hmap, ht⟩
    obtain ⟨Cp, hC, hF⟩ := (normTest_iff p d hd hmon).mp ht
    exact ⟨F₀, hmon, hmap, Cp, hC, by rw [← hmap, hF]⟩
  · rintro ⟨F₀, hmon, hmap, Cp, hC, hF⟩
    exact ⟨F₀, hmon, hmap, (normTest_iff p d hd hmon).mpr ⟨Cp, hC, by rw [hmap, hF]⟩⟩

/-- The test is not identically `false`: it accepts `Y^d = Orb_d(Y)`. -/
theorem accept_X_pow (hd : d ≠ 0) : accept p d (X ^ d : (GaloisField p d)[X]) = true := by
  rw [accept_iff p d hd]
  refine ⟨X ^ d, monic_X_pow d, by simp, X, X_ne_zero, ?_⟩
  unfold Galois.orbProd
  have h : ∀ i ∈ Finset.range d,
      ((mapRingHom (frobL p d)) ^ i) (X : (GaloisField p d)[X]) = X := by
    intro i _
    rw [Galois.mapRingHom_pow, coe_mapRingHom, map_X]
  rw [Finset.prod_congr rfl h, Finset.prod_const, Finset.card_range]

/-! ## 3. Lemma "Correctness of Algorithm 6", no hypothesis on Phase 4 -/

/-- **Lemma "Correctness of Algorithm 6", first clause.**  With the norm-criterion test
    and the factoring step of this file: on return, `c·Orb_d(C) = Q + Γ·c`, that is
    `c·Orb_d(C) ≡ Q (mod Γ)`. -/
theorem lemma11_congruence (hd : d ≠ 0) {Γ Q : (GaloisField p d)[X]}
    {cands : List (GaloisField p d)ˣ} {c : (GaloisField p d)ˣ} {Cp : (GaloisField p d)[X]}
    (h : AlgConstruction.construct (accept p d) (factor p d) Γ Q cands = some (c, Cp)) :
    C (c : GaloisField p d) * Galois.orbProd (mapRingHom (frobL p d)) d Cp =
      Q + Γ * C (c : GaloisField p d) :=
  AlgConstruction.construct_congruence (frobL p d) d (hfactor p d hd) h

/-- What is returned: `c` is a candidate, `Γ + c⁻¹Q` passes the norm criterion, and `C` is
    monic of degree `deg(Γ + c⁻¹Q)/d` with `Orb_d(C) = Γ + c⁻¹Q`. -/
theorem lemma11_return (hd : d ≠ 0) {Γ Q : (GaloisField p d)[X]}
    {cands : List (GaloisField p d)ˣ} {c : (GaloisField p d)ˣ} {Cp : (GaloisField p d)[X]}
    (h : AlgConstruction.construct (accept p d) (factor p d) Γ Q cands = some (c, Cp)) :
    c ∈ cands ∧ accept p d (AlgConstruction.cosetMember Γ Q c) = true ∧ Cp.Monic ∧
      d * Cp.natDegree = (AlgConstruction.cosetMember Γ Q c).natDegree ∧
      Galois.orbProd (mapRingHom (frobL p d)) d Cp = AlgConstruction.cosetMember Γ Q c := by
  obtain ⟨hc, hacc, rfl⟩ := AlgConstruction.construct_spec h
  exact ⟨hc, hacc, (factor_spec p d hd hacc).1, (factor_spec p d hd hacc).2,
    hfactor p d hd _ hacc⟩

/-- **Lemma "Correctness of Algorithm 6", second clause**, at every Frobenius-fixed root
    `y` of `Γ`: `Q(y) = c·∏_{i<d} Frobⁱ(C(y))`. -/
theorem lemma11_root (hd : d ≠ 0) {Γ Q : (GaloisField p d)[X]}
    {cands : List (GaloisField p d)ˣ} {c : (GaloisField p d)ˣ} {Cp : (GaloisField p d)[X]}
    (h : AlgConstruction.construct (accept p d) (factor p d) Γ Q cands = some (c, Cp))
    {y : GaloisField p d} (hy : frobL p d y = y) (hΓ : Γ.eval y = 0) :
    Q.eval y = (c : GaloisField p d) * Galois.orbProd (frobL p d) d (Cp.eval y) :=
  AlgConstruction.construct_correct (frobL p d) d (hfactor p d hd) h hy hΓ

/-- **Lemma "Correctness of Algorithm 6" on the support.**  With `Γ` the padded vanishing
    polynomial of the folded support of `S`: for every Frobenius-fixed `x ∈ S`, `x ≠ 0`,
    `Q(x^r) = c·∏_{i<d} Frobⁱ(C(x^r))`. -/
theorem lemma11_support [DecidableEq (GaloisField p d)] (hd : d ≠ 0) (r : ℕ)
    {S Z : Finset (GaloisField p d)} {Q : (GaloisField p d)[X]}
    {cands : List (GaloisField p d)ˣ} {c : (GaloisField p d)ˣ} {Cp : (GaloisField p d)[X]}
    (h : AlgConstruction.construct (accept p d) (factor p d)
      (AlgConstruction.Gamma (AlgConstruction.folded S r) Z) Q cands = some (c, Cp))
    {x : GaloisField p d} (hx : x ∈ S) (hx0 : x ≠ 0) (hφx : frobL p d x = x) :
    Q.eval (x ^ r) = (c : GaloisField p d) * Galois.orbProd (frobL p d) d (Cp.eval (x ^ r)) :=
  AlgConstruction.construct_correct_support (frobL p d) d r (hfactor p d hd) h hx hx0 hφx

/-- The same for a support given in `F_p`: for every `x₀ ∈ F_p`, `x₀ ≠ 0`, whose image
    lies in `S`.  No Frobenius hypothesis remains. -/
theorem lemma11_support_Fp [DecidableEq (GaloisField p d)] (hd : d ≠ 0) (r : ℕ)
    {S Z : Finset (GaloisField p d)} {Q : (GaloisField p d)[X]}
    {cands : List (GaloisField p d)ˣ} {c : (GaloisField p d)ˣ} {Cp : (GaloisField p d)[X]}
    (h : AlgConstruction.construct (accept p d) (factor p d)
      (AlgConstruction.Gamma (AlgConstruction.folded S r) Z) Q cands = some (c, Cp))
    {x₀ : ZMod p} (hx : algebraMap (ZMod p) (GaloisField p d) x₀ ∈ S) (hx0 : x₀ ≠ 0) :
    Q.eval (algebraMap (ZMod p) (GaloisField p d) x₀ ^ r) =
      (c : GaloisField p d) *
        Galois.orbProd (frobL p d) d
          (Cp.eval (algebraMap (ZMod p) (GaloisField p d) x₀ ^ r)) :=
  lemma11_support p d hd r h hx
    (fun h0 => hx0 ((algebraMap (ZMod p) (GaloisField p d)).injective
      (by rw [h0, map_zero])))
    (frobL_algebraMap p d x₀)

/-! ## 4. Algorithm 6 followed by Algorithm 2, on ciphertexts -/

open CountedEval in
/-- **Algorithm 6 followed by Algorithm 2 on ciphertexts, over `F_{p^d}`, with no
    hypothesis on Phase 4.**  Let `S` be a `HomEval.Scheme` over `(F_{p^d}, Frob)`, let
    `(c, C)` be returned by the construction with the norm-criterion test, and
    `P = c₁X + X^{r−1}Q(X^r)`, `r ≥ 2`.  For every ciphertext `ct` that decrypts to a
    Frobenius-fixed point of the support (the point `0` included), ComposedEval outputs a
    ciphertext that decrypts to `P(dec ct)`, with
    `|𝒞| + (k−2) + ⌈log₂ g⌉ + (g−1) + ℓ_d + 1` products and `ℓ_d` automorphisms. -/
theorem pipeline_encrypted_Fpd [DecidableEq (GaloisField p d)] (hd : d ≠ 0)
    (S : HomEval.Scheme (GaloisField p d) (frobL p d)) {c : PowChain} {r dY dU : ℕ}
    (hr : 2 ≤ r) (hc : c.Reaches r (r - 1) dY dU) {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec)
    {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g) {Sup Z : Finset (GaloisField p d)}
    {c₁ : GaloisField p d} {P Q : (GaloisField p d)[X]}
    {cands : List (GaloisField p d)ˣ} {cu : (GaloisField p d)ˣ} {Cp : (GaloisField p d)[X]}
    (hP : P = C c₁ * X + X ^ (r - 1) * expand (GaloisField p d) r Q)
    (hcons : AlgConstruction.construct (accept p d) (factor p d)
      (AlgConstruction.Gamma (AlgConstruction.folded Sup r) Z) Q cands = some (cu, Cp))
    (hdeg : Cp.natDegree < k * g) (ct : S.Ct) (hx : S.dec ct ∈ Sup)
    (hφx : frobL p d (S.dec ct) = S.dec ct) :
    S.dec (composedEval S.ops c rec k g d c₁ (cu : GaloisField p d) Cp.coeff ct).val =
        P.eval (S.dec ct) ∧
      (composedEval S.ops c rec k g d c₁ (cu : GaloisField p d) Cp.coeff ct).mults =
        c.len + (k - 2) + Nat.clog 2 g + (g - 1) + Galois.orbSteps d + 1 ∧
      (composedEval S.ops c rec k g d c₁ (cu : GaloisField p d) Cp.coeff ct).auts =
        Galois.orbSteps d :=
  HomEval.pipeline_encrypted S hr hc hrec hk hg (hfactor p d hd) hP hcons hdeg ct hx hφx

end HomConstruct

end
