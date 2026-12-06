/-
  HomNormLift.lean

  Lemma "Norm criterion" (Appendix C.2), clause `e > 1`, of

    "Symmetry-Graded Digit Extraction for Faster BGV/BFV Bootstrapping",

  assembled end to end over the Galois ring `R = GR(p^e, d) = W(F_{p^d})/(p^e)`:
  "for `e > 1` and `F` squarefree, the `d` conjugate factors are pairwise coprime and
  Hensel's lemma lifts `C` to `R[Y]`".

  `QuotNormLift.eq_orbProd_of_lift_of_squarefree` proves the lift from a hypothesis
  `hcong`: a `C₀ ∈ R[Y]` with `F ≡ Orb_d(C₀) (mod p)`.  Here that `C₀` is produced from the
  `F_p` criterion, so `hcong` disappears:

  * `resHom`               the reduction `R → R/(p) ≃ F_{p^d}`;
  * `resHom_frob`          it intertwines the Frobenius of `R` with `x ↦ x^p`;
  * `map_orbProd_of_comm`, `map_orbProd_res`
                           reduction commutes with orbit products;
  * `exists_Fp_reduction`  if the coefficients of `F ∈ R[Y]` are Frobenius-invariant, the
                           reduction of `F` is the image of some `F₀ ∈ F_p[Y]`;
  * `lemma10_lift_of_normTest`, `lemma10_lift`, `lemma10_lift_exists`
                           **the `e > 1` clause with no congruence hypothesis**: `F` monic
                           with Frobenius-invariant coefficients, reduction `F₀ ∈ F_p[Y]`
                           squarefree with every irreducible factor of degree divisible by
                           `d`  ⟹  a monic `C ∈ R[Y]`, `d · deg C = deg F`, `F = Orb_d(C)`;
  * `exists_GR_lift`, `exists_irreducible_natDegree`, `exists_accepted`
                           the hypotheses are satisfiable: every monic `F₀ ∈ F_p[Y]` is the
                           reduction of a monic Frobenius-invariant `F ∈ R[Y]`, and there is
                           an irreducible `F₀` of degree `d`;
  * `acceptGR`, `factorGR`, `hfactorGR`, `lemma11_GR_congruence`, `lemma11_GR_support`,
    `pipeline_encrypted_GR`
                           Algorithm 6 over `GR(p^e, d)` (squarefree branch) with the
                           specification of Phase 4 proved, and Algorithm 6 followed by
                           Algorithm 2 on ciphertexts.
-/
import Mathlib
import SymmetryGraded.QuotNormLift
import SymmetryGraded.HomConstruct

open Polynomial UniqueFactorizationMonoid

noncomputable section

namespace HomNormLift

open GaloisRing

variable (p : ℕ) [hp : Fact p.Prime] (e d : ℕ)

/-- The Frobenius of `GR(p^e, d)` as a ring endomorphism. -/
abbrev frobR : GR p e d →+* GR p e d := (GaloisRing.frob p e d : GR p e d →+* GR p e d)

/-- The reduction `GR(p^e, d) → GR(p^e, d)/(p) ≃ F_{p^d}`. -/
abbrev resHom (he : e ≠ 0) : GR p e d →+* GaloisField p d :=
  ((residueEquiv p e d he : GR p e d ⧸ J p e d ≃+* GaloisField p d) :
    GR p e d ⧸ J p e d →+* GaloisField p d).comp (Ideal.Quotient.mk (J p e d))

theorem resHom_surjective (he : e ≠ 0) : Function.Surjective (resHom p e d he) :=
  (residueEquiv p e d he).surjective.comp Ideal.Quotient.mk_surjective

theorem resHom_eq_zero (he : e ≠ 0) {x : GR p e d} (hx : resHom p e d he x = 0) :
    x ∈ J p e d := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (residueEquiv p e d he).injective (by rw [map_zero]; exact hx)

/-- Reduction intertwines the two Frobenius maps. -/
theorem resHom_frob (he : e ≠ 0) (x : GR p e d) :
    resHom p e d he (frobR p e d x) = HomConstruct.frobL p d (resHom p e d he x) := by
  rw [HomConstruct.frobL_apply]
  exact QuotNormLift.residueEquiv_frob p e d he x

theorem resHom_comp_frob (he : e ≠ 0) :
    (resHom p e d he).comp (frobR p e d) = (HomConstruct.frobL p d).comp (resHom p e d he) :=
  RingHom.ext (resHom_frob p e d he)

/-- A ring homomorphism that intertwines two endomorphisms maps orbit products to orbit
    products. -/
theorem map_orbProd_of_comm {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (φ : A →+* A) (ψ : B →+* B) (h : g.comp φ = ψ.comp g) (n : ℕ) (x : A) :
    g (Galois.orbProd φ n x) = Galois.orbProd ψ n (g x) := by
  have hpow : ∀ i : ℕ, ∀ y : A, g ((φ ^ i) y) = (ψ ^ i) (g y) := by
    intro i
    induction i with
    | zero => intro y; rfl
    | succ i ih =>
        intro y
        rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_apply,
          RingHom.comp_apply, ih]
        congr 1
        exact RingHom.congr_fun h y
  unfold Galois.orbProd
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _ => hpow i x)

/-- Reduction commutes with orbit products of polynomials. -/
theorem map_orbProd_res (he : e ≠ 0) (C₀ : (GR p e d)[X]) :
    (Galois.orbProd (mapRingHom (frobR p e d)) d C₀).map (resHom p e d he) =
      Galois.orbProd (mapRingHom (HomConstruct.frobL p d)) d (C₀.map (resHom p e d he)) :=
  map_orbProd_of_comm (mapRingHom (resHom p e d he)) (mapRingHom (frobR p e d))
    (mapRingHom (HomConstruct.frobL p d))
    (by rw [mapRingHom_comp, mapRingHom_comp, resHom_comp_frob]) d C₀

/-- **The reduction of a Frobenius-invariant polynomial is defined over `F_p`.** -/
theorem exists_Fp_reduction (he : e ≠ 0) (F : (GR p e d)[X])
    (hfix : F.map (frobR p e d) = F) :
    ∃ F₀ : (ZMod p)[X],
      F₀.map (algebraMap (ZMod p) (GaloisField p d)) = F.map (resHom p e d he) := by
  have hfixL : (F.map (resHom p e d he)).map (HomConstruct.frobL p d) =
      F.map (resHom p e d he) := by
    rw [Polynomial.map_map, ← resHom_comp_frob, ← Polynomial.map_map, hfix]
  have hl : F.map (resHom p e d he) ∈ lifts (algebraMap (ZMod p) (GaloisField p d)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    apply NormCriterion.mem_range_algebraMap_of_fixed_gen
      (NormCriterion.frob : GaloisField p d ≃ₐ[ZMod p] GaloisField p d) NormCriterion.frob_gen
    have h := congrArg (fun q : (GaloisField p d)[X] => q.coeff n) hfixL
    have h' : HomConstruct.frobL p d ((F.map (resHom p e d he)).coeff n) =
        (F.map (resHom p e d he)).coeff n := by
      rw [← coeff_map]
      exact h
    exact h'
  exact (mem_lifts _).mp hl

/-- **Lemma "Norm criterion", clause `e > 1`, from the `F_p` test.**  Let `F ∈ R[Y]` be
    monic with Frobenius-invariant coefficients, let `F₀ ∈ F_p[Y]` be its reduction, with
    `F` squarefree modulo `p`, and let `F₀` pass `HomConstruct.NormTest`.  Then there is a
    monic `C ∈ R[Y]` with `d · deg C = deg F` and `F = Orb_d(C)` exactly.  The residue
    factor is produced by the `F_p` criterion and lifted through `residueEquiv`. -/
theorem lemma10_lift_of_normTest (he : e ≠ 0) (hd : d ≠ 0) (F : (GR p e d)[X])
    (hF : F.Monic) (hfix : F.map (frobR p e d) = F) (F₀ : (ZMod p)[X])
    (hF₀ : F₀.map (algebraMap (ZMod p) (GaloisField p d)) = F.map (resHom p e d he))
    (hsq : Squarefree (F.map (resHom p e d he))) (ht : HomConstruct.NormTest p d F₀) :
    ∃ Cp : (GR p e d)[X], Cp.Monic ∧ d * Cp.natDegree = F.natDegree ∧
      F = Galois.orbProd (mapRingHom (frobR p e d)) d Cp := by
  have hmon₀ : F₀.Monic :=
    monic_of_injective (algebraMap (ZMod p) (GaloisField p d)).injective
      (by rw [hF₀]; exact hF.map _)
  obtain ⟨Cbar, hCm, hCd, hCF⟩ := HomConstruct.exists_factor_of_normTest p d hd hmon₀ ht
  obtain ⟨C₀, hC₀map, hC₀deg, hC₀mon⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).mpr (map_surjective _ (resHom_surjective p e d he) Cbar)) hCm
  have hmapeq : F.map (resHom p e d he) =
      (Galois.orbProd (mapRingHom (frobR p e d)) d C₀).map (resHom p e d he) := by
    rw [map_orbProd_res, hC₀map, ← hCF, hF₀]
  have hcong : ∀ n, (F - Galois.orbProd (mapRingHom (frobR p e d)) d C₀).coeff n ∈
      J p e d := by
    intro n
    apply resHom_eq_zero p e d he
    rw [coeff_sub, map_sub, ← coeff_map, ← coeff_map, hmapeq, sub_self]
  have h3 : (F₀.map (algebraMap (ZMod p) (GaloisField p d))).natDegree = F₀.natDegree :=
    natDegree_map _
  have hdeg : F.natDegree = d * C₀.natDegree := by
    rw [hC₀deg, hCd, ← h3, hF₀, hF.natDegree_map]
  obtain ⟨Cp, hCpm, hCpdeg, -, hFC⟩ :=
    QuotNormLift.eq_orbProd_of_lift_of_squarefree_residue p e d he F C₀ hF hC₀mon hfix hdeg
      hcong hsq
  exact ⟨Cp, hCpm, by rw [hCpdeg, ← hdeg], hFC⟩

/-- **Lemma "Norm criterion", clause `e > 1`** in the paper's form.  `F ∈ R[Y]` monic with
    Frobenius-invariant coefficients; its reduction `F₀ ∈ F_p[Y]` squarefree with every
    irreducible factor of degree divisible by `d`.  Then `F = Orb_d(C)` for a monic
    `C ∈ R[Y]` of degree `deg F / d`.  No congruence hypothesis. -/
theorem lemma10_lift (he : e ≠ 0) (hd : d ≠ 0) (F : (GR p e d)[X]) (hF : F.Monic)
    (hfix : F.map (frobR p e d) = F) (F₀ : (ZMod p)[X])
    (hF₀ : F₀.map (algebraMap (ZMod p) (GaloisField p d)) = F.map (resHom p e d he))
    (hsq : Squarefree F₀)
    (hcrit : ∀ h : (ZMod p)[X], Irreducible h → h ∣ F₀ → d ∣ h.natDegree) :
    ∃ Cp : (GR p e d)[X], Cp.Monic ∧ d * Cp.natDegree = F.natDegree ∧
      F = Galois.orbProd (mapRingHom (frobR p e d)) d Cp := by
  have hsq' : Squarefree (F.map (resHom p e d he)) := by
    rw [← hF₀]
    exact (PerfectField.separable_iff_squarefree.mpr hsq).map.squarefree
  have ht : HomConstruct.NormTest p d F₀ := fun h hh =>
    Dvd.dvd.mul_right
      (hcrit h (HomConstruct.irreducible_of_mem p hh) (dvd_of_mem_normalizedFactors hh)) _
  exact lemma10_lift_of_normTest p e d he hd F hF hfix F₀ hF₀ hsq' ht

/-- The same in one statement: the reduction of `F` descends to a monic `F₀ ∈ F_p[Y]`,
    and if this `F₀` is squarefree with all irreducible factors of degree divisible by
    `d`, then `F = Orb_d(C)`. -/
theorem lemma10_lift_exists (he : e ≠ 0) (hd : d ≠ 0) (F : (GR p e d)[X]) (hF : F.Monic)
    (hfix : F.map (frobR p e d) = F) :
    ∃ F₀ : (ZMod p)[X], F₀.Monic ∧
      F₀.map (algebraMap (ZMod p) (GaloisField p d)) = F.map (resHom p e d he) ∧
      (Squarefree F₀ → (∀ h : (ZMod p)[X], Irreducible h → h ∣ F₀ → d ∣ h.natDegree) →
        ∃ Cp : (GR p e d)[X], Cp.Monic ∧ d * Cp.natDegree = F.natDegree ∧
          F = Galois.orbProd (mapRingHom (frobR p e d)) d Cp) := by
  obtain ⟨F₀, hF₀⟩ := exists_Fp_reduction p e d he F hfix
  exact ⟨F₀, monic_of_injective (algebraMap (ZMod p) (GaloisField p d)).injective
      (by rw [hF₀]; exact hF.map _), hF₀,
    fun hsq hcrit => lemma10_lift p e d he hd F hF hfix F₀ hF₀ hsq hcrit⟩

/-! ## The hypotheses are satisfiable -/

/-- Every monic `F₀ ∈ F_p[Y]` is the reduction of a monic polynomial of `R[Y]` with
    Frobenius-invariant (integer) coefficients. -/
theorem exists_GR_lift (he : e ≠ 0) (F₀ : (ZMod p)[X]) (hmon : F₀.Monic) :
    ∃ F : (GR p e d)[X], F.Monic ∧ F.map (frobR p e d) = F ∧
      F₀.map (algebraMap (ZMod p) (GaloisField p d)) = F.map (resHom p e d he) := by
  obtain ⟨G, hGmap, -, hGmon⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).mpr (map_surjective (Int.castRingHom (ZMod p))
      (ZMod.intCast_surjective) F₀)) hmon
  refine ⟨G.map (Int.castRingHom (GR p e d)), hGmon.map _, ?_, ?_⟩
  · rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  · rw [← hGmap, Polynomial.map_map, Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _

/-- There is a monic irreducible polynomial of degree `d` over `F_p`. -/
theorem exists_irreducible_natDegree (hd : d ≠ 0) :
    ∃ F₀ : (ZMod p)[X], F₀.Monic ∧ Irreducible F₀ ∧ F₀.natDegree = d := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (ZMod p) (GaloisField p d)
  have hint : IsIntegral (ZMod p) α := IsIntegral.of_finite (ZMod p) α
  refine ⟨minpoly (ZMod p) α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
    GaloisField.finrank p hd]

/-- The hypotheses of `lemma10_lift` are satisfiable for every `p`, `e ≥ 1`, `d ≥ 1`:
    there are `F` and `F₀` meeting all of them. -/
theorem exists_accepted (he : e ≠ 0) (hd : d ≠ 0) :
    ∃ (F : (GR p e d)[X]) (F₀ : (ZMod p)[X]), F.Monic ∧ F.map (frobR p e d) = F ∧
      F₀.map (algebraMap (ZMod p) (GaloisField p d)) = F.map (resHom p e d he) ∧
      Squarefree F₀ ∧ (∀ h : (ZMod p)[X], Irreducible h → h ∣ F₀ → d ∣ h.natDegree) ∧
      F.natDegree = d := by
  obtain ⟨F₀, hmon, hirr, hdeg⟩ := exists_irreducible_natDegree p d hd
  obtain ⟨F, hF, hfix, hF₀⟩ := exists_GR_lift p e d he F₀ hmon
  have h3 : (F₀.map (algebraMap (ZMod p) (GaloisField p d))).natDegree = F₀.natDegree :=
    natDegree_map _
  refine ⟨F, F₀, hF, hfix, hF₀, hirr.squarefree, ?_, ?_⟩
  · intro h hh hdvd
    rcases hirr.dvd_iff.mp hdvd with hu | hassoc
    · exact absurd hu hh.not_isUnit
    · rw [← natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc), hdeg]
  · rw [← hF.natDegree_map (resHom p e d he), ← hF₀, h3, hdeg]

/-! ## Algorithm 6 over `GR(p^e, d)` (squarefree branch) -/

open scoped Classical in
/-- Phase 3 over `GR(p^e, d)`: `F` is monic with Frobenius-invariant coefficients and its
    reduction `F₀ ∈ F_p[Y]` is squarefree with every irreducible factor of degree
    divisible by `d`. -/
def acceptGR (he : e ≠ 0) (F : (GR p e d)[X]) : Bool :=
  decide (F.Monic ∧ F.map (frobR p e d) = F ∧ ∃ F₀ : (ZMod p)[X],
    F₀.map (algebraMap (ZMod p) (GaloisField p d)) = F.map (resHom p e d he) ∧
    Squarefree F₀ ∧ ∀ h : (ZMod p)[X], Irreducible h → h ∣ F₀ → d ∣ h.natDegree)

open scoped Classical in
/-- Phase 4 over `GR(p^e, d)`: a monic `C` with `Orb_d(C) = F` if there is one (chosen;
    no factoring or Hensel algorithm is modelled). -/
def factorGR (F : (GR p e d)[X]) : (GR p e d)[X] :=
  if h : ∃ Cp : (GR p e d)[X], Cp.Monic ∧
      Galois.orbProd (mapRingHom (frobR p e d)) d Cp = F then Classical.choose h else 1

open scoped Classical in
theorem acceptGR_eq_true_iff (he : e ≠ 0) (F : (GR p e d)[X]) :
    acceptGR p e d he F = true ↔
      (F.Monic ∧ F.map (frobR p e d) = F ∧ ∃ F₀ : (ZMod p)[X],
        F₀.map (algebraMap (ZMod p) (GaloisField p d)) = F.map (resHom p e d he) ∧
        Squarefree F₀ ∧ ∀ h : (ZMod p)[X], Irreducible h → h ∣ F₀ → d ∣ h.natDegree) := by
  unfold acceptGR
  exact decide_eq_true_iff

/-- The specification of Phase 4 over `GR(p^e, d)`, proved. -/
theorem hfactorGR (he : e ≠ 0) (hd : d ≠ 0) :
    ∀ F, acceptGR p e d he F = true →
      Galois.orbProd (mapRingHom (frobR p e d)) d (factorGR p e d F) = F := by
  intro F h
  obtain ⟨hF, hfix, F₀, hF₀, hsq, hcrit⟩ := (acceptGR_eq_true_iff p e d he F).mp h
  obtain ⟨Cp, hCm, -, hFC⟩ := lemma10_lift p e d he hd F hF hfix F₀ hF₀ hsq hcrit
  have hex : ∃ Cp : (GR p e d)[X], Cp.Monic ∧
      Galois.orbProd (mapRingHom (frobR p e d)) d Cp = F := ⟨Cp, hCm, hFC.symm⟩
  unfold factorGR
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).2

/-- The test over `GR(p^e, d)` is not identically `false`. -/
theorem exists_acceptGR (he : e ≠ 0) (hd : d ≠ 0) :
    ∃ F : (GR p e d)[X], acceptGR p e d he F = true := by
  obtain ⟨F, F₀, hF, hfix, hF₀, hsq, hcrit, -⟩ := exists_accepted p e d he hd
  exact ⟨F, (acceptGR_eq_true_iff p e d he F).mpr ⟨hF, hfix, F₀, hF₀, hsq, hcrit⟩⟩

/-- **Lemma "Correctness of Algorithm 6" over `GR(p^e, d)`, first clause**: on return,
    `c·Orb_d(C) = Q + Γ·c`. -/
theorem lemma11_GR_congruence (he : e ≠ 0) (hd : d ≠ 0) {Γ Q : (GR p e d)[X]}
    {cands : List (GR p e d)ˣ} {c : (GR p e d)ˣ} {Cp : (GR p e d)[X]}
    (h : AlgConstruction.construct (acceptGR p e d he) (factorGR p e d) Γ Q cands =
      some (c, Cp)) :
    C (c : GR p e d) * Galois.orbProd (mapRingHom (frobR p e d)) d Cp =
      Q + Γ * C (c : GR p e d) :=
  AlgConstruction.construct_congruence (frobR p e d) d (hfactorGR p e d he hd) h

/-- **Lemma "Correctness of Algorithm 6" over `GR(p^e, d)`, on the support**: for every
    Frobenius-fixed `x ∈ S`, `x ≠ 0`, `Q(x^r) = c·∏_{i<d} Frobⁱ(C(x^r))`. -/
theorem lemma11_GR_support [DecidableEq (GR p e d)] (he : e ≠ 0) (hd : d ≠ 0) (r : ℕ)
    {S Z : Finset (GR p e d)} {Q : (GR p e d)[X]} {cands : List (GR p e d)ˣ}
    {c : (GR p e d)ˣ} {Cp : (GR p e d)[X]}
    (h : AlgConstruction.construct (acceptGR p e d he) (factorGR p e d)
      (AlgConstruction.Gamma (AlgConstruction.folded S r) Z) Q cands = some (c, Cp))
    {x : GR p e d} (hx : x ∈ S) (hx0 : x ≠ 0) (hφx : frobR p e d x = x) :
    Q.eval (x ^ r) = (c : GR p e d) * Galois.orbProd (frobR p e d) d (Cp.eval (x ^ r)) :=
  AlgConstruction.construct_correct_support (frobR p e d) d r (hfactorGR p e d he hd) h hx
    hx0 hφx

open CountedEval in
/-- **Algorithm 6 followed by Algorithm 2 on ciphertexts over `GR(p^e, d)`**, with no
    hypothesis on Phase 4: for every ciphertext `ct` of a `HomEval.Scheme` over
    `(GR(p^e, d), Frob)` that decrypts to a Frobenius-fixed point of the support,
    ComposedEval outputs a ciphertext that decrypts to `P(dec ct)`. -/
theorem pipeline_encrypted_GR [DecidableEq (GR p e d)] (he : e ≠ 0) (hd : d ≠ 0)
    (S : HomEval.Scheme (GR p e d) (frobR p e d)) {c : PowChain} {r dY dU : ℕ}
    (hr : 2 ≤ r) (hc : c.Reaches r (r - 1) dY dU) {rec : ℕ → ℕ × ℕ} (hrec : ValidRec rec)
    {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ≤ g) {Sup Z : Finset (GR p e d)}
    {c₁ : GR p e d} {P Q : (GR p e d)[X]}
    {cands : List (GR p e d)ˣ} {cu : (GR p e d)ˣ} {Cp : (GR p e d)[X]}
    (hP : P = C c₁ * X + X ^ (r - 1) * expand (GR p e d) r Q)
    (hcons : AlgConstruction.construct (acceptGR p e d he) (factorGR p e d)
      (AlgConstruction.Gamma (AlgConstruction.folded Sup r) Z) Q cands = some (cu, Cp))
    (hdeg : Cp.natDegree < k * g) (ct : S.Ct) (hx : S.dec ct ∈ Sup)
    (hφx : frobR p e d (S.dec ct) = S.dec ct) :
    S.dec (composedEval S.ops c rec k g d c₁ (cu : GR p e d) Cp.coeff ct).val =
        P.eval (S.dec ct) ∧
      (composedEval S.ops c rec k g d c₁ (cu : GR p e d) Cp.coeff ct).mults =
        c.len + (k - 2) + Nat.clog 2 g + (g - 1) + Galois.orbSteps d + 1 ∧
      (composedEval S.ops c rec k g d c₁ (cu : GR p e d) Cp.coeff ct).auts =
        Galois.orbSteps d :=
  HomEval.pipeline_encrypted S hr hc hrec hk hg (hfactorGR p e d he hd) hP hcons hdeg ct hx
    hφx

end HomNormLift

end
