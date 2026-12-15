/- Reading edition
Extends derivations and valuation subrings to the algebraic closure, and shows
algebraic-of-size is invariant under field embeddings. It also proves that transcendence
bases and generated subfields pass to the algebraic closure.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds.HasBoundedGaussianWitness
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.EffectiveHeights

variable {K : Type} [Field K] [CharZero K]

theorem exists_derivation_extension_algClosure (D : Derivation ℚ K K) :
    ∃ D' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K),
      ∀ a : K, D' (algebraMap K _ a) = algebraMap K _ (D a) := by
  have : Algebra.FormallyEtale K (AlgebraicClosure K) :=
    Algebra.FormallyEtale.of_isSeparable K (AlgebraicClosure K)
  let f : Ω[K⁄ℚ] →ₗ[K] AlgebraicClosure K :=
    (Algebra.linearMap K (AlgebraicClosure K)).comp D.liftKaehlerDifferential
  let g : Ω[AlgebraicClosure K⁄ℚ] →ₗ[AlgebraicClosure K] AlgebraicClosure K :=
    (f.liftBaseChange (AlgebraicClosure K)).comp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ K (AlgebraicClosure K)).symm.toLinearMap
  refine ⟨g.compDer (KaehlerDifferential.D ℚ (AlgebraicClosure K)), fun a => ?_⟩
  change g (KaehlerDifferential.D ℚ (AlgebraicClosure K) (algebraMap K _ a)) = _
  simp only [g, f, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul,
    one_smul, Algebra.linearMap_apply, Derivation.liftKaehlerDifferential_comp_D]

omit [CharZero K] in
theorem exists_extension_valuationSubring (O : ValuationSubring K) :
    ∃ O' : ValuationSubring (AlgebraicClosure K), ∀ a : K, algebraMap K _ a ∈ O' ↔ a ∈ O := by
  set f := algebraMap K (AlgebraicClosure K)
  obtain ⟨O', hOAux⟩ := (O.toLocalSubring.map f).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hOAux
  refine ⟨O', fun a => ⟨fun ha => ?_, fun ha => hle (Subring.mem_map.2 ⟨a, ha, rfl⟩)⟩⟩
  by_contra ha₀
  have hNonzero : a ≠ 0 := by
    rintro rfl
    exact ha₀ O.zero_mem
  have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left ha₀
  let y : (O.toLocalSubring.map f).toSubring := ⟨f a⁻¹, Subring.mem_map.2 ⟨a⁻¹, hinv, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle y) := by
    refine IsUnit.of_mul_eq_one ⟨f a, ha⟩ (Subtype.ext ?_)
    show f a⁻¹ * f a = 1
    rw [← map_mul, inv_mul_cancel₀ hNonzero, map_one]
  obtain ⟨w, hw⟩ := (IsUnit.of_map (Subring.inclusion hle) y hu).exists_right_inv
  have h₁ : f a⁻¹ * (w : AlgebraicClosure K) = 1 := congrArg Subtype.val hw
  have h₂ : (w : AlgebraicClosure K) = f a := by
    rw [eq_inv_of_mul_eq_one_right h₁, map_inv₀, inv_inv]
  obtain ⟨b, hb, hba⟩ := Subring.mem_map.1 w.2
  rw [h₂] at hba
  exact ha₀ (f.injective hba ▸ hb)

omit [CharZero K] in
theorem valuation_algebraMap_eq_one6 {O : ValuationSubring K} {O' : ValuationSubring (AlgebraicClosure K)}
    (hO : ∀ a : K, algebraMap K _ a ∈ O' ↔ a ∈ O) {a : K} (ha : O.valuation a = 1) :
    O'.valuation (algebraMap K _ a) = 1 := by
  have ha₀ : a ≠ 0 := by
    rintro rfl
    simp at ha
  have h₁ : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
  have h₂ : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, ha, inv_one])
  have hNonzero : algebraMap K (AlgebraicClosure K) a ≠ 0 := (map_ne_zero _).2 ha₀
  refine le_antisymm ((O'.valuation_le_one_iff _).2 ((hO a).2 h₁)) ?_
  rw [Valuation.one_le_val_iff _ hNonzero, ← map_inv₀]
  exact (O'.valuation_le_one_iff _).2 ((hO _).2 h₂)

omit [CharZero K] in
theorem algOfSize_algebraMap_iff {L : Type} [Field L] [Algebra K L] {τ : Type} (g : ℕ) (y : τ → K) (a : K) :
    AlgOfSize2 g (algebraMap K L ∘ y) (algebraMap K L a) ↔ AlgOfSize2 g y a := by
  have key : (fun o : Option τ => o.elim (algebraMap K L a) (algebraMap K L ∘ y)) =
      algebraMap K L ∘ fun o : Option τ => o.elim a y := by
    funext o
    cases o <;> rfl
  simp only [AlgOfSize2, Exceptional2, key]
  refine exists_congr fun H => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [MvPolynomial.aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap K L).injective]

theorem isAlgebraic_of_algOfSize7 {τ : Type} {g : ℕ} {y : τ → K} {a : K} (hy : AlgebraicIndependent ℚ y)
    (h : AlgOfSize2 g y a) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, hH, -, hHLocal⟩ := h
  have hOneLe : ¬ AlgebraicIndependent ℚ fun o : Option τ => o.elim a y := by
    intro hind
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine (algebraicIndependent_iff.1 hind) _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact hHLocal
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hna
  exact hOneLe ((hy.option_iff_transcendental a).2 hna)

theorem transcendenceBasis_algClosure {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (h : PairBounded2 g P T) : IsTranscendenceBasis ℚ (algebraMap P.K (AlgebraicClosure P.K) ∘ P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := h
  set F := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  have hF : ∀ b, IsAlgebraic F (P.x b) := fun b => isAlgebraic_of_algOfSize7 hind (halg b)
  have htop : algebraicClosure F P.K = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ (algebraicClosure F P.K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun b => mem_algebraicClosure_iff.2 (hF b))
    exact hle (P.auxProof ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic F P.K := (algebraicClosure.eq_top_iff F P.K).1 htop
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) P.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 this
  exact (hind.isTranscendenceBasis_iff_isAlgebraic.2 this).algebraMap_comp

theorem gen_algClosure_eq_map_top (P : Pair) :
    gen (algebraMap P.K (AlgebraicClosure P.K) ∘ P.x) =
      (⊤ : IntermediateField ℚ P.K).map (IsScalarTower.toAlgHom ℚ P.K (AlgebraicClosure P.K)) := by
  rw [← P.auxProof, IntermediateField.adjoin_map, ← Set.range_comp]
  rfl

theorem exists_preimage_of_mem_gen (P : Pair) {z : AlgebraicClosure P.K}
    (hz : z ∈ gen (algebraMap P.K (AlgebraicClosure P.K) ∘ P.x)) : ∃ a : P.K, algebraMap P.K _ a = z := by
  rw [gen_algClosure_eq_map_top, IntermediateField.mem_map] at hz
  obtain ⟨a, -, rfl⟩ := hz
  exact ⟨a, rfl⟩

theorem isAlgebraic_algebraicClosure (P : Pair) (z : AlgebraicClosure P.K) :
    IsAlgebraic (gen (algebraMap P.K (AlgebraicClosure P.K) ∘ P.x)) z := by
  have hmem : ∀ a : P.K, algebraMap P.K (AlgebraicClosure P.K) a ∈
      gen (algebraMap P.K (AlgebraicClosure P.K) ∘ P.x) := fun a => by
    rw [gen_algClosure_eq_map_top, IntermediateField.mem_map]
    exact ⟨a, IntermediateField.mem_top, rfl⟩
  let φ : P.K →+* gen (algebraMap P.K (AlgebraicClosure P.K) ∘ P.x) :=
    (algebraMap P.K (AlgebraicClosure P.K)).codRestrict _ hmem
  have hz : IsIntegral P.K z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  exact (IsIntegral.map_of_comp_eq φ (RingHom.id _) (RingHom.ext fun _ => rfl) hz).isAlgebraic

end ArithmeticCore.EffectiveDerivationBounds.HasBoundedGaussianWitness
