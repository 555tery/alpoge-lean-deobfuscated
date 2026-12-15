/- Reading edition
Transfers weighted digit sums to vectors over the prime field and computes the stabilizer
projection of a paired sum using pointwise minimum weights.
-/

module

public import P.PrimeCoordinates.C.ComplementaryStabilizerProjection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}

def digitsEquiv2 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (digits_bijective n)
theorem digit_digitsEquiv_symm {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) : slotCompression p i ((digitsEquiv2 p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((digitsEquiv2 p n).apply_symm_apply v) ⟨i, hi⟩
def weightedDigitVector (D : WeightedSupportSystem W) (γ : ℕ → ℝ → ℝ≥0) (E : SampleDomain → Fin n → ZMod p) : W.M.F := weightedDigitConeSum D n γ ((digitsEquiv2 p n).symm ∘ E)

variable [W.IsDense] (D : WeightedSupportSystem W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i))
  {E E' : SampleDomain → Fin n → ZMod p}
omit [W.IsDense] in
theorem weightedDigitVector_eq_box_sum {E : SampleDomain → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.fibre_interp_indicator_eq_box_add (γ i) (fun ω => E ω i) = u i) : weightedDigitVector D γ E = coneSum (Finset.range n) u :=
  finsetBoxSum_congr fun i hi => (congrArg _ (funext fun ω => digit_digitsEquiv_symm (Finset.mem_range.1 hi) (E ω))).trans
    (h ⟨i, Finset.mem_range.1 hi⟩)
theorem weightedDigitVector_one (hE : Uniform2 E) : weightedDigitVector D (fun _ => 1) E = partitionValue W E :=
  (weighted_digit_sum_one (nondegenerate_comp_equiv hE _)).trans
    (partitionElement_eq_of_refines (fun _ _ e => congrArg (digitsEquiv2 p n).symm e) fun _ _ e => (digitsEquiv2 p n).symm.injective e)
theorem exists_flatSubcone_weightedDigits (hE : Uniform2 E) : ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, isAdmissibleWeight p (γ i)) → weightedDigitVector D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun α ω => E ω α) hE
  refine ⟨𝒦, flat, fun γ hγ => (subcone_of_flatSubcone flat).coneSum fun i hi => ?_⟩
  exact (congrArg (D.fibre_interp_indicator_eq_box_add (γ i)) (funext fun ω => digit_digitsEquiv_symm (Finset.mem_range.1 hi) (E ω))).symm ▸
    mem (γ i) ⟨i, Finset.mem_range.1 hi⟩ (hγ i)
include hγ
theorem weightedDigitVector_symmetric : EquivariantPolarFamily (weightedDigitVector (n := n) D γ) :=
  ⟨(weighted_digit_sum_symmetric hγ).eqv.comp (uniform_fibers_equiv _), fun _ hE => (weighted_digit_sum_symmetric hγ).outputNode _ (nondegenerate_comp_equiv hE _)⟩
theorem weightedDigitVector_neg (hE : Uniform2 E) : weightedDigitVector D γ (fun ω => -E ω) = weightedDigitVector D γ E := by
  refine weightedDigitVector_eq_box_sum D fun i => ?_
  have := D.scaleParameter (hγ i) ((nondegenerate_family_iff (E := fun α ω => E ω α)).1 hE |>.1 i) (c := -1) (by simp)
  simp only [neg_mul, one_mul] at this
  exact this.trans (congrArg _ (funext fun ω => (digit_digitsEquiv_symm i.2 (E ω)).symm))
include hγ'
theorem weightedDigitVector_add_weights (hE : Uniform2 E) : weightedDigitVector D (γ + γ') E = weightedDigitVector D γ E ⊞₂ weightedDigitVector D γ' E :=
  (weighted_digit_sum_linear_and_gram hγ hγ' 1 (nondegenerate_comp_equiv hE _)).1
theorem weightedDigitVector_box_eq_sum (hE : Uniform2 (pair2 E E')) : weightedDigitVector D γ E ⊞₂ weightedDigitVector D γ' E' = coneSum (Finset.range n) fun i =>
    D.fibre_interp_indicator_eq_box_add (γ i) (slotCompression p i ∘ (digitsEquiv2 p n).symm ∘ E) ⊞₂ D.fibre_interp_indicator_eq_box_add (γ' i) (slotCompression p i ∘ (digitsEquiv2 p n).symm ∘ E') := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω => Sum.elim (E ω) (E' ω) α)
    (nondegenerate_comp_equiv hE (Equiv.sumArrowEquivProdArrow _ _ _).symm)
  refine finsetBoxSum_box flat (fun i hi => ?_) fun i hi => ?_
  · exact (congrArg (D.fibre_interp_indicator_eq_box_add (γ i)) (funext fun ω => digit_digitsEquiv_symm (Finset.mem_range.1 hi) (E ω))).symm ▸
      mem (γ i) (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i)
  · exact (congrArg (D.fibre_interp_indicator_eq_box_add (γ' i)) (funext fun ω => digit_digitsEquiv_symm (Finset.mem_range.1 hi) (E' ω))).symm ▸
      mem (γ' i) (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)
theorem weightedDigitVector_le_of_weights_le (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (weightedDigitVector (n := n) D γ) (weightedDigitVector D γ') := fun E E' hE => by
  rw [weightedDigitVector_box_eq_sum D hγ hγ' hE, weightedDigitVector_box_eq_sum D hγ hγ' (nondegenerate_pair_swap (nondegenerate_pair_snd_add hE))]
  refine finsetBoxSum_congr fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  simp only [Function.comp_def, digit_digitsEquiv_symm hi, Pi.add_apply]
  refine D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (nondegenerate_pair_iff.2 ⟨?_, ?_, ?_⟩)
  · exact ((nondegenerate_family_iff (E := fun α ω => E ω α)).1 (nondegenerate_fst_of_pair hE)).1 _
  · exact ((nondegenerate_family_iff (E := fun α ω => E' ω α)).1 (nondegenerate_snd_of_pair hE)).1 _
  · exact (indep_of_nondegenerate_pair hE).mono (fun _ _ e => congrFun e _) fun _ _ e => congrFun e _

theorem stabilizerProj_weightedDigitVector_box {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hGammaLe10 : ∀ i μ, γ i μ ≤ ϱ) (hE : Uniform2 (pair2 E E')) :
    stabilizerProj E (weightedDigitVector D γ E' ⊞₂ weightedDigitVector D γ' fun ω => E ω + E' ω) = weightedDigitVector D (γ' ⊓ γ) E := by
  have hMinProp : ∀ i, isAdmissibleWeight p ((γ' ⊓ γ) i) := fun i => (hγ' i).min (hγ i).1
  have pa : ∀ i, isAdmissibleWeight p ((ϱ⁻¹ • (γ - γ')) i) := fun i => ((hγ i).sub2 (hγ' i).1).smul ϱ⁻¹
  have pb : ∀ i, isAdmissibleWeight p ((γ' - γ) i) := fun i => (hγ' i).sub2 (hγ i).1
  have pc : ∀ i, isAdmissibleWeight p ((1 - ϱ⁻¹ • (γ - γ')) i) := fun i => (isAdmissibleWeight.const 1).sub2 (pa i).1
  have ac : ϱ⁻¹ • (γ - γ') + (1 - ϱ⁻¹ • (γ - γ')) = fun _ => 1 := by
    funext i μ
    refine add_tsub_cancel_of_le ?_
    change ϱ⁻¹ * (γ i μ - γ' i μ) ≤ 1
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 h0), mul_one]
    exact tsub_le_self.trans (hGammaLe10 i μ)
  have xa : γ' ⊓ γ + ϱ • ϱ⁻¹ • (γ - γ') = γ := by
    rw [smul_inv_smul₀ h0]
    funext i μ
    exact (add_comm _ _).trans ((congrArg _ (min_comm _ _)).trans tsub_add_min)
  have hMinAddSub : γ' ⊓ γ + (γ' - γ) = γ' := funext₂ fun i μ => (add_comm _ _).trans tsub_add_min
  have compl : ∀ E : SampleDomain → Fin n → ZMod p, Uniform2 E →
      weightedDigitVector D (ϱ⁻¹ • (γ - γ')) E ⊞₂ weightedDigitVector D (1 - ϱ⁻¹ • (γ - γ')) E = partitionValue W E := fun E hE => by
    rw [← weightedDigitVector_add_weights D pa pc hE, ac, weightedDigitVector_one D hE]
  have add : ∀ δ : ℕ → ℝ → ℝ≥0, (∀ i, isAdmissibleWeight p (δ i)) → ∀ E : SampleDomain → Fin n → ZMod p, Uniform2 E →
      pairing2 (weightedDigitVector D δ E) (partitionValue W E) = pairing2 (weightedDigitVector D δ E) (weightedDigitVector D (ϱ⁻¹ • (γ - γ')) E) +
        pairing2 (weightedDigitVector D δ E) (weightedDigitVector D (1 - ϱ⁻¹ • (γ - γ')) E) := fun δ hδ E hE => by
    obtain ⟨𝒦, flat, mem⟩ := exists_flatSubcone_weightedDigits D hE
    rw [← compl E hE, flat.add _ (mem _ pa) _ (mem _ pc) _ (mem _ hδ)]
  have sum : ∀ E : SampleDomain → Fin n → ZMod p, Uniform2 E → weightedDigitVector D (γ' ⊓ γ) E ⊞₂ weightedDigitVector D (γ' - γ) E = weightedDigitVector D γ' E := fun E hE => by
    rw [← weightedDigitVector_add_weights D hMinProp pb hE, hMinAddSub]
  have := stabilizerProj_box_of_complement (weightedDigitVector_symmetric D pa) (weightedDigitVector_symmetric D pc) (weightedDigitVector_symmetric D hMinProp) (weightedDigitVector_symmetric D pb)
    ⟨fun g E hE => by rw [sum E hE, sum _ (hE.rename2 g), (weightedDigitVector_symmetric D hγ').eqv g E hE],
      fun E hE => by rw [sum E hE]; exact (weightedDigitVector_symmetric D hγ').outputNode E hE⟩
    (weightedDigitVector_le_of_weights_le D pc pc fun _ _ => le_rfl) (weightedDigitVector_le_of_weights_le D hMinProp hMinProp fun _ _ => le_rfl)
    (fun E E' hE => by
      beta_reduce
      rw [sum E' (nondegenerate_snd_of_pair hE)]
      exact weightedDigitVector_le_of_weights_le D hMinProp hγ' (fun _ _ => min_le_left _ _) E E' hE)
    (fun E hE => weightedDigitVector_neg D hMinProp hE) compl (fun E hE => (add _ hMinProp E hE).le) (fun E hE => ?_) ϱ hE
  · rwa [sum _ (nondegenerate_snd_of_pair (nondegenerate_pair_add_left hE)), weightedDigitVector, weightedDigitVector, ← (weighted_digit_sum_linear_and_gram pa pa ϱ (nondegenerate_comp_equiv (nondegenerate_snd_of_pair hE) _)).2.1,
      ← (weighted_digit_sum_linear_and_gram (γ' := ϱ • ϱ⁻¹ • (γ - γ')) hMinProp (fun i => (pa i).smul ϱ) 1 (nondegenerate_comp_equiv (nondegenerate_snd_of_pair hE) _)).1,
      xa] at this
  · rw [add _ pb E hE, weightedDigitVector, weightedDigitVector, (weighted_digit_sum_linear_and_gram pb pa 1 (nondegenerate_comp_equiv hE _)).2.2, Finset.sum_eq_zero, zero_add]
    refine fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    rcases le_total (γ i μ) (γ' i μ) with h | h <;> simp [tsub_eq_zero_of_le h]

end AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
