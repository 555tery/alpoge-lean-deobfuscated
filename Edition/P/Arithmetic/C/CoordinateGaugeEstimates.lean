/- Reading edition
Equips coordinate space with the max valuation height, proves it is Galois orthonormal
with zero covolume, and bounds coordinate differences on agreement sets by an exponential
twist radius times the gauge.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.CoordinateGauges

open Module IntermediateField
open scoped NNReal

section AuxLemmas9

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ}

def supValuation2 (b : Valuation Ω ℝ≥0) (x : Fin r → Ω) : ℝ≥0 := Finset.univ.sup fun i => b (x i)

theorem sum_basisFun_smul (a : Fin r → Ω) : ∑ i, a i • Pi.basisFun Ω (Fin r) i = a := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem isOrthonormal_basisFun_matrixHeight (b : Valuation Ω ℝ≥0) : IsOrthonormal2 b (supValuation2 (r := r) b) (Pi.basisFun Ω (Fin r)) := by
  intro a
  rw [sum_basisFun_smul]
  rfl

theorem exists_linear_coordinate_retraction {e : Fin r → V} (he : LinearIndependent Ω e) :
    ∃ C : V →ₗ[Ω] (Fin r → Ω), ∀ a : Fin r → Ω, C (∑ i, a i • e i) = a := by
  obtain ⟨C, hC⟩ := LinearMap.exists_extend (Basis.span he).equivFun.toLinearMap
  refine ⟨C, fun a => ?_⟩
  have h1 : ∑ i, a i • e i = ((∑ i, a i • Basis.span he i : Submodule.span Ω (Set.range e)) : V) := by
    simp [Basis.span_apply]
  have h2 : (Basis.span he).equivFun (∑ i, a i • Basis.span he i) = a := by
    rw [← Basis.equivFun_symm_apply]
    exact LinearEquiv.apply_symm_apply _ _
  calc C (∑ i, a i • e i)
      = (C ∘ₗ (Submodule.span Ω (Set.range e)).subtype) (∑ i, a i • Basis.span he i) := by rw [h1]; rfl
    _ = a := by rw [hC]; exact h2

theorem sum_smul_prod {V' : Type} [AddCommGroup V'] [Module Ω V'] (c : Fin r → Ω) (x : Fin r → V)
    (y : Fin r → V') : ∑ i, c i • (x i, y i) = (∑ i, c i • x i, ∑ i, c i • y i) := by
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem admissible_sup_valuation_top : HasGaloisOrthonormalBasis (fun (b : NormalizedPlace L t) (x : Fin r → Ω) => supValuation2 b.1 x) ⊤ := by
  refine ⟨fun b => ⟨r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, isOrthonormal_basisFun_matrixHeight b.1⟩,
    FiniteIntermediateField.baseField9, r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, ?_, 1, one_ne_zero,
    fun b _ => isOrthonormal_basisFun_matrixHeight b.1⟩
  intro γ b b' hm a
  simp only [sum_basisFun_smul]
  unfold supValuation2
  simp only [hm _]

theorem avgLogCovolume_matrixHeight (hA : NormMeanDegreeAxioms) (hB : FunctionFieldBase L t) :
    avgLogCovolume (fun (b : NormalizedPlace L t) (x : Fin r → Ω) => supValuation2 b.1 x) ⊤ = 0 := by
  have hD := (hA.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)).basis (fun b x => supValuation2 b.1 x) r
    (Pi.basisFun Ω (Fin r)) (by rw [(Pi.basisFun Ω (Fin r)).span_eq]; exact admissible_sup_valuation_top)
    (Pi.basisFun Ω (Fin r)).linearIndependent
  rw [(Pi.basisFun Ω (Fin r)).span_eq] at hD
  rw [hD.2.1]
  have hWitness : ∀ b : NormalizedPlace L t, determinantNorm Ω (supValuation2 b.1) (Pi.basisFun Ω (Fin r)) = 1 := by
    intro b
    have h := (hA.norm Ω (Fin r → Ω) (Fin r → Ω) b.1).change2 (supValuation2 b.1) r (Pi.basisFun Ω (Fin r)) 1
      (isOrthonormal_basisFun_matrixHeight b.1)
    have he : (fun i => ∑ j, (1 : Matrix (Fin r) (Fin r) Ω) i j • Pi.basisFun Ω (Fin r) j) =
        Pi.basisFun Ω (Fin r) := by
      funext i
      simp [Matrix.one_apply]
    rw [he, Matrix.det_one, map_one] at h
    exact h
  simp only [hWitness, neg_log_one]
  exact (hA.mean L Ω t hB).linear2.map_zero10

end AuxLemmas9

section SemilinearGraphData

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : FiniteIntermediateField L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ} {j : V ≃+ V'}
  {ν : NormalizedPlace L t → V → ℝ≥0} {ν' : NormalizedPlace L t → V' → ℝ≥0} {e : Fin r → V}

theorem coord_le_conj_norm (hM : MeanValueAxioms L t) (hT : SemilinearGraphData N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) (b : NormalizedPlace L t) (a : Fin r → Ω)
    (i : Fin r) : b.1 (a i) ≤ ν' b (∑ l, a l • j (e l)) := by
  obtain ⟨b', hb'⟩ := hM.move σ b
  have hs : ∑ l, a l • j (e l) = j (∑ l, σ.symm (a l) • e l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hT.hFixed66, AlgEquiv.apply_symm_apply]
  rw [hs, hT.conj b b' hb']
  calc b.1 (a i) = b'.1 (σ.symm (a i)) := by rw [hb' (σ.symm (a i)), AlgEquiv.apply_symm_apply]
    _ ≤ _ := hH b' (fun l => σ.symm (a l)) i

theorem algebra_map_mem_intermediate_field (N : FiniteIntermediateField L t) (c : L) : algebraMap L Ω c ∈ N.1 :=
  N.1.algebraMap_mem ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩

theorem galois_fixes_algebraMap (σ : Ω ≃ₐ[L⟮t⟯] Ω) (c : L) : σ (algebraMap L Ω c) = algebraMap L Ω c :=
  σ.commutes ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩

theorem val_le_exp_scale (hM : MeanValueAxioms L t) (b : NormalizedPlace L t) {d : Ω} (hd : d ∈ N.1) (h1 : b.1 d < 1) :
    (b.1 d : ℝ) ≤ Real.exp (-b.positiveOrderInf N) := by
  by_cases h0 : d = 0
  · simp only [h0, Valuation.map_zero, NNReal.coe_zero]
    exact (Real.exp_pos _).le
  obtain ⟨-, -, hn⟩ := hM.exists_local_uniformizer_pow_factorization N b
  obtain ⟨n, hn⟩ := hn d hd
  have hbLower : (0 : ℝ) < b.1 d :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr h0))
  have hlt : (b.1 d : ℝ) < 1 := by exact_mod_cast h1
  have hlg : 0 < size2 (b.1 d) := by
    unfold size2
    have := Real.log_neg hbLower hlt
    linarith
  have hpos := (hM.exists_local_uniformizer_pow_factorization N b).1
  rw [hn] at hlg
  have hnNonneg : (0 : ℝ) < n := by
    by_contra hc
    have := not_lt.mp hc
    nlinarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := Int.cast_pos.mp hnNonneg
    exact_mod_cast this
  have hControl4 : b.positiveOrderInf N ≤ size2 (b.1 d) := by
    rw [hn]
    nlinarith
  unfold size2 at hControl4
  calc (b.1 d : ℝ) = Real.exp (Real.log (b.1 d)) := (Real.exp_log hbLower).symm
    _ ≤ Real.exp (-b.positiveOrderInf N) := Real.exp_le_exp.mpr (by linarith)

theorem sub_conj_le_exp_scale (hM : MeanValueAxioms L t) (b : NormalizedPlace L t) (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) {g : Ω}
    (hg : g ∈ N.1) (h1 : b.1 g ≤ 1) : (b.1 (g - σ g) : ℝ) ≤ Real.exp (-b.positiveOrderInf N) := by
  obtain ⟨c, hc⟩ := hM.residue b g h1
  have hd : g - algebraMap L Ω c ∈ N.1 := N.1.sub_mem hg (algebra_map_mem_intermediate_field N c)
  have hs2 : σ (g - algebraMap L Ω c) = σ g - algebraMap L Ω c := by rw [map_sub, galois_fixes_algebraMap]
  have he : g - σ g = (g - algebraMap L Ω c) - σ (g - algebraMap L Ω c) := by rw [hs2]; ring
  have h3 := val_le_exp_scale hM b hd hc
  have h2 : (b.1 (σ (g - algebraMap L Ω c)) : ℝ) ≤ Real.exp (-b.positiveOrderInf N) := by rw [hcol _ hd]; exact h3
  rw [he]
  have := Valuation.map_sub b.1 (g - algebraMap L Ω c) (σ (g - algebraMap L Ω c))
  calc (b.1 ((g - algebraMap L Ω c) - σ (g - algebraMap L Ω c)) : ℝ)
      ≤ ((max (b.1 (g - algebraMap L Ω c)) (b.1 (σ (g - algebraMap L Ω c))) : ℝ≥0) : ℝ) := by
        exact_mod_cast this
    _ ≤ _ := by rw [NNReal.coe_max]; exact max_le h3 h2

variable (N σ) in
def twistRadius (b : NormalizedPlace L t) : ℝ≥0 := ⟨Real.exp (-symmetricScale N σ b), (Real.exp_pos _).le⟩

theorem coe_twistRadius (b : NormalizedPlace L t) : (twistRadius N σ b : ℝ) = Real.exp (-symmetricScale N σ b) := rfl

theorem negLog_twistRadius (b : NormalizedPlace L t) : size2 (twistRadius N σ b) = symmetricScale N σ b := by
  simp [size2, coe_twistRadius]

theorem twistRadius_pos (b : NormalizedPlace L t) : 0 < twistRadius N σ b :=
  NNReal.coe_pos.mp (Real.exp_pos _)

theorem coord_diff_le_twistRadius (hM : MeanValueAxioms L t) (hT : SemilinearGraphData N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) {C : V →ₗ[Ω] (Fin r → Ω)}
    {C' : V' →ₗ[Ω] (Fin r → Ω)} (hC : ∀ a, C (∑ i, a i • e i) = a) (hC' : ∀ a, C' (∑ i, a i • j (e i)) = a)
    (b : NormalizedPlace L t) (p : V × V') (hp : p ∈ graphBallUnion N σ j ν ν' e b) (i : Fin r) :
    b.1 ((C p.1 - C' p.2) i) ≤ twistRadius N σ b := by
  rw [← NNReal.coe_le_coe, coe_twistRadius]
  rcases hp with ⟨⟨g, hgEq2, hg⟩, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
  · have hp2 : p.2 = ∑ l, σ (g l) • j (e l) := by
      rw [h2, hg, map_sum]
      exact Finset.sum_congr rfl fun l _ => hT.hFixed66 _ _
    have hb1 : b.1 (g i) ≤ 1 := (hH b g i).trans (hg ▸ h3)
    have hb2 : b.1 (σ (g i)) ≤ 1 := (coord_le_conj_norm hM hT hH b (fun l => σ (g l)) i).trans (hp2 ▸ h4)
    rw [hp2, hg, hC, hC' (fun l => σ (g l)), Pi.sub_apply]
    unfold symmetricScale
    split_ifs with hcol
    · exact sub_conj_le_exp_scale hM b hcol (hgEq2 i) hb1
    · rw [neg_zero, Real.exp_zero]
      have := Valuation.map_sub b.1 (g i) (σ (g i))
      exact_mod_cast this.trans (max_le hb1 hb2)
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
    obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
    simp only [Function.comp_apply] at ha'
    have hb1 : b.1 (a i) ≤ ν b p.1 := ha ▸ hH b a i
    have hb2 : b.1 (a' i) ≤ ν' b p.2 := ha' ▸ coord_le_conj_norm hM hT hH b a' i
    rw [← ha, ← ha', hC, hC', Pi.sub_apply]
    have := (Valuation.map_sub b.1 (a i) (a' i)).trans (max_le_max hb1 hb2)
    exact le_trans (by exact_mod_cast this) h3

theorem matrixHeight_coord_diff_le (hM : MeanValueAxioms L t) (hG : SpanGaugeMappingBounds) (hT : SemilinearGraphData N σ j ν ν' e)
    (hH : ∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) {C : V →ₗ[Ω] (Fin r → Ω)}
    {C' : V' →ₗ[Ω] (Fin r → Ω)} (hC : ∀ a, C (∑ i, a i • e i) = a) (hC' : ∀ a, C' (∑ i, a i • j (e i)) = a)
    (b : NormalizedPlace L t) (hSpanEq43 : Submodule.span Ω (graphBallUnion N σ j ν ν' e b) = both Ω j e) (v : V × V')
    (hWitness : v ∈ both Ω j e) :
    supValuation2 b.1 ((C ∘ₗ LinearMap.fst Ω V V' - C' ∘ₗ LinearMap.snd Ω V V') v) ≤
      twistRadius N σ b * pairTensorNorm N σ j ν ν' e b v := by
  refine (hG Ω (V × V') (Fin r → Ω) (Fin r → Ω) b.1 (graphBallUnion N σ j ν ν' e b)).1 (supValuation2 b.1) ⊤ _
    (twistRadius N σ b) ⟨r, Pi.basisFun Ω (Fin r), (Pi.basisFun Ω (Fin r)).span_eq, isOrthonormal_basisFun_matrixHeight b.1⟩
    (fun p hp => ⟨Submodule.mem_top, Finset.sup_le fun i _ => ?_⟩) v (hSpanEq43 ▸ hWitness)
  exact coord_diff_le_twistRadius hM hT hH hC hC' b p hp i

end SemilinearGraphData

end ArithmeticCore.ValuedFunctionFields.Pair.CoordinateGauges
