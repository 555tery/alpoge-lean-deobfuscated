/- Reading edition
Uses a lattice of valuation-integral elements and divisibility by a uniformizer to show
that reduction preserves the dimension of finite-dimensional subspaces.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace reduction_dimension_of_scaled_periods

open IsLocalRing Module

variable (M : ImportedModel) (Γ : RelativeHeightBounds M)

def integralSubmodule (E : Submodule M.F M.K) : Submodule M.O M.K where
  carrier := {f | f ∈ E ∧ f ∈ Γ.V}
  add_mem' := fun ha hb => ⟨E.add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  zero_mem' := ⟨E.zero_mem, Γ.V.zero_mem⟩
  smul_mem' := fun a f hf => by
    refine ⟨?_, ?_⟩
    · rw [← algebraMap_smul M.F a f]; exact E.smul_mem _ hf.1
    · rw [Algebra.smul_def]; exact mul_mem (Γ.base a) hf.2

theorem inj : Function.Injective (algebraMap M.O M.K) := by
  rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
  exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)

theorem clear (hG : ModelValuationProperties) (x : M.K) :
    ∃ c : M.O, c ≠ 0 ∧ algebraMap M.O M.K c * x ∈ Γ.V := by
  obtain ⟨-, -, hVal2, -, -⟩ := hG M Γ
  obtain ⟨a, ha⟩ := hVal2 x
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := M.O) a
  have hqPos2 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hQAux3 : algebraMap M.O M.K q ≠ 0 := fun h => hqPos2 (inj M (by rw [h, map_zero]))
  refine ⟨q, hqPos2, ?_⟩
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, ha, map_div₀,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← map_mul,
    mul_div_cancel₀ _ hQAux3, ValuationSubring.valuation_le_one_iff]
  exact Γ.base p

theorem uniformizer_dvd_of_reduction_zero (hG : ModelValuationProperties) (hC : Estimates8) (E : Submodule M.F M.K) (ϖ : M.O)
    (hϖ : Irreducible ϖ) (f : Γ.V) (hfE : f.1 ∈ E) (h0 : Γ.ρ f = 0) :
    ∃ g ∈ integralSubmodule M Γ E, f.1 = algebraMap M.O M.K ϖ * g := by
  obtain ⟨-, -, hVal2, hrange, -⟩ := hG M Γ
  have hKer := (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.surjective_to_field).1
  have hMapVarpiNeZero : algebraMap M.O M.K ϖ ≠ 0 :=
    fun h => hϖ.ne_zero (inj M (by rw [h, map_zero]))
  have hlt : Γ.V.valuation f.1 < 1 := (hKer f).1 h0
  obtain ⟨a, ha⟩ := hVal2 f.1
  have hmem : algebraMap M.F M.K a ∈ Γ.V := by
    rw [← ValuationSubring.valuation_le_one_iff, ← ha]; exact hlt.le
  obtain ⟨x, rfl⟩ := (hrange a).1 hmem
  rw [← IsScalarTower.algebraMap_apply] at ha
  have hx : x ∈ maximalIdeal M.O := by
    have h1 := (hKer ⟨_, Γ.base x⟩).2 (by rw [← ha]; exact hlt)
    rw [Γ.const, map_eq_zero_iff _ (algebraMap M.residueField4 Γ.L).injective, residue_eq_zero_iff] at h1
    exact h1
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.mem_span_singleton'] at hx
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(algebraMap M.O M.K ϖ)⁻¹ * f.1, ⟨?_, ?_⟩, (mul_inv_cancel_left₀ hMapVarpiNeZero _).symm⟩
  · have : (algebraMap M.O M.K ϖ)⁻¹ = algebraMap M.F M.K (algebraMap M.O M.F ϖ)⁻¹ := by
      rw [map_inv₀, ← IsScalarTower.algebraMap_apply]
    rw [this, ← Algebra.smul_def]
    exact E.smul_mem _ hfE
  · rw [← ValuationSubring.valuation_le_one_iff, map_mul, ha, map_mul, map_mul, map_inv₀,
      mul_comm, mul_assoc, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hMapVarpiNeZero), mul_one,
      ValuationSubring.valuation_le_one_iff]
    exact Γ.base y

end reduction_dimension_of_scaled_periods

theorem reduction_dimension_of_scaled_periods : ReductionDimensionOfScaledPeriods := by
  intro hG hC hL M Γ E hE
  classical
  set N := reduction_dimension_of_scaled_periods.integralSubmodule M Γ E with hNSpec
  have hfg := hL M Γ E N hE (fun f hf => hf)
  have : Module.Finite M.O N := Module.Finite.iff_fg.2 hfg
  have : Module.IsTorsionFree M.O M.K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (reduction_dimension_of_scaled_periods.inj M)
  have : Module.Free M.O N := Module.free_of_finite_type_torsion_free'
  set b := Module.Free.chooseBasis M.O N
  let e : Module.Free.ChooseBasisIndex M.O N → M.K := fun i => (b i : M.K)
  have he : ∀ i, e i ∈ Γ.V := fun i => (b i).2.2
  have heE : ∀ i, e i ∈ E := fun i => (b i).2.1
  let u : Module.Free.ChooseBasisIndex M.O N → Γ.V := fun i => ⟨e i, he i⟩
  have hsum : ∀ (c : Module.Free.ChooseBasisIndex M.O N → M.O) (f : Γ.V),
      f.1 = ∑ i, c i • e i → Γ.ρ f = ∑ i, IsLocalRing.residue M.O (c i) • Γ.ρ (u i) := by
    intro c f hf
    have hf' : f = ∑ i, (⟨_, Γ.base (c i)⟩ : Γ.V) * u i := by
      apply Subtype.ext
      rw [hf]
      push_cast
      simp only [Algebra.smul_def, u]
    rw [hf', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Γ.const, Algebra.smul_def]
  have hDecomp2 : ∀ (x : M.K) (hx : x ∈ N), x = ∑ i, (b.repr ⟨x, hx⟩ i) • e i := by
    intro x hx
    have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
    push_cast at this
    exact this.symm
  have hLinIndepO : LinearIndependent M.O e := b.linearIndependent.map' N.subtype N.ker_subtype
  have hLinIndepField : LinearIndependent M.F e := (LinearIndependent.iff_fractionRing M.O M.F).1 hLinIndepO
  have hSpan : Submodule.span M.F (Set.range e) = E := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact heE i
    · intro x hx
      obtain ⟨c, hc0, hcx⟩ := reduction_dimension_of_scaled_periods.clear M Γ hG x
      have hLeading : algebraMap M.O M.K c * x ∈ N := by
        refine ⟨?_, hcx⟩
        rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← Algebra.smul_def]
        exact E.smul_mem _ hx
      have hBounds2 : algebraMap M.O M.K c * x ∈ Submodule.span M.F (Set.range e) := by
        rw [hDecomp2 _ hLeading]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [← algebraMap_smul M.F]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hcF : algebraMap M.O M.F c ≠ 0 :=
        fun h => hc0 (IsFractionRing.injective M.O M.F (by rw [h, map_zero]))
      have hx' : x = (algebraMap M.O M.F c)⁻¹ • (algebraMap M.O M.K c * x) := by
        rw [Algebra.smul_def, map_inv₀, ← IsScalarTower.algebraMap_apply,
          inv_mul_cancel_left₀]
        rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
        exact (map_ne_zero _).2 hcF
      rw [hx']
      exact Submodule.smul_mem _ _ hBounds2
  have hFinrankEqCard : Module.finrank M.F E = Fintype.card (Module.Free.ChooseBasisIndex M.O N) := by
    rw [← hSpan]; exact finrank_span_eq_card hLinIndepField
  have hRhoLinIndep : LinearIndependent M.residueField4 fun i => Γ.ρ (u i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose c hc using fun i => IsLocalRing.residue_surjective (g i)
    have hMapAux2 : ∑ i, c i • e i ∈ Γ.V :=
      sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (Γ.base _) (he i)
    have hfE : ∑ i, c i • e i ∈ E := E.sum_mem fun i _ => by
      rw [← algebraMap_smul M.F]; exact E.smul_mem _ (heE i)
    have h0 : Γ.ρ ⟨_, hMapAux2⟩ = 0 := by
      rw [hsum c _ rfl, ← hg]
      simp only [hc]
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
    obtain ⟨n, hnN, hermitian_pairing_neg_left⟩ := reduction_dimension_of_scaled_periods.uniformizer_dvd_of_reduction_zero
        M Γ hG hC E ϖ hϖ ⟨_, hMapAux2⟩ hfE h0
    set d := b.repr ⟨n, hnN⟩
    have hsub : ∑ j, (c j - ϖ * d j) • e j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul]
      rw [← Finset.smul_sum, ← hDecomp2 n hnN, sub_eq_zero]
      simp only at hermitian_pairing_neg_left
      rw [hermitian_pairing_neg_left, Algebra.smul_def]
    have hci := Fintype.linearIndependent_iff.1 hLinIndepO _ hsub i
    rw [← hc i, sub_eq_zero.1 hci, map_mul]
    have : IsLocalRing.residue M.O ϖ = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hϖ.not_isUnit)
    rw [this, zero_mul]
  refine ⟨Submodule.span M.residueField4 (Set.range fun i => Γ.ρ (u i)), ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M.residueField4).1 hy
      choose c hc using fun i => IsLocalRing.residue_surjective (g i)
      have hMapAux2 : ∑ i, c i • e i ∈ Γ.V :=
        sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (Γ.base _) (he i)
      have hfE : ∑ i, c i • e i ∈ E := E.sum_mem fun i _ => by
        rw [← algebraMap_smul M.F]; exact E.smul_mem _ (heE i)
      refine ⟨⟨_, hMapAux2⟩, hfE, ?_⟩
      rw [hsum c _ rfl]
      simp only [hc]
    · rintro ⟨f, hfE, rfl⟩
      have hfN : f.1 ∈ N := ⟨hfE, f.2⟩
      rw [SetLike.mem_coe, hsum _ f (hDecomp2 _ hfN)]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [finrank_span_eq_card hRhoLinIndep, hFinrankEqCard]

end ArithmeticCore.SmoothCurveData
