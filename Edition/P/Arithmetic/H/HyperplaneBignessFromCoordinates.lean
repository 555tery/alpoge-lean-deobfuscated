/- Reading edition
Constructs a hyperplane divisor from projective coordinate ratios and uses algebraically
independent ratios to exhibit sections witnessing its bigness in degree one.
-/

module
public import P.Arithmetic.P.ProjectiveModelDivisorStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

noncomputable section

namespace ArithmeticCore.Complete2.HyperplaneBigReduction
open AlgebraicGeometry ArithmeticCore.V.SchemeSetting2 Variety2 Cardinal

variable {k : Type} [Field k] (V : SmoothProjModel k)

private def chartIndexAt (x : V.X) : Fin (V.M + 1) := (V.covers2 x).choose

private theorem mem_chosen_chart (x : V.X) : x ∈ (V.chart2 (chartIndexAt V x)).1 :=
  (V.covers2 x).choose_spec

private theorem coord_ratio_is_unit_on_overlap {x : V.X} {a b : Fin (V.M + 1)} (ha : x ∈ (V.chart2 a).1)
    (hb : x ∈ (V.chart2 b).1) :
    Variety2.IsUnitAt2 (V := toVariety3 V) x (V.coord a / V.coord b) := by
  refine ⟨div_ne_zero (V.coordNeZero a) (V.coordNeZero b), (V.mem_chart_iff2 b x).1 hb a, ?_⟩
  rw [inv_div]
  exact (V.mem_chart_iff2 a x).1 ha b

private def coordinateHyperplaneDivisor : (toVariety3 V).Divisor2 where
  eqn x := V.coord 0 / V.coord (chartIndexAt V x)
  locally x := ⟨(V.chart2 (chartIndexAt V x)).1, mem_chosen_chart V x, fun y hy => by
    rw [div_div_div_cancel_left' _ _ (V.coordNeZero 0)]
    exact coord_ratio_is_unit_on_overlap V (mem_chosen_chart V y) hy⟩

private theorem is_hyperplane_coordinate_divisor : IsHyperplaneDivisor V (coordinateHyperplaneDivisor V) := by
  intro b x hx
  change Variety2.IsUnitAt2 (V := toVariety3 V) x
    (V.coord 0 / V.coord b / (V.coord 0 / V.coord (chartIndexAt V x)))
  rw [div_div_div_cancel_left' _ _ (V.coordNeZero 0)]
  exact coord_ratio_is_unit_on_overlap V (mem_chosen_chart V x) hx

private theorem coord_ratio_is_section (i : Fin (V.M + 1)) :
    (coordinateHyperplaneDivisor V).PoleOrderAtMost 1 (V.coord i / V.coord 0) := by
  intro x
  change IsRegularAt2 x (V.coord i / V.coord 0 * (V.coord 0 / V.coord (chartIndexAt V x)) ^ 1)
  rw [pow_one, div_mul_div_cancel₀ (V.coordNeZero 0)]
  exact (V.mem_chart_iff2 _ x).1 (mem_chosen_chart V x) i

private theorem generic_point_mem_chart_zero : genericPoint V.X ∈ (V.chart2 0).1 :=
  (V.mem_chart_iff2 0 _).2 fun _ => is_regular_at_generic_point _

private theorem isAlgebraic_adjoin_coordRatios (hS : RegularFractionOnAffine) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => V.coord i / V.coord 0)) V.K := by
  refine ⟨fun f => ?_⟩
  obtain ⟨a, b, hab, hb, hba⟩ := hS k (toVariety3 V) (V.chart2 0) (genericPoint V.X) f
    (generic_point_mem_chart_zero V) (is_regular_at_generic_point f)
  have ha' := (V.regularIff 0 a).1 fun y hy => (hab y hy).1
  have hb' := (V.regularIff 0 b).1 fun y hy => (hab y hy).2
  refine ⟨Polynomial.C ⟨b, hb'⟩ * Polynomial.X - Polynomial.C ⟨a, ha'⟩, fun h => hb.1 ?_, ?_⟩
  · have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    simpa using congrArg Subtype.val h1
  · simp [hba]

private theorem exists_algebraicIndependent_coordRatios [NumberField k] (hS : RegularFractionOnAffine)
    (hA : FiniteAtlasExistence) : ∃ τ : Fin V.dim → V.K, AlgebraicIndependent k τ ∧
      ∀ l, ∃ i, τ l = V.coord i / V.coord 0 := by
  have := isAlgebraic_adjoin_coordRatios V hS
  have : FaithfulSMul k V.K :=
    (faithfulSMul_iff_algebraMap_injective k V.K).2 (algebraMap k V.K).injective
  obtain ⟨t, htSpec, ht⟩ := exists_isTranscendenceBasis_subset (R := k)
    (Set.range fun i => V.coord i / V.coord 0)
  obtain ⟨q, s, 𝒜, -, -⟩ := hA k (toVariety3 V) Empty Empty.elim
  have hτ : AlgebraicIndependent k (𝒜.t 0 ∘ 𝒜.base) := 𝒜.independent.extendScalars k
  have hle : #(Fin V.dim) ≤ #t := hτ.cardinalMk_le_trdeg.trans_eq ht.cardinalMk_eq_trdeg.symm
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.1 hle
  refine ⟨fun l => (e l : V.K), ht.1.comp e e.injective, fun l => ?_⟩
  obtain ⟨i, hi⟩ := htSpec (e l).2
  exact ⟨i, hi.symm⟩

private theorem exists_hyperplane_big_by_one [NumberField k] (hS : RegularFractionOnAffine) (hA : FiniteAtlasExistence) :
    ∃ σ, (coordinateHyperplaneDivisor V).IsBigBy2 1 σ := by
  obtain ⟨τ, hτ, hTauLe5⟩ := exists_algebraicIndependent_coordRatios V hS hA
  refine ⟨Fin.cons (1 : V.K) τ, one_pos, by simp, fun l => ?_, ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) l
    · have h := coord_ratio_is_section V 0
      rwa [div_self (V.coordNeZero 0)] at h
    · obtain ⟨i, hi⟩ := hTauLe5 j
      simpa [hi] using coord_ratio_is_section V i
  · convert hτ using 1
    funext l
    simp

end ArithmeticCore.Complete2.HyperplaneBigReduction

namespace ArithmeticCore.Complete2

public theorem hyperplane_big_reduction : HyperplaneBigReduction := by
  intro hS hA _ hB k _ _ V
  obtain ⟨σ, hσ⟩ := HyperplaneBigReduction.exists_hyperplane_big_by_one V hS hA
  exact ⟨HyperplaneBigReduction.coordinateHyperplaneDivisor V, HyperplaneBigReduction.is_hyperplane_coordinate_divisor V,
    hB k (toVariety3 V) _ 1 σ hσ⟩

end ArithmeticCore.Complete2
