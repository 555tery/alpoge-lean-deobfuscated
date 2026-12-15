/- Reading edition
Recovers the base field and chart coordinate ratios from coordinates interleaved with a
primitive element to prove that they generate the function field over ℚ.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField SmoothProjModel

variable {k : Type} [Field k] [NumberField k] (V : SmoothProjModel k)

private theorem theta_coord_one (θ : 𝓞 k) :
    V.thetaInterleavedCoords θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [thetaInterleavedCoords, interleaveWithTheta, div_self (V.coordNeZero 0)]

private theorem theta_coord_even (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.thetaInterleavedCoords θ ⟨2 * i.val, by have := i.isLt; omega⟩ = V.coord i / V.coord 0 := by
  have h₁ : (⟨2 * i.val / 2, by have := i.isLt; omega⟩ : Fin (V.M + 1)) = i :=
    Fin.ext (by simp)
  have h₂ : 2 * i.val % 2 = 0 := by omega
  simp only [thetaInterleavedCoords, interleaveWithTheta, h₁, h₂, pow_zero, mul_one]

private theorem base_mem_adjoin_theta_coords (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (c : k) :
    algebraMap k V.K c ∈ IntermediateField.adjoin ℚ (Set.range (V.thetaInterleavedCoords θ)) := by
  let f : k →ₐ[ℚ] V.K := (algebraMap k V.K).toRatAlgHom
  have hθ : f (θ : k) ∈ IntermediateField.adjoin ℚ (Set.range (V.thetaInterleavedCoords θ)) := by
    have : f (θ : k) = V.thetaInterleavedCoords θ ⟨1, by omega⟩ := (theta_coord_one V θ).symm
    rw [this]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hc : f c ∈ (IntermediateField.adjoin ℚ {(θ : k)}).map f := by
    refine ⟨c, ?_, rfl⟩
    rw [hgen]
    exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
  exact IntermediateField.adjoin_simple_le_iff.mpr hθ hc

private theorem chart_mem_adjoin_theta_coords (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (b : Fin (V.M + 1)) {z : V.K}
    (hz : z ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) :
    z ∈ IntermediateField.adjoin ℚ (Set.range (V.thetaInterleavedCoords θ)) := by
  set L := IntermediateField.adjoin ℚ (Set.range (V.thetaInterleavedCoords θ))
  have hmem : ∀ i : Fin (V.M + 1), V.coord i / V.coord 0 ∈ L := fun i => by
    rw [← theta_coord_even V θ i]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    beta_reduce
    have h : V.coord i / V.coord b = (V.coord i / V.coord 0) / (V.coord b / V.coord 0) := by
      rw [div_div_div_cancel_right₀ (V.coordNeZero 0)]
    rw [h]
    exact L.div_mem (hmem i) (hmem b)
  | algebraMap c => exact base_mem_adjoin_theta_coords V θ hgen c
  | add x y _ _ hx hy => exact L.add_mem hx hy
  | mul x y _ _ hx hy => exact L.mul_mem hx hy

omit [NumberField k] in
private theorem chart_section_mem_adjoin_ratios (b : Fin (V.M + 1))
    [Nonempty (V.chart2 b).1] (s : Γ(V.X, (V.chart2 b).1)) :
    V.X.germToFunctionField (V.chart2 b).1 s ∈
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b) := by
  rw [← V.regularIff b]
  intro x hx
  exact ⟨V.X.presheaf.germ (V.chart2 b).1 x hx s,
    Scheme.algebraMap_germ_eq_germToFunctionField V.X hx s⟩

theorem theta_coords_generate : ThetaCoordsGenerate := by
  intro k _ _ V θ _ hgen
  obtain ⟨b, hb⟩ := V.covers2 (Nonempty.some inferInstance)
  have : Nonempty (V.chart2 b).1 := ⟨⟨_, hb⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen V.X (V.chart2 b).1 (V.chart2 b).2
  have hSection : ∀ s : Γ(V.X, (V.chart2 b).1),
      algebraMap Γ(V.X, (V.chart2 b).1) V.K s ∈
        IntermediateField.adjoin ℚ (Set.range (V.thetaInterleavedCoords θ)) := fun s =>
    chart_mem_adjoin_theta_coords V θ hgen b (chart_section_mem_adjoin_ratios V b s)
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors Γ(V.X, (V.chart2 b).1)) y
  show IsLocalization.mk' V.K a s ∈ _
  rw [IsFractionRing.mk'_eq_div]
  exact IntermediateField.div_mem _ (hSection a) (hSection s)

end ArithmeticCore.V.SchemeSetting2
