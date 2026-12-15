/- Reading edition
Combines point selection and bounded model hypotheses with explicit growth estimates to
control model height and the sum of coordinate heights.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
public import P.Consequences.G.GoodReductionPointsForCurves

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds
  GoodPointSelection

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F]

private theorem ht_nonneg4 (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_nonneg8 (P : F[X][X]) : 0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg4 _

end EffectiveMixedShimuraModelForm

private theorem lt_encard_diff_of_encard_le {α : Type} {T A : Set α} {c d e : ℕ} (hA : A.encard ≤ c)
    (hT : (e : ℕ∞) < T.encard) (hcd : c + d ≤ e) : (d : ℕ∞) < (T \ A).encard := by
  by_contra h'
  have h := not_lt.mp h'
  have h1 : T.encard ≤ (T \ A).encard + A.encard := by
    calc T.encard ≤ (T \ A ∪ A).encard := Set.encard_le_encard fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inr hxA
          · exact Or.inl ⟨hx, hxA⟩
      _ ≤ _ := Set.encard_union_le _ _
  have h2 : (d : ℕ∞) + c ≤ e := by rw [add_comm]; exact_mod_cast hcd
  exact absurd hT (not_lt.mpr (h1.trans ((add_le_add h hA).trans h2)))

section Growth
variable {G : ℕ → ℕ}

private theorem self_lt_growth2 (hG : Good G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem le_growth_iterate4 (hG : Good G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (self_lt_growth2 hG _).le

private theorem growth_iterate_mono3 (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := (hG.1.iterate i) hb
    _ ≤ G^[d] (G^[i] b') := le_growth_iterate4 hG d _
    _ = G^[i + d] b' := by rw [add_comm, Function.iterate_add_apply]

private theorem iteration_count_le_growth_iterate (hG : Good G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (self_lt_growth2 hG _))

private theorem le_iterate_of_le3 (hG : Good G) {x i j b b' : ℕ} (h : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  h.trans (growth_iterate_mono3 hG hij hb)

private theorem self_pow_le_growth_iterate_succ (hG : Good G) (i b : ℕ) :
    (G^[i] b + 2) ^ (G^[i] b + 2) ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.2 _

private theorem add_le_growth_iterate2 (hG : Good G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := le_iterate_of_le3 hG hx (le_max_left i j) le_rfl
  have hy' := le_iterate_of_le3 hG hy (le_max_right i j) le_rfl
  have h := self_pow_le_growth_iterate_succ hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem mul_le_growth_iterate2 (hG : Good G) {x y i j b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := le_iterate_of_le3 hG hx (le_max_left i j) le_rfl
  have hy' := le_iterate_of_le3 hG hy (le_max_right i j) le_rfl
  have h := self_pow_le_growth_iterate_succ hG (max i j) b
  set m := G^[max i j] b
  have : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have : x * y ≤ m * m := Nat.mul_le_mul hx' hy'
  nlinarith

private theorem growth_le_iterate_succ (hG : Good G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact hG.1 hx

end Growth

section Arith

private theorem degreeCompatible_mono2 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {g g' : ℕ} {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g') (hH : H ≤ H') :
    DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBAux, hAH, hB8, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBAux.trans hg,
    fun i j => (hAH i j).trans hH, fun j => (hB8 j).trans hH, he⟩

private theorem boundedSmoothModel_mono_degree {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : IntegralBasisData F K} {P : F[X][X]} {y : K} {g g' : ℕ} {H : ℝ} (h : BoundedSmoothModel 𝓑 P y g H) (hg : g ≤ g') :
    BoundedSmoothModel 𝓑 P y g' H where
  saturated_of_lift_base := h.saturated_of_lift_base
  model := h.model
  degree := ⟨h.degree.1.trans hg, fun i => (h.degree.2 i).trans hg⟩
  height_le := h.height_le
  smooth := h.smooth
  integral := h.integral
  integral_inv := h.integral_inv
  card_le := h.card_le.trans hg
  hSuccDegreeLePow := fun l => (h.hSuccDegreeLePow l).trans hg
  basis := fun l => ⟨degreeCompatible_mono2 (h.basis l).1 hg le_rfl, degreeCompatible_mono2 (h.basis l).2 hg le_rfl⟩
  table := h.table

private theorem quotOfSize_mono2 {τ L : Type} [CommRing L] {w : τ → L} {x : L} {g g' : ℕ}
    (h : QuotOfSize2 g w x) (hg : g ≤ g') : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, hNonneg6, he⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right (by norm_num) hg
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans hp⟩, ⟨hb.1.trans hg, hb.2.trans hp⟩, hNonneg6, he⟩

private theorem isBasis_of_shift_chain {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : IntegralBasisData F K} {y t₀ y₀ : K} {a b H H₁ : ℝ} {O : points2 F K}
    (hT : ShiftChainCondition 𝓑 y t₀ y₀ a H₁ O) (hHeight : ht (residueValue O t₀) ≤ H) (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hH : 0 ≤ H) (hH₁ : H₁ ≤ b * (1 + H)) (hH1Nonneg2 : 0 ≤ H₁) :
    IsGoodPoint 𝓑 y (a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * (1 + H)) O := by
  obtain ⟨hD, hDetAux4, -, hmem, hy, hOmega10, hτ, -, -⟩ := hT
  refine ⟨hD, hDetAux4, fun f hf => ⟨hmem f hf, ?_⟩⟩
  set u := 1 + H
  have hu : 1 ≤ u := by linarith
  have hHtT := ht_nonneg4 (residueValue O 𝓑.t)
  have hyAux15 := ht_nonneg4 (residueValue O y)
  have boundConstant : ht (residueValue O 𝓑.t) ≤ a * (b + 2) * u := by
    have : 1 + H₁ + ht (residueValue O t₀) ≤ (b + 2) * u := by nlinarith
    nlinarith
  have hTwoLeX2 : ht (residueValue O y) ≤ a * (1 + b + a * (b + 2)) * u := by
    have : 1 + H₁ + ht (residueValue O 𝓑.t) ≤ (1 + b + a * (b + 2)) * u := by nlinarith
    nlinarith
  have hXLe2 : 1 + H₁ + ht (residueValue O 𝓑.t) + ht (residueValue O y) ≤
      (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) * u := by nlinarith
  have hc1 : 0 ≤ a * (b + 2) := by positivity
  have hcBound3 : 0 ≤ a * (1 + b + a * (b + 2)) := by positivity
  rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · nlinarith
  · nlinarith
  · nlinarith [(hOmega10 l).1]
  · nlinarith [(hOmega10 l).2]

end Arith

private theorem model_parameters_le_lift {G G' N : ℕ → ℕ} {g k g' b g₂ a γ C₂ hC7 c₆ k₂ K₂ gb hC5 β : ℕ}
    (hG : Good G)
    (hL' : ∀ b, G^[99] b ≤ G' b) (hg' : G' (g + k) ≤ g') (hb : b = G g)
    (hg₂ : g₂ = 2 * b + 2 * modelDegreeBound b ^ 2 + 3) (ha : a = G g₂) (hγ : γ = G b)
    (hC₂ : C₂ = a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)))) (hYBadCard : hC7 = 2 * a * (1 + a))
    (hC6 : c₆ = γ * a + hC7 * a) (hk₂ : k₂ = 2 * (k + 1) * c₆ * C₂) (hK₂ : K₂ = G (g₂ + k₂))
    (hgb : gb = g₂ + K₂) (hBadCard4 : hC5 = G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (hβ : β = (8 * g₂ ^ 3 + 8) * a) :
    c₆ ≤ G' g ∧ hC7 * (1 + a) * b ≤ G' g ∧ 2 * (k + 1) * c₆ * hC5 ≤ g' ∧
      1 + γ * (1 + K₂) ≤ G' (g + k) ∧
      1 + hC7 * (1 + a + K₂) + hC7 * (1 + a) * b ≤ G' (g + k) ∧ G gb ≤ g' ∧
      β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
  subst hb hg₂ ha hγ hC₂ hYBadCard hC6 hk₂ hK₂ hgb hBadCard4 hβ
  set b := G g with hb
  set g₂ := 2 * b + 2 * modelDegreeBound b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set hC7 := 2 * a * (1 + a) with hYBadCard
  set c₆ := γ * a + hC7 * a with hC6
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set hC5 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with hBadCard4
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have ExtendedLabel : b ≤ G^[1] g := le_rfl
  have hModelLe : modelDegreeBound b ≤ G^[13] g := by
    have h2 := mul_le_growth_iterate2 hG (iteration_count_le_growth_iterate hG 12 g) (mul_le_growth_iterate2 hG
        (mul_le_growth_iterate2 hG ExtendedLabel ExtendedLabel) ExtendedLabel)
    calc modelDegreeBound b = 12 * (b * b * b) := by simp only [modelDegreeBound]; ring
      _ ≤ _ := le_iterate_of_le3 hG h2 (by norm_num) le_rfl
  have hg2Le : g₂ ≤ G^[17] g := by
    have h2 := add_le_growth_iterate2 hG (add_le_growth_iterate2 hG (mul_le_growth_iterate2 hG
        (iteration_count_le_growth_iterate hG 2 g) ExtendedLabel)
      (mul_le_growth_iterate2 hG (iteration_count_le_growth_iterate hG 2 g)
          (mul_le_growth_iterate2 hG hModelLe hModelLe))) (iteration_count_le_growth_iterate hG 3 g)
    calc g₂ = 2 * b + 2 * (modelDegreeBound b * modelDegreeBound b) + 3 := by rw [hg₂]; ring
      _ ≤ _ := le_iterate_of_le3 hG h2 (by norm_num) le_rfl
  have intLattice : a ≤ G^[18] g := growth_le_iterate_succ hG hg2Le
  have hGammaLe13 : γ ≤ G^[18] g := le_iterate_of_le3 hG (growth_le_iterate_succ hG ExtendedLabel) (by norm_num) le_rfl
  have hC2Le4 : C₂ ≤ G^[24] g := by
    have h12 := add_le_growth_iterate2 hG (iteration_count_le_growth_iterate hG 1 g) ExtendedLabel
    have hb2 := add_le_growth_iterate2 hG ExtendedLabel (iteration_count_le_growth_iterate hG 2 g)
    have h3 := add_le_growth_iterate2 hG h12 (mul_le_growth_iterate2 hG intLattice hb2)
    exact le_iterate_of_le3 hG (mul_le_growth_iterate2 hG intLattice (add_le_growth_iterate2 hG h3
        (mul_le_growth_iterate2 hG intLattice h3))) (by norm_num) le_rfl
  have hC7Le2 : hC7 ≤ G^[20] g :=
    le_iterate_of_le3 hG (mul_le_growth_iterate2 hG (mul_le_growth_iterate2 hG (iteration_count_le_growth_iterate
        hG 2 g) intLattice) (add_le_growth_iterate2 hG (iteration_count_le_growth_iterate hG 1 g) intLattice))
      (by norm_num) le_rfl
  have hc6Le : c₆ ≤ G^[22] g :=
    le_iterate_of_le3 hG (add_le_growth_iterate2 hG (mul_le_growth_iterate2 hG hGammaLe13 intLattice)
        (mul_le_growth_iterate2 hG hC7Le2 intLattice)) (by norm_num) le_rfl
  have SubalgebraGradientModels : hC7 * (1 + a) * b ≤ G^[22] g :=
    le_iterate_of_le3 hG (mul_le_growth_iterate2 hG (mul_le_growth_iterate2 hG hC7Le2 (add_le_growth_iterate2 hG
        (iteration_count_le_growth_iterate hG 1 g) intLattice)) ExtendedLabel) (by norm_num) le_rfl
  have hkBound5 : k + 1 ≤ G^[2] (g + k) :=
    le_iterate_of_le3 hG (add_le_growth_iterate2 hG ((le_growth_iterate4 hG 0 (g + k)).trans' (by omega : k ≤ g + k))
      (iteration_count_le_growth_iterate hG 1 (g + k))) (by norm_num) le_rfl
  have hk2Le : k₂ ≤ G^[30] (g + k) := by
    have h := mul_le_growth_iterate2 hG (mul_le_growth_iterate2 hG (mul_le_growth_iterate2 hG
        (iteration_count_le_growth_iterate hG 2 (g + k)) hkBound5)
      (le_iterate_of_le3 hG hc6Le le_rfl (by omega))) (le_iterate_of_le3 hG hC2Le4 le_rfl (by omega))
    exact le_iterate_of_le3 hG h (by norm_num) le_rfl
  have hK2Le2 : K₂ ≤ G^[32] (g + k) :=
    le_iterate_of_le3 hG (growth_le_iterate_succ hG (add_le_growth_iterate2 hG (le_iterate_of_le3 hG hg2Le le_rfl
        (by omega)) hk2Le)) (by norm_num) le_rfl
  have hgbLe : gb ≤ G^[33] (g + k) := le_iterate_of_le3 hG (add_le_growth_iterate2 hG (le_iterate_of_le3 hG hg2Le le_rfl
      (by omega)) hK2Le2)
    (by norm_num) le_rfl
  have hC5Le : hC5 ≤ G^[40] (g + k) := by
    have hC2LeShift := le_iterate_of_le3 hG hC2Le4 le_rfl (by omega : g ≤ g + k)
    have hgTwo2 := le_iterate_of_le3 hG hg2Le le_rfl (by omega : g ≤ g + k)
    have h := mul_le_growth_iterate2 hG (growth_le_iterate_succ hG hgbLe) (add_le_growth_iterate2 hG (add_le_growth_iterate2 hG
      (add_le_growth_iterate2 hG (iteration_count_le_growth_iterate hG 1 (g + k)) hK2Le2)
      (mul_le_growth_iterate2 hG hK2Le2 hC2LeShift)) (mul_le_growth_iterate2 hG (mul_le_growth_iterate2 hG
          (iteration_count_le_growth_iterate hG 2 (g + k)) hgTwo2) hC2LeShift))
    exact le_iterate_of_le3 hG h (by norm_num) le_rfl
  have A1 : c₆ ≤ G' g := (le_iterate_of_le3 hG hc6Le (by norm_num) le_rfl).trans (hL' g)
  have hC7Bound : hC7 * (1 + a) * b ≤ G' g := (le_iterate_of_le3 hG SubalgebraGradientModels (by norm_num) le_rfl).trans (hL' g)
  have A2 : 2 * (k + 1) * c₆ * hC5 ≤ g' := by
    have h := mul_le_growth_iterate2 hG (mul_le_growth_iterate2 hG (mul_le_growth_iterate2 hG
        (iteration_count_le_growth_iterate hG 2 (g + k)) hkBound5)
      (le_iterate_of_le3 hG hc6Le le_rfl (by omega))) hC5Le
    exact ((le_iterate_of_le3 hG h (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have hHost : 1 + γ * (1 + K₂) ≤ G' (g + k) := by
    have h := add_le_growth_iterate2 hG (iteration_count_le_growth_iterate hG 1 (g + k)) (mul_le_growth_iterate2 hG
        (le_iterate_of_le3 hG hGammaLe13 le_rfl (by omega))
      (add_le_growth_iterate2 hG (iteration_count_le_growth_iterate hG 1 (g + k)) hK2Le2))
    exact (le_iterate_of_le3 hG h (by norm_num) le_rfl).trans (hL' _)
  have hSumBound32 : 1 + hC7 * (1 + a + K₂) + hC7 * (1 + a) * b ≤ G' (g + k) := by
    have hc := le_iterate_of_le3 hG hC7Le2 le_rfl (by omega : g ≤ g + k)
    have ha' := le_iterate_of_le3 hG intLattice le_rfl (by omega : g ≤ g + k)
    have h := add_le_growth_iterate2 hG (add_le_growth_iterate2 hG (iteration_count_le_growth_iterate hG 1 (g +
        k)) (mul_le_growth_iterate2 hG hc
      (add_le_growth_iterate2 hG (add_le_growth_iterate2 hG (iteration_count_le_growth_iterate hG 1 (g +
          k)) ha') hK2Le2))) (le_iterate_of_le3 hG SubalgebraGradientModels le_rfl (by omega))
    exact (le_iterate_of_le3 hG h (by norm_num) le_rfl).trans (hL' _)
  have hFamily7 : G gb ≤ g' := ((le_iterate_of_le3 hG (growth_le_iterate_succ hG hgbLe) (by norm_num) le_rfl).trans (hL' _)).trans hg'
  have hFamilyBound2 : β + a + 2 * g₂ * G ((g₂ + 2) ^ 2) + G (gb + N g') ≤ G' (g + k + N g') := by
    have hx : g ≤ g + k + N g' := by omega
    have hgTwo2 := le_iterate_of_le3 hG hg2Le le_rfl hx
    have ha' := le_iterate_of_le3 hG intLattice le_rfl hx
    have hβ' : β ≤ G^[22] (g + k + N g') := by
      have h := mul_le_growth_iterate2 hG (add_le_growth_iterate2 hG
        (mul_le_growth_iterate2 hG (iteration_count_le_growth_iterate hG 8 _) (mul_le_growth_iterate2 hG
            (mul_le_growth_iterate2 hG hgTwo2 hgTwo2) hgTwo2))
        (iteration_count_le_growth_iterate hG 8 _)) ha'
      calc β = (8 * (g₂ * g₂ * g₂) + 8) * a := by rw [hβ]; ring
        _ ≤ _ := le_iterate_of_le3 hG h (by norm_num) le_rfl
    have hsq : (g₂ + 2) ^ 2 ≤ G^[20] (g + k + N g') := by
      have h := mul_le_growth_iterate2 hG (add_le_growth_iterate2 hG hgTwo2 (iteration_count_le_growth_iterate hG 2 _))
          (add_le_growth_iterate2 hG hgTwo2 (iteration_count_le_growth_iterate hG 2 _))
      calc (g₂ + 2) ^ 2 = (g₂ + 2) * (g₂ + 2) := sq _
        _ ≤ _ := le_iterate_of_le3 hG h (by norm_num) le_rfl
    have hN : N g' ≤ G^[0] (g + k + N g') := by simp
    have h := add_le_growth_iterate2 hG (add_le_growth_iterate2 hG (add_le_growth_iterate2 hG hβ' ha')
        (mul_le_growth_iterate2 hG (mul_le_growth_iterate2 hG (iteration_count_le_growth_iterate hG 2 _) hgTwo2)
      (growth_le_iterate_succ hG hsq))) (growth_le_iterate_succ hG (add_le_growth_iterate2 hG
          (le_iterate_of_le3 hG hgbLe le_rfl (by omega)) hN))
    exact (le_iterate_of_le3 hG h (by norm_num) le_rfl).trans (hL' _)
  exact ⟨A1, hC7Bound, A2, hHost, hSumBound32, hFamily7, hFamilyBound2⟩

private theorem model_and_coordinate_height_bounds
    {a γ Gg hC5 c₆ hC7 K₂ k₂ C₂ b g₂ baseConst4 k g' H hgt H₁ H₂ S updatedFamily2 errTerm4 E growthG2 growthGk hP' τ w
    tt coordFunction : ℝ} (ha : 1 ≤ a) (hγ : 0 ≤ γ) (hK₂ : 0 ≤ K₂) (hC₂ : 0 ≤ C₂) (hb : 0 ≤ b)
    (hBaseConst : 0 ≤ baseConst4) (hk : 0 ≤ k) (hg' : 0 ≤ g') (hp0 : 0 ≤ hgt) (hH : hgt ≤ H)
    (hErrTerm : 0 ≤ errTerm4) (hS0 : 0 ≤ S)
    (hk2Def : k₂ = 2 * (k + 1) * c₆ * C₂) (hC5Def : hC5 = baseConst4 * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂))
    (hC7Def : hC7 = 2 * a * (1 + a)) (hGammaA3 : γ * a ≤ c₆) (hC7A : hC7 * a ≤ c₆)
    (A1 : c₆ ≤ growthG2) (hC7Bound : hC7 * (1 + a) * b ≤ growthG2) (A2 : 2 * (k + 1) * c₆ * hC5 ≤ g')
    (hHost : 1 + γ * (1 + K₂) ≤ growthGk) (hSumBound32 : 1 + hC7 * (1 + a + K₂) + hC7 * (1 + a) * b ≤ growthGk)
    (hE : H / (k + 1) + growthG2 * errTerm4 + growthGk ≤ E) (hH1Def : H₁ = b * (1 + hgt)) (hH2Def : H₂ = C₂ * (1 + H))
    (hS : S ≤ g₂ * (2 * H₂)) (hFamilyDef2 : updatedFamily2 = baseConst4 * (1 + K₂ * (1 + H₂) + S) / (g' + 1) + errTerm4)
    (hPBound12 : hP' ≤ Gg * (1 + (a * (updatedFamily2 + H₂ / (k₂ + 1)) + K₂))) (hGgLe4 : Gg ≤ γ)
    (hτ : τ ≤ a * (1 + H₁ + updatedFamily2 + H₂ / (k₂ + 1)) + K₂) (hw : w ≤ a * (1 + H₁ + τ))
    (hDistinct : tt ≤ a * (1 + H₁ + τ + w)) (hYY : coordFunction ≤ a * (1 + H₁ + τ + w)) :
    hP' ≤ E ∧ tt + coordFunction ≤ growthG2 * hgt + E := by
  have hHNonneg : 0 ≤ H := hp0.trans hH
  set u := 1 + H with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hHTwoNonneg : 0 ≤ H₂ := by rw [hH2Def]; positivity
  have hH1Nonneg2 : 0 ≤ H₁ := by rw [hH1Def]; positivity
  have hc6Nonneg : 0 ≤ c₆ := (mul_nonneg hγ (by linarith)).trans hGammaA3
  have hkPos5 : 0 < k + 1 := by linarith
  have hX : baseConst4 * (1 + K₂ * (1 + H₂) + S) ≤ hC5 * u := by
    have e1 : K₂ * (1 + H₂) ≤ K₂ * u + K₂ * C₂ * u := by
      have := mul_le_mul_of_nonneg_left hu1 hK₂
      rw [hH2Def]; linarith
    have e3 : 1 + K₂ * (1 + H₂) + S ≤ (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) * u := by
      rw [hH2Def] at hS; linarith
    rw [hC5Def, mul_assoc]
    exact mul_le_mul_of_nonneg_left e3 hBaseConst
  have hFamilyLe : updatedFamily2 ≤ hC5 * u / (g' + 1) + errTerm4 := by
    have := div_le_div_of_nonneg_right hX (show (0 : ℝ) ≤ g' + 1 by linarith)
    rw [hFamilyDef2]; linarith
  have hFamilyNonneg : 0 ≤ updatedFamily2 := by rw [hFamilyDef2]; positivity
  have hKLe : c₆ * (H₂ / (k₂ + 1)) ≤ u / (2 * (k + 1)) := by
    have hk2Nonneg : 0 ≤ k₂ := by rw [hk2Def]; positivity
    have e : c₆ * (H₂ / (k₂ + 1)) = c₆ * C₂ * u / (k₂ + 1) := by rw [hH2Def]; ring
    rw [e, div_le_div_iff₀ (by linarith) (by positivity), hk2Def]
    linarith
  have hgg : c₆ * (hC5 * u / (g' + 1)) ≤ u / (2 * (k + 1)) := by
    have e : c₆ * (hC5 * u / (g' + 1)) = c₆ * hC5 * u / (g' + 1) := by ring
    have h := mul_le_mul_of_nonneg_left A2 hu0
    rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hQuot2 : u / (k + 1) ≤ H / (k + 1) + 1 := by
    rw [hu, add_div]
    have : 1 / (k + 1) ≤ 1 := by rw [div_le_one hkPos5]; linarith
    linarith
  have hHalf2 : u / (2 * (k + 1)) + u / (2 * (k + 1)) = u / (k + 1) := by field_simp; ring
  have hWNeZero : 0 ≤ updatedFamily2 + H₂ / (k₂ + 1) := by
    have hk2Nonneg : 0 ≤ k₂ := by rw [hk2Def]; positivity
    positivity
  have hc6Bound : c₆ * (updatedFamily2 + H₂ / (k₂ + 1)) ≤ H / (k + 1) + 1 + growthG2 * errTerm4 := by
    have e1 : c₆ * updatedFamily2 ≤ c₆ * (hC5 * u / (g' + 1)) + c₆ * errTerm4 := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left hFamilyLe hc6Nonneg
    have e2 : c₆ * errTerm4 ≤ growthG2 * errTerm4 := mul_le_mul_of_nonneg_right A1 hErrTerm
    rw [mul_add]; linarith
  constructor
  · have hB0 : 0 ≤ 1 + (a * (updatedFamily2 + H₂ / (k₂ + 1)) + K₂) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ a) hWNeZero
      linarith
    have e1 : hP' ≤ γ * (1 + (a * (updatedFamily2 + H₂ / (k₂ + 1)) + K₂)) :=
      hPBound12.trans (mul_le_mul_of_nonneg_right hGgLe4 hB0)
    have e3 : γ * a * (updatedFamily2 + H₂ / (k₂ + 1)) ≤ c₆ * (updatedFamily2 + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right hGammaA3 hWNeZero
    have hEstimate12 : γ * (1 + (a * (updatedFamily2 + H₂ / (k₂ + 1)) + K₂)) =
        γ * (1 + K₂) + γ * a * (updatedFamily2 + H₂ / (k₂ + 1)) := by ring
    linarith
  · have hC7Nonneg : 0 ≤ hC7 := by rw [hC7Def]; positivity
    have e1 : tt + coordFunction ≤ hC7 * (1 + H₁ + τ) := by
      have e3 : 2 * a * (1 + H₁  + τ + w) ≤ 2 * a * (1 + H₁ + τ + a * (1 + H₁ + τ)) := by gcongr
      have hRelBound : 2 * a * (1 + H₁  + τ + a * (1 + H₁ + τ)) = hC7 * (1 + H₁ + τ) := by rw [hC7Def]; ring
      linarith
    have hEstimate12 : hC7 * (1 + H₁ + τ) ≤ hC7 * (1 + H₁ + (a * (1 + H₁ + updatedFamily2 + H₂ / (k₂ + 1)) + K₂)) :=
      mul_le_mul_of_nonneg_left       (by linarith) hC7Nonneg
    have hSix2 : hC7 * a * (updatedFamily2 + H₂ / (k₂ + 1)) ≤ c₆ * (updatedFamily2 + H₂ / (k₂ + 1)) :=
      mul_le_mul_of_nonneg_right      hC7A hWNeZero
    have hScaleEstimate2 : hC7 * (1 + a) * b * hgt ≤ growthG2 * hgt := mul_le_mul_of_nonneg_right hC7Bound hp0
    have hEntry2 : hC7 * (1 + H₁ + (a * (1 + H₁ + updatedFamily2 + H₂ / (k₂ + 1)) + K₂)) =
        hC7 * (1 + a + K₂) + hC7 * (1 + a) * b + hC7 * (1 + a) * b * hgt +
          hC7 * a * (updatedFamily2 + H₂ / (k₂ + 1)) := by rw [hH1Def]; ring
    linarith

theorem model_bounds_from_point_selection : SmallHeightPlaceAssembly := by
  intro hVLoc hFAux hDetermined2 G G' hL hComparison2 hData6 hConjEq hSAux3 hNM N Q err hPartitionAux F K _ _ _ _ P t y g k g' H E T
    hC hgen hM hIndexWeightEq hPointMem2 hTH hg' hQ hcard hE
  classical
  have hG : Good G := hL.1
  have hL' : ∀ b, G^[99] b ≤ G' b := hL.2
  obtain ⟨𝓑, P₁, y₁, hS₁, ht₀, hy₀⟩ := hData6 F K P t y g (height2 P) hC hM hIndexWeightEq le_rfl
  have hP0 : 0 ≤ height2 P := height_nonneg8 P
  have hHNonneg : 0 ≤ H := hP0.trans hPointMem2
  obtain ⟨-, -, hGenusLe2, -, -⟩ := hFAux F K 𝓑
  set b := G g with hb
  set r := b + 2 * modelDegreeBound b ^ 2 + 2 with hr
  set g₂ := 2 * b + 2 * modelDegreeBound b ^ 2 + 3 with hg₂
  set a := G g₂ with ha
  set γ := G b with hγ
  set C₂ := a * (1 + b + a * (b + 2) + a * (1 + b + a * (b + 2))) with hC₂
  set hC7 := 2 * a * (1 + a) with hYBadCard
  set c₆ := γ * a + hC7 * a with hC6
  set k₂ := 2 * (k + 1) * c₆ * C₂ with hk₂
  set K₂ := G (g₂ + k₂) with hK₂
  set gb := g₂ + K₂ with hgb
  set hC5 := G gb * (1 + K₂ + K₂ * C₂ + 2 * g₂ * C₂) with hBadCard4
  set β := (8 * g₂ ^ 3 + 8) * a with hβ
  have hGenusB : genus2 F K ≤ b := hGenusLe2.trans hS₁.card_le
  have hb1 : 1 ≤ b := (Nat.zero_le g).trans_lt (self_lt_growth2 hG g)
  have hA7 : 1 ≤ a := (Nat.zero_le g₂).trans_lt (self_lt_growth2 hG g₂)
  have hbg2 : b ≤ g₂ := by omega
  obtain ⟨A1, hC7Bound, A2, hHost, hSumBound32, hFamily7, hFamilyBound2⟩ := model_parameters_le_lift (N :=
      N) (g' := g') hG hL' hg' hb hg₂ ha hγ
    hC₂ hYBadCard
    hC6 hk₂ hK₂ hgb hBadCard4 hβ
  have hS₂ : BoundedSmoothModel 𝓑 P₁ y₁ g₂ ((b : ℝ) * (1 + height2 P)) := boundedSmoothModel_mono_degree hS₁ hbg2
  obtain ⟨errorSubspace, hCountable, hModelBound⟩ := exists_small_error_set_chain_condition hVLoc hComparison2 hC hS₂
      (degreeCompatible_mono2 ht₀ hbg2 le_rfl)
    (degreeCompatible_mono2 hy₀ hbg2 le_rfl) hM.transcendental hA7
  have hErrEncard : errorSubspace.encard ≤ ((β : ℕ) : ℕ∞) := hCountable
  set H₁ : ℝ := (b : ℝ) * (1 + height2 P) with hH₁
  set u : ℝ := 1 + H with hu
  set H₂ : ℝ := (C₂ : ℝ) * u with hH₂
  have hu1 : 1 ≤ u := by linarith
  have hH1Nonneg2 : 0 ≤ H₁ := by positivity
  have hH1Le2 : H₁ ≤ b * u := by rw [hH₁, hu]; gcongr
  have hbC2 : b ≤ C₂ := by
    calc b ≤ 1 + b + a * (b + 2) + a * (1 + b + a * (b + 2)) := by omega
      _ ≤ C₂ := Nat.le_mul_of_pos_left _ hA7
  have hHTwoNonneg : 0 ≤ H₂ := by positivity
  have hH12 : H₁ ≤ H₂ := hH1Le2.trans (by rw [hH₂]; gcongr)
  have hIsBasis : ∀ O ∈ T \ errorSubspace, IsGoodPoint 𝓑 y₁ H₂ O := fun O hO => by
    have h := isBasis_of_shift_chain (hModelBound O hO.2) (hTH O hO.1) (by exact_mod_cast hA7) (by positivity) hHNonneg
      hH1Le2 hH1Nonneg2
    convert h using 1
    rw [hH₂, hC₂]
    push_cast
    ring
  have hBetaG : β + 2 * g₂ * G ((g₂ + 2) ^ 2) ≤ G' (g + k + N g') := by
    linarith [hFamilyBound2, Nat.zero_le (G (gb + N g'))]
  have hBetaA : β + (a + G (gb + N g')) ≤ G' (g + k + N g') := by
    linarith [hFamilyBound2, Nat.zero_le (2 * g₂ * G ((g₂ + 2) ^ 2))]
  have hT1 : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (T \ errorSubspace).encard :=
    lt_encard_diff_of_encard_le hErrEncard hcard hBetaG
  obtain ⟨q, hQLeT, hThreeCases⟩ := exists_admissible_point_family hVLoc hFAux hComparison2 hS₂ (T \ errorSubspace)
    (fun O hO => (hModelBound O hO.2).2.2.2.1) (fun O hO => (hModelBound O hO.2).2.2.1) hT1
  obtain ⟨a₀, a₁, ha01⟩ := Fintype.exists_pair_of_one_lt_card
    (show 1 < Fintype.card 𝓑.Index2 by omega)
  obtain ⟨PowerOfTwoConstraints⟩ := hDetermined2 F K hC 𝓑.D (𝓑.Index2 ⊕ Option (𝓑.Index2 ⊕ Fin r))
  let j : 𝓑.Index2 ↪ Option (𝓑.Index2 ⊕ Fin r) :=
    ⟨fun c => some (Sum.inl c), fun c c' h => by simpa using h⟩
  have ho : (none : Option (𝓑.Index2 ⊕ Fin r)) ∉ Set.range j := by
    rintro ⟨c, hc⟩
    simp [j] at hc
  have hFintypeCard : Fintype.card (Option (𝓑.Index2 ⊕ Fin r)) = Fintype.card 𝓑.Index2 + r + 1 := by
    simp [Fintype.card_option, Fintype.card_sum]
  have hGTwo2 : Fintype.card (Option (𝓑.Index2 ⊕ Fin r)) ≤ g₂ := by
    rw [hFintypeCard]; have := hS₁.card_le; omega
  obtain ⟨n, Φ, 𝒰, S, Ξ, stepLevel, B, hOpenNoetherian, hΦ, h𝒰, hSc, hXiSpec, hXiAux, hCover26, hB, hfin⟩ :=
    hSAux3 F K 𝓑 P₁ y₁ g₂ k₂ H₁ H₂ q (Option (𝓑.Index2 ⊕ Fin r)) PowerOfTwoConstraints j none a₀ a₁ hS₂ hH12
      (fun c => hIsBasis _ (hQLeT c)) hThreeCases hGTwo2 ho ha01
  have hHundredLeTSq : (((a + G (gb + N g')) : ℕ) : ℕ∞) < (T \ errorSubspace).encard :=
    lt_encard_diff_of_encard_le hErrEncard hcard hBetaA
  have hUpperBound : ((G (gb + N g') : ℕ) : ℕ∞) < ((T \ errorSubspace) \ B).encard :=
    lt_encard_diff_of_encard_le (show B.encard ≤ ((a : ℕ) : ℕ∞) from hB) hHundredLeTSq le_rfl
  have hOneLeK2_2 : 1 ≤ K₂ := (Nat.zero_le _).trans_lt (self_lt_growth2 hG _)
  have hH2LeK2 : H₂ ≤ (K₂ : ℝ) * (1 + H₂) := by
    have : (1 : ℝ) ≤ K₂ := by exact_mod_cast hOneLeK2_2
    nlinarith
  obtain ⟨x, z, hx, hEAux, hzMem, hUpper⟩ :=
    hConjEq N Q err hPartitionAux F K P₁ 𝓑.t y₁ 𝓑.D gb g' ((K₂ : ℝ) * (1 + H₂))
    𝓑.Index2 (Option (𝓑.Index2 ⊕ Fin r)) (Fin n) PowerOfTwoConstraints q Φ 𝒰 S ((T \ errorSubspace) \ B) hS₂.model 𝓑.hTrans4
    ⟨hS₂.degree.1.trans (by omega), fun i => (hS₂.degree.2 i).trans (by omega)⟩
    (hS₂.height_le.trans (hH12.trans hH2LeK2)) (fun c => (hIsBasis _ (hQLeT c)).1)
    (by rw [Fintype.card_fin]; omega) (fun f => degreeCompatible_mono2 (hΦ f) (by omega) le_rfl)
    (fun w hw => ⟨(h𝒰 w hw).1, quotOfSize_mono2 (h𝒰 w hw).2 (by omega)⟩) (fun c hc => hSc c hc) hFamily7 hQ hUpperBound
  set errTerm4 := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with hErrTerm
  have hErrTermNonneg : 0 ≤ errTerm4 := le_max_left _ _
  have hSumNonneg26 : 0 ≤ ∑ i, (ht (residueValue (x i) 𝓑.t) + ht (residueValue (x i) y₁)) :=
    Finset.sum_nonneg fun i _ => add_nonneg (ht_nonneg4 _) (ht_nonneg4 _)
  set updatedFamily2 : ℝ := (G gb : ℝ) *
    (1 + K₂ * (1 + H₂) + ∑ i, (ht (residueValue (x i) 𝓑.t) + ht (residueValue (x i) y₁))) /
    (g' + 1) + errTerm4 with hSpecialized
  have hFamilyNonneg : 0 ≤ updatedFamily2 := by positivity
  obtain ⟨hHeightSub2, hDetAux4, hDistO, hRest⟩ := hfin x z updatedFamily2 hFamilyNonneg
    (fun i => ⟨(hx i).1.2, hIsBasis _ (hx i).1.1, (hx i).2.1⟩) hEAux hzMem
    (hUpper Ξ hXiSpec fun i w hw => hCover26 i w (Or.inl hw))
    (hUpper stepLevel hXiAux fun i w hw => hCover26 i w (Or.inr hw))
  have hMemSpan : genus2 F K + 2 * modelDegreeBound (genus2 F K) ^ 2 + 2 ≤
      Fintype.card (Option (𝓑.Index2 ⊕ Fin r)) := by
    have h1 : modelDegreeBound (genus2 F K) ≤ modelDegreeBound b := by
      simp only [modelDegreeBound]; gcongr
    have h2 : modelDegreeBound (genus2 F K) ^ 2 ≤ modelDegreeBound b ^ 2 := Nat.pow_le_pow_left h1 2
    rw [hFintypeCard]; omega
  obtain ⟨P', t', y', hxSpec, hDegBound, hNewModel⟩ :=
    hNM F K 𝓑 y₁ H₂ _ q (Option (𝓑.Index2 ⊕ Fin r)) PowerOfTwoConstraints j none a₀ a₁
    x z hC hS₂.smooth ho hMemSpan (fun i => hIsBasis _ (hx i).1.1) hEAux hDetAux4 hDistO hRest
  have hsx : ∑ i, (ht (residueValue (x i) 𝓑.t) + ht (residueValue (x i) y₁)) ≤ g₂ * (2 * H₂) := by
    calc ∑ i, (ht (residueValue (x i) 𝓑.t) + ht (residueValue (x i) y₁))
        ≤ ∑ _i : Option (𝓑.Index2 ⊕ Fin r), 2 * H₂ := Finset.sum_le_sum fun i _ => by
          have hp := hIsBasis _ (hx i).1.1
          linarith [(hp.2.2 𝓑.t (Or.inl rfl)).2, (hp.2.2 y₁ (Or.inr (Or.inl rfl))).2]
      _ = Fintype.card (Option (𝓑.Index2 ⊕ Fin r)) * (2 * H₂) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g₂ * (2 * H₂) := mul_le_mul_of_nonneg_right (by exact_mod_cast hGTwo2) (by positivity)
  obtain ⟨-, -, -, -, hy1, -, -, hT0Eq, hy0Mem3⟩ := hModelBound (x none) (hx none).1.1.2
  obtain ⟨e1, e2⟩ := model_and_coordinate_height_bounds (a := a) (γ := γ) (Gg := G (genus2 F K)) (hC5 := hC5) (c₆ := c₆)
    (hC7 := hC7)
    (K₂ := K₂) (k₂ := k₂) (C₂ := C₂) (b := b) (g₂ := g₂) (baseConst4 := G gb) (k := k) (g' := g')
    (growthG2 := G' g) (growthGk := G' (g + k)) (by exact_mod_cast hA7) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hP0 hPointMem2 hErrTermNonneg hSumNonneg26
    (by rw [hk₂]; push_cast; ring) (by rw [hBadCard4]; push_cast; ring) (by rw [hYBadCard]; push_cast; ring)
    (by exact_mod_cast (show γ * a ≤ c₆ by omega)) (by exact_mod_cast (show hC7 * a ≤ c₆ by omega))
    (by exact_mod_cast A1) (by exact_mod_cast hC7Bound) (by exact_mod_cast A2) (by exact_mod_cast hHost)
    (by exact_mod_cast hSumBound32) hE rfl rfl hsx rfl hNewModel (by exact_mod_cast hG.1 hGenusB) (hHeightSub2 none) hy1
    hT0Eq hy0Mem3
  exact ⟨⟨P', t', y', hxSpec, hDegBound, e1⟩, x none, (hx none).1.1.1, e2⟩

end ArithmeticResults.Curves2
