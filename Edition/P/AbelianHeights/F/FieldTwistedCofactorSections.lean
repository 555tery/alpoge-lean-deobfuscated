/- Reading edition
Builds a correction term combining ε·v^(p−1)·∂v with ∂δ′v and shows it is a
Frobenius-twisted derivation that kills base elements and has bounded pole order on
charts.
-/

module
public import P.AbelianHeights.P.PDerivationChartStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private def frameCorrection (p : ℕ) (𝒟 : DifferentialReductionData g n n' ι B S R K) (ε : R) (δ' : S → K)
    (b : Fin g) (v : S) : K :=
  algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v)

private theorem cofactorSection_isFrobDerivation [hp : Fact p.Prime] [CharP K p] (hCompatible7 : DerivationCarryFormula)
    (𝒟 : DifferentialReductionData g n n' ι B S R K) {ε : R} {δ' : S → K}
    (hDeltaLift : IsPDerivation p 𝒟.red (algebraMap R K ε) δ') (b : Fin g) :
    IsPDerivation p 𝒟.red 0 (frameCorrection p 𝒟 ε δ' b) := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  refine ⟨fun v w => ?_, fun v w => ?_⟩
  · have hc := hCompatible7 p hp.out R K (𝒟.field b) (𝒟.red v) (𝒟.red w)
    simp only [frameCorrection, map_add, hDeltaLift.map_add, map_sub, Derivation.leibniz,
      Derivation.map_algebraMap, smul_eq_mul, hc]
    ring
  · have hPowBound8 : ∀ z : K, 𝒟.field b (z ^ p) = 0 := fun z => by
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    simp only [frameCorrection, map_mul, hDeltaLift.map_mul, map_add, Derivation.leibniz, hPowBound8,
      smul_eq_mul]
    rw [hq, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

private theorem cofactorSection_algebraMap_eq_zero (𝒟 : DifferentialReductionData g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (hDeltaLift : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) (b : Fin g)
    (x : B) : frameCorrection p 𝒟 ε δ' b (algebraMap B S x) = 0 := by
  simp [frameCorrection, 𝒟.hCompat37, hDeltaLift]

private theorem pole_pow_mul_cofactorSection_mem_chart (𝒟 : DifferentialReductionData g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (hDeltaLift : 𝒟.IsCompatiblePDerivationLift p ε δ δ') (b : Fin g) (c : ι) {v : S}
    (hWitness : v ∈ 𝒟.baseAlg c) : 𝒟.pole c ^ n' * frameCorrection p 𝒟 ε δ' b v ∈ 𝒟.chart2 c := by
  have hx := 𝒟.good_of_mem c v hWitness
  rw [frameCorrection, mul_add]
  exact add_mem (mul_mem (pow_mem (𝒟.hPoleMem c) _) (mul_mem (mul_mem
    (Subalgebra.algebraMap_mem _ ε) (pow_mem hx _)) (𝒟.field_mem_chart b c _ hx)))
    (𝒟.pole_mul_field_mem b c (hDeltaLift.poleBound c v hWitness))

theorem exists_frobenius_twisted_correction : WittRelationsReduction := by
  intro hCompatible7 hExp p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ δ' hDeltaLift
  choose γ hγ hDual using fun b => hExp p g n n' ι B S R K K 𝒟 𝒟.red
    (frameCorrection p 𝒟 ε δ' b) (cofactorSection_isFrobDerivation hCompatible7 𝒟 hDeltaLift.isLift b)
    (cofactorSection_algebraMap_eq_zero 𝒟 hDeltaLift.map_algebraMap b)
  have hmem : ∀ a b, γ b a ∈ 𝒟.poleBoundedSubmodule2 n' := fun a b c => by
    obtain ⟨m, u, v, huv, hsum⟩ := 𝒟.dual c a
    rw [hDual b a m u v hsum, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    exact mul_mem (pow_mem (𝒟.good_of_mem c _ (huv i).1) p)
      (pole_pow_mul_cofactorSection_mem_chart 𝒟 hDeltaLift b c (huv i).2)
  refine ⟨fun a => ⟨fun b => γ b a, fun b _ => hmem a b⟩, δ', hDeltaLift, fun v b => ?_⟩
  refine (hγ b v).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [𝒟.field_red]

end ArithmeticCore.AbelianHeights2.SlotRelation
