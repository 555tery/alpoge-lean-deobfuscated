/- Reading edition
Shows derivations commute with p-th powers and scalars, expresses transformed field
derivations raised to the p-th power through the change matrix, and assembles a transport
law for coordinate changes.
-/

module
public import P.AbelianHeights.P.PDerivationChartStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open DifferentialReductionData

variable {p g n n' : ℕ} {ι B S R K B' S' R' K' : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S'] [CommRing R']
  [CommRing K'] [Algebra B' S'] [Algebra R' K']

private theorem deriv_pow_char_mul [Fact p.Prime] [CharP K' p] (D : Derivation R' K' K')
    (x y : K') : D (x ^ p * y) = x ^ p * D y := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K',
    CharP.cast_eq_zero, zero_smul, smul_zero, add_zero, smul_eq_mul]

private theorem deriv_algebraMap_mul (D : Derivation R' K' K') (r : R') (x : K') :
    D (algebraMap R' K' r * x) = algebraMap R' K' r * D x := by
  rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def]

private theorem sum_mul_sum_comm {α β T : Type} [CommRing T] [Fintype α] [Fintype β]
    (f : α → T) (x : β → T) (q : α → β → T) :
    ∑ i, f i * ∑ a, x a * q i a = ∑ a, x a * ∑ i, f i * q i a := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {𝒟 : DifferentialReductionData g n n' ι B S R K} {TargetDatum : DifferentialReductionData g n n' ι B' S' R' K'}

private theorem field_pow_char_transform [Fact p.Prime] [CharP K' p] (φ : 𝒟.Morphism2 TargetDatum) (c : Fin g)
    (z : K) : TargetDatum.field c (φ.onFun z) ^ p =
      ∑ a, algebraMap R' K' (φ.matrix c a) ^ p * φ.onFun (𝒟.field a z) ^ p := by
  rw [φ.mapScalar, sum_pow_char]
  simp [Algebra.smul_def, mul_pow]

private theorem frame_coeff_eq_zero [Fact p.Prime] [CharP K' p] (𝒟 : DifferentialReductionData g n n' ι B S R K)
    (ρ : S →+* K') (X : Fin g → K') (hX : ∀ v, ∑ a, ρ (𝒟.baseDeriv a v) ^ p * X a = 0)
    (a : Fin g) : X a = 0 := by
  obtain ⟨m, u, v, -, hd⟩ := 𝒟.dual 𝒟.origin a
  have key : X a = ∑ i, ρ (u i) ^ p * ∑ b, ρ (𝒟.baseDeriv b (v i)) ^ p * X b := by
    simp_rw [Finset.mul_sum, ← mul_assoc, ← mul_pow, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← sum_pow_char, ← map_sum, hd]
    simp [apply_ite ρ, ite_pow, (Fact.out : p.Prime).ne_zero]
  rw [key]
  simp [hX]

theorem coordinate_change_transport_holds : FrameTwistReduction := by
  intro hTE p _ g n n' ι B S R K B' S' R' K' I _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒟 TargetDatum φ ε δ ϖ ε' δ'
    basePoint10 t w hϖ hφ hε hδ a
  choose derivAt2 hlift hLiftEq29 using hϖ
  obtain ⟨η, hη, hEtaEstimate2, hEtaAux9, hEtaSpec5⟩ := hφ
  let h : S → K' := fun v =>
    algebraMap R' K' w * η v - ∑ i, algebraMap R' K' (t i) * φ.onFun (derivAt2 i v)
  have hInitial : IsPDerivation p (φ.onFun.comp 𝒟.red) 0 h := by
    have := (hη.const_mul2 (algebraMap R' K' w)).sub2 (IsPDerivation.sum2 Finset.univ
      (fun i => algebraMap R' K' (t i)) _ _ fun i _ => (hlift i).isLift.map φ.onFun)
    convert this using 1
    simp only [φ.mapAlgebraMap, ← map_mul, ← map_sum, hε, sub_self]
  have hB : ∀ b, h (algebraMap B S b) = 0 := fun b => by
    simp only [h, hEtaEstimate2, (hlift _).map_algebraMap, φ.mapAlgebraMap, ← map_mul, ← map_sum,
      hδ, sub_self]
  obtain ⟨γ, hExp, hCoeffBound⟩ := hTE p g n n' ι B S R K K' 𝒟 (φ.onFun.comp 𝒟.red) h hInitial hB
  have hγ : γ a ∈ TargetDatum.poleBoundedSubmodule2 n := fun c => by
    obtain ⟨m, u, v, huv, hd⟩ := 𝒟.dual c a
    rw [hCoeffBound a m u v hd, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    refine mul_mem (pow_mem (φ.mapMem2 c _ (𝒟.good_of_mem c _ (huv i).1)) p) ?_
    simp only [h, mul_sub, Finset.mul_sum, mul_left_comm (TargetDatum.pole c ^ n)]
    refine sub_mem (mul_mem (algebraMap_mem _ _) (hEtaAux9 c _ (huv i).2))
      (Subalgebra.sum_mem _ fun j _ => mul_mem (algebraMap_mem _ _) ?_)
    rw [← φ.mapInv, ← map_pow, ← map_mul]
    exact φ.mapMem2 c _ ((hlift j).poleBound c _ (huv i).2)
  have hx : ∀ v a', φ.onFun.comp 𝒟.red (𝒟.baseDeriv a' v) = φ.onFun (𝒟.field a' (𝒟.red v)) :=
    fun v a' => by rw [RingHom.comp_apply, 𝒟.field_red]
  have hε' : ∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.onBase2 (ε i)) =
      algebraMap R' K' w * algebraMap R' K' ε' := by
    simp only [← map_mul, ← map_sum, hε]
  have key : ∀ v b, ∑ a', φ.onFun.comp 𝒟.red (𝒟.baseDeriv a' v) ^ p *
      (algebraMap R' K' w * ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (basePoint10 c : Fin g → K') b -
        ∑ i, algebraMap R' K' (t i) *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        TargetDatum.field b (γ a')) = 0 := by
    intro v b
    simp only [hx]
    have e1 : TargetDatum.field b (h v) = algebraMap R' K' w * TargetDatum.field b (η v) -
        ∑ i, algebraMap R' K' (t i) * TargetDatum.field b (φ.onFun (derivAt2 i v)) := by
      simp only [h, map_sub, map_sum, deriv_algebraMap_mul]
    have e2 : TargetDatum.field b (h v) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p * TargetDatum.field b (γ a') := by
      rw [hExp v, map_sum]
      simp only [deriv_pow_char_mul, hx]
    have e3 : ∀ i, TargetDatum.field b (φ.onFun (derivAt2 i v)) + algebraMap R' K' (φ.onBase2 (ε i)) *
        φ.onFun (𝒟.red v) ^ (p - 1) * TargetDatum.field b (φ.onFun (𝒟.red v)) =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) := by
      intro i
      rw [φ.mapScalar, φ.mapScalar]
      simp only [Algebra.smul_def, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      have := congrArg φ.onFun (hLiftEq29 i v d)
      simp only [map_add, map_mul, map_pow, map_sum, φ.mapAlgebraMap] at this
      simp only [mul_left_comm _ (algebraMap R' K' (φ.matrix b d)), ← Finset.mul_sum]
      linear_combination algebraMap R' K' (φ.matrix b d) * this
    have hArithmeticEq : ∑ i, algebraMap R' K' (t i) * TargetDatum.field b (φ.onFun (derivAt2 i v)) =
        ∑ i, algebraMap R' K' (t i) * ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d) -
        (∑ i, algebraMap R' K' (t i) * algebraMap R' K' (φ.onBase2 (ε i))) *
          (φ.onFun (𝒟.red v) ^ (p - 1) * TargetDatum.field b (φ.onFun (𝒟.red v))) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← e3 i]; ring
    have hEstimate12 : ∑ c, TargetDatum.field c (φ.onFun (𝒟.red v)) ^ p * (basePoint10 c : Fin g → K') b =
        ∑ a', φ.onFun (𝒟.field a' (𝒟.red v)) ^ p *
          ∑ c, algebraMap R' K' (φ.matrix c a') ^ p * (basePoint10 c : Fin g → K') b := by
      simp only [field_pow_char_transform, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hRelBound := sum_mul_sum_comm (fun i => algebraMap R' K' (t i))
      (fun a' => φ.onFun (𝒟.field a' (𝒟.red v)) ^ p)
      fun i a' => ∑ d, algebraMap R' K' (φ.matrix b d) * φ.onFun ((ϖ i a' : Fin g → K) d)
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (algebraMap R' K' w),
      ← Finset.mul_sum]
    linear_combination hRelBound + e2 - e1 + hArithmeticEq - (φ.onFun (𝒟.red v) ^ (p - 1) *
      TargetDatum.field b (φ.onFun (𝒟.red v))) * hε' - algebraMap R' K' w * hEtaSpec5 v b -
      algebraMap R' K' w * hEstimate12
  refine ⟨⟨γ a, hγ⟩, ?_⟩
  ext b
  have hX := frame_coeff_eq_zero 𝒟 _ _ (key · b) a
  simp only [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, Algebra.smul_def, map_pow,
    Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply,
    Morphism2.push, SetLike.mk_smul_mk, derivVector, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_add, Pi.add_apply]
  linear_combination hX

end ArithmeticCore.AbelianHeights2.SlotRelation
