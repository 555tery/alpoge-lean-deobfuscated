/- Reading edition
Derives scaling laws for lattice sums and ℘, then identifies complex embeddings of
algebraic torsion-point expressions with scaled Fricke function values for compatible
periods.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private noncomputable def latticeScalingEquiv2 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) : M.lattice ≃ L.lattice where
  toFun l := ⟨c * l, (h l).1 l.2⟩
  invFun l := ⟨c⁻¹ * l, (h _).2 (by rw [mul_inv_cancel_left₀ hc]; exact l.2)⟩
  left_inv l := Subtype.ext (by simp [hc])
  right_inv l := Subtype.ext (by simp [hc])

private lemma lattice_G_scale (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (n : ℕ) :
    L.G n = (c ^ n)⁻¹ * M.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (latticeScalingEquiv2 L M c hc h).tsum_eq, ← tsum_mul_left]
  congr 1 with l
  simp [latticeScalingEquiv2, mul_pow]
  ring

private lemma weierstrassP_scale2 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (c * z) = (c ^ 2)⁻¹ * M.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (latticeScalingEquiv2 L M c hc h).tsum_eq,
    ← tsum_mul_left]
  congr 1 with l
  change 1 / (c * z - c * (l : ℂ)) ^ 2 - 1 / (c * (l : ℂ)) ^ 2 =
    (c ^ 2)⁻¹ * (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv]
  ring

private lemma mem_normalized_lattice_iff (Λ : PeriodPair) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (hω : Λ.ω₂ ≠ 0) (x : ℂ) : x ∈ (periodPairOf τ).lattice ↔ Λ.ω₂ * x ∈ Λ.lattice := by
  simp only [PeriodPair.mem_lattice, periodPairOf, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hτ]
    field_simp
    ring
  · rintro ⟨m, n, e⟩
    refine ⟨n, m, mul_left_cancel₀ hω ?_⟩
    rw [← e, hτ]
    field_simp
    ring

open Classical in
noncomputable def algebraicFrickeValue {K L : Type} [Field K] [Field L] [Algebra K L] (k : Fin 3) (p : ℕ)
    (W : WeierstrassCurve K) (P : (W.baseChange L).toAffine.Point) : L :=
  let x := P.xRep 0 + algebraMap K L W.b₂ / 12
  (frickeScale k p : L) * match k with
  | 0 => algebraMap K L W.c₄ * algebraMap K L W.c₆ * x / algebraMap K L W.Δ
  | 1 => algebraMap K L W.c₄ ^ 2 * x ^ 2 / algebraMap K L W.Δ
  | 2 => algebraMap K L W.c₆ * x ^ 3 / algebraMap K L W.Δ

open Classical in
theorem map_algebraicFrickeValue {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve K) (e : (Fin 2 →
    ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsCompatiblePeriodPair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (hΔ : W.Δ ≠ 0) (k : Fin 3) (v : Fin 2 → ZMod p) (hWitness : v ≠ 0) :
    ι (algebraicFrickeValue k p W (e v)) = frickeScale k p * frickeFunction k p v τ := by
  obtain ⟨Λ, ⟨h2, h3⟩, hτ', hx⟩ := hτ
  have hω : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have h := mem_normalized_lattice_iff Λ τ hτ' hω
  have h4 := lattice_G_scale Λ (periodPairOf τ) Λ.ω₂ hω h 4
  have h6 := lattice_G_scale Λ (periodPairOf τ) Λ.ω₂ hω h 6
  have hcFour : ι (algebraMap K L W.c₄) = (Λ.ω₂ ^ 4)⁻¹ * latticeC4 τ := by
    have e : ι (algebraMap K L W.c₄) = 12 * Λ.g₂ := by
      rw [h2, WeierstrassCurve.map_c₄, RingHom.comp_apply]
      ring
    rw [e, PeriodPair.g₂, h4, latticeC4, PeriodPair.g₂]
    ring
  have hSixAux : ι (algebraMap K L W.c₆) = (Λ.ω₂ ^ 6)⁻¹ * latticeC6 τ := by
    have e : ι (algebraMap K L W.c₆) = 216 * Λ.g₃ := by
      rw [h3, WeierstrassCurve.map_c₆, RingHom.comp_apply]
      ring
    rw [e, PeriodPair.g₃, h6, latticeC6, PeriodPair.g₃]
    ring
  have hD : ι (algebraMap K L W.Δ) = ((Λ.ω₂ ^ 4)⁻¹) ^ 3 * latticeDiscriminant τ := by
    have e : ι (algebraMap K L W.Δ) = (W.map (ι.comp (algebraMap K L))).Δ := by
      rw [WeierstrassCurve.map_Δ, RingHom.comp_apply]
    refine mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) ?_
    rw [e, WeierstrassCurve.c_relation, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.comp_apply, hcFour, hSixAux, latticeDiscriminant]
    field_simp
  have hX : ι ((e v).xRep 0) + ι (algebraMap K L W.b₂) / 12 = (Λ.ω₂ ^ 2)⁻¹ * torsionWeierstrassP p v τ := by
    rw [hx v hWitness, sub_add_cancel, torsionWeierstrassP, ← weierstrassP_scale2 Λ (periodPairOf τ) Λ.ω₂ hω h]
    congr 1
    rw [torsionPoint, hτ', ← mul_div_assoc]
    congr 1
    field_simp
  have hk : ((Λ.ω₂ ^ 4)⁻¹) ^ 3 ≠ 0 := by simp [hω]
  fin_cases k
  all_goals
    simp only [algebraicFrickeValue, frickeFunction, map_mul, map_div₀, map_pow, map_natCast, map_add, map_ofNat,
      hcFour, hSixAux, hD, hX]
    congr 1
  · rw [← mul_div_mul_left (latticeC4 τ * latticeC6 τ * torsionWeierstrassP p v τ) (latticeDiscriminant τ) hk]
    congr 1
    field_simp
  · rw [← mul_div_mul_left (latticeC4 τ ^ 2 * torsionWeierstrassP p v τ ^ 2) (latticeDiscriminant τ) hk]
    congr 1
    field_simp
  · rw [← mul_div_mul_left (latticeC6 τ * torsionWeierstrassP p v τ ^ 3) (latticeDiscriminant τ) hk]
    congr 1
    field_simp

end ArithmeticResults
