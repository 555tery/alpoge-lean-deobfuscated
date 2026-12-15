/- Reading edition
Uses the action of cyclotomic automorphisms on roots of unity and triangular coefficients
to transport double Fourier expansions under diagonal conjugation.
-/

module

public import P.AdditionalResults.E.EquivariantDoubleQExpansion
public import P.Consequences.B.BivariateQExpansionUniquenessAndShiftPart2

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail
    exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}

private lemma zetaP_pow_p : zetaP p ^ p = 1 := by
  apply Subtype.ext
  have h : (p • (1 : ZMod p)) = 0 := by simp
  change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1
  rw [← AddChar.map_nsmul_eq_pow, h, AddChar.map_zero_eq_one]

private lemma zetaP_pow_mod (n : ℕ) : zetaP p ^ n = zetaP p ^ (n % p) := by
  conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, zetaP_pow_p, one_pow, one_mul]

private lemma galois_zetaP_pow (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) {s : ZMod p}
    (hσ : σ (zetaP p) = zetaP p ^ s.val) (b : ZMod p) :
    σ (zetaP p ^ b.val) = zetaP p ^ (s * b).val := by
  rw [map_pow, hσ, ← pow_mul, ZMod.val_mul, ← zetaP_pow_mod]

private lemma IsAdmissibleData.triangularCoeff_conj_diag {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
    {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p} (H : IsAdmissibleData t N₀ m₀ c F)
    (hψ : ψ.IsAdmissible13 t) {s : ZMod p} (hs : s ≠ 0) (a : ℤ) (b : ZMod p) (d : ℤ) :
    triangularCoeff c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (s * b) d =
      triangularCoeff c ψ a b d := by
  have hconj := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.2
  let u : GL (Fin 2) (ZMod p) := ⟨!![1, 0; 0, s⁻¹], !![1, 0; 0, s], by
    simp [Matrix.one_fin_two, inv_mul_cancel₀ hs], by simp [Matrix.one_fin_two, mul_inv_cancel₀ hs]⟩
  have hTriangle : upperTriangular a (s * b) d = !![1, 0; 0, s⁻¹] * upperTriangular a b d * !![1, 0; 0, s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperTriangular] <;> field_simp
  rw [triangularCoeff, triangularCoeff, hTriangle]
  exact hconj u _ _

private lemma IsAdmissibleData.truncatedSeries_map_galois {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p}
    {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p} (H : IsAdmissibleData t N₀ m₀ c F)
    (hψ : ψ.IsAdmissible13 t) (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (zetaP p) = zetaP p ^ s.val) :
    MvPowerSeries.map σ.toRingHom (truncatedSeries c ψ m₀) =
      truncatedSeries c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ := by
  simp only [truncatedSeries, map_prod]
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  refine Fintype.prod_equiv (Equiv.mulLeft₀ s hs) _ _ fun b => ?_
  have hb : s * b = 0 ↔ b = 0 := by simp [hs]
  simp only [Equiv.mulLeft₀_apply, hb, H.triangularCoeff_conj_diag hψ hs]
  split_ifs
  · exact map_one _
  · rw [← galois_zetaP_pow σ hσ b]
    simp [MvPowerSeries.map_X, MvPowerSeries.map_C]

theorem IsAdmissibleData.doubleQExpansion_map_galois (H : IsAdmissibleData t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.IsAdmissible13 t)
    {A : ℕ}
    (σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (zetaP p) = zetaP p ^ s.val) {S S' : MvPowerSeries (Fin 2) (cyclotomicIntegers p)}
    (hS : HasDoubleQExpansion A (modularRatio c ψ m₀ N₀) S)
    (hS' : HasDoubleQExpansion A (modularRatio c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀) S') :
    MvPowerSeries.map σ.toRingHom S = S' := by
  have hbdd : ∃ k : ℕ, ∀ φ : LevelSubspace p, φ.IsAdmissible13 t → ∀ i, secondCuspOrder i c φ m₀ N₀ ≤ (A + k : ℕ) := by
    obtain ⟨B, hB⟩ := (Set.finite_range
      fun x : LevelSubspace p × Fin 2 => secondCuspOrder x.2 c x.1 m₀ N₀).bddAbove
    refine ⟨B.toNat, fun φ _ i => ?_⟩
    have h := hB ⟨(φ, i), rfl⟩
    simp only at h
    omega
  obtain ⟨k, hk⟩ := hbdd
  obtain ⟨G, hG, hGSpec15⟩ := H.exists_galois_series ht hk
  have hψ' : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : LevelSubspace p).IsAdmissible13 t := hψ.conj hs
  have h₁ := (hS.mul_diagonal_monomial k).unique2 (hG ψ hψ)
  have h₂ := (hS'.mul_diagonal_monomial k).unique2 (hG _ hψ')
  have h₃ := congrArg (MvPowerSeries.map σ.toRingHom) h₁
  rw [map_mul, map_mul, H.truncatedSeries_map_galois hψ σ hs hσ, hGSpec15 σ s hs hσ ψ hψ, ← h₂,
    MvPowerSeries.map_monomial, map_one] at h₃
  ext1 e
  have h₄ := congrArg
    (MvPowerSeries.coeff (Finsupp.single 0 k + Finsupp.single 1 k + e)) h₃
  simpa only [MvPowerSeries.coeff_add_monomial_mul, one_mul] using h₄

end LargeGaloisImages.E
