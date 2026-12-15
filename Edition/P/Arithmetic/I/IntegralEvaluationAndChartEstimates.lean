/- Reading edition
Combines projection, chart and diagonal estimates using compatibility of integral
evaluation with field inclusion and extension of vanishing to the generated ideal.
-/

module
public import P.Arithmetic.N.NormHeightBoundAssembly

public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V.Vojta
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

private theorem bounded_mono168 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simpa [support_one] using Nat.one_le_two_pow⟩

private theorem double_le_growth_function {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + b ≤ G b := by
  have h : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem lD_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ onePlusLogAbsDiscriminant F := by
  have h : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold onePlusLogAbsDiscriminant
  linarith

private theorem aeval_coe_eq_zero_iff {F ι : Type} [Field F] [NumberField F] (x : ι → 𝓞 F)
    (q : MvPolynomial ι ℤ) : aeval (fun l ↦ (x l : F)) q = 0 ↔ aeval x q = 0 := by
  rw [show (fun l ↦ (x l : F)) = algebraMap (𝓞 F) F ∘ x from rfl, aeval_algebraMap_apply]
  exact map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)

private theorem vanishes_on_span_of_vanishes_on_set {ι R : Type} [CommRing R] {S : Set (MvPolynomial ι ℤ)} {x : ι → R}
    (h : IsCommonZero2 S x) : ArithmeticCore.FrobeniusProjectiveFiltration.VanishesOnIdeal3 (Ideal.span S) x := fun _ hq ↦
  RingHom.mem_ker.mp (Ideal.span_le.mpr (fun q hq ↦ RingHom.mem_ker.mpr (h q hq)) hq)

theorem estimate_of_projection_chart_diagonal : generalNormBoundStep := by
  classical
  intro _ G G' hL proj chart2 diag ι ι' _ _ S u g hcard hS F _ _ hF J γ x t τ hIndexJ hZeroTerm hh hγ hM
  have hG := hL.1
  have auxiliaryBlockCompatibility : id ≤ G := fun b ↦ (Nat.le_add_right b b).trans (double_le_growth_function hG b)
  have hle : ∀ n, g ≤ G^[n] g := fun n ↦ Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility n g
  have hg0 : 0 < g := (Fintype.card_pos_iff.mpr ⟨u⟩).trans_le (by omega)
  have hCardCast : card ι + card (ι ⊕ ι') ≤ G g := by
    rw [Fintype.card_sum]; exact le_trans (by omega) (double_le_growth_function hG g)
  obtain ⟨S', D', hS', hD', hzero', hne', lift⟩ := proj ι (ι ⊕ ι') Sum.inl F (G g) S 1 _ hCardCast
    (fun q hq ↦ bounded_mono168 (hle 1) (hS q hq)) (bounded_one _) hZeroTerm (by simp)
  obtain ⟨𝒟, hsize, hVanishAux⟩ := chart2 ι F (G (G g)) S' D' (fun l ↦ (x l : F))
    (le_trans (by omega) (hle 2)) hS' hD' hzero' hne'
  have hG' : (G (G (G (G g))) : ℝ) ≤ G' g := by
    exact_mod_cast (Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility (by norm_num : 4 ≤ 99) g).trans (hL.2 g)
  have hD0 := lD_nonneg F
  have hJNonneg : 0 ≤ J := (mul_nonneg (Nat.cast_nonneg _) hD0).trans hIndexJ
  have hg3 : (g : ℝ) ≤ G (G (G g)) := by exact_mod_cast hle 3
  have hMult : hasFrobeniusFactor (Set.range 𝒟.rel) 𝒟.E u (G (G (G g))) τ γ := by
    have up : ∀ (p : ℕ) [Fact p.Prime] (y : CoordinateFamily p ι (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)),
        isNondegenerateWittPoint (Set.range 𝒟.rel) 𝒟.E y → ∃ z : CoordinateFamily p (ι ⊕ ι')
            (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p),
          ArithmeticCore.FrobeniusProjectiveFiltration.VanishesOnIdeal3 (Ideal.span S) z ∧ z ∘ Sum.inl = y := by
      intro p _ y hy
      have hE : aeval y 𝒟.E ≠ 0 := fun h ↦ hy.2 (by rw [h, WittVector.zero_coeff])
      have hD2 : (aeval y D').coeff 0 ≠ 0 := by
        obtain ⟨c, hc⟩ := hVanishAux.dvd
        intro h
        apply hy.2
        rw [hc, map_mul, WittVector.mul_coeff_zero, h, zero_mul]
      obtain ⟨z, hz, rfl⟩ := lift p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) y ⟨hVanishAux.inside _ y hy.1 hE, hD2⟩
      exact ⟨z, vanishes_on_span_of_vanishes_on_set hz.1, rfl⟩
    intro p _ hp y hy
    obtain ⟨z, hz, rfl⟩ := up p y hy
    have hgp : g < p := (hle 3).trans_lt hp
    obtain ⟨P, R, hPWeight, hP, hR, hP0, hPR⟩ := hM p hgp z hz
    have mono : ∀ Q, Q ∈ weightAtMost p (fun _ : ι ↦ 2) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 g →
        Q ∈ weightAtMost p (fun _ : ι ↦ 2) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) 1 (G (G (G g))) :=
      fun _ hQ ↦ mem_weightAtMost_iff.2 fun a ha ↦ (mem_weightAtMost_iff.1 hQ a ha).trans hg3
    refine ⟨P, R, hPWeight, mono P hP, mono R hR, hP0, fun y' hy' ↦ ?_⟩
    obtain ⟨z', hz', rfl⟩ := up p y' hy'
    exact hPR z' hz'
  have key := diag ι 𝒟 u _ hsize F (hF.trans (by exact_mod_cast hle 3)) J γ x τ
    ((mul_le_mul_of_nonneg_right hG' hD0).trans hIndexJ)
    (fun q hq ↦ (aeval_coe_eq_zero_iff x q).1 (hVanishAux.zero q hq))
    (fun h ↦ hVanishAux.ne_zero ((aeval_coe_eq_zero_iff x _).2 h))
    (fun l ↦ ⟨(hh l).1, (hh l).2.trans hg3⟩) hγ hMult
  refine key.trans_le (mul_le_mul_of_nonneg_right ?_ hJNonneg)
  gcongr

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
