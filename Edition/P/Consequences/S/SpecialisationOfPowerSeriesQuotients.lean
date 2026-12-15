/- Reading edition
Shows ring homomorphisms commute with evaluation of integer polynomials and deduces that
power series with given constant terms, together with polynomial quotients by a
nonvanishing denominator, specialise to their constant values.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open MvPolynomial ArithmeticCore.V.Vojta

private lemma map_eval2_intCast {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : τ → A)
    (p : MvPolynomial τ ℤ) :
    φ (eval₂ (Int.castRingHom A) v p) = eval₂ (Int.castRingHom B) (fun i => φ (v i)) p := by
  rw [eval₂_comp_left, RingHom.ext_int (φ.comp (Int.castRingHom A)) (Int.castRingHom B)]
  rfl

theorem specialises_powerSeries_quotients {ι κ σ F : Type} [Field F] (w : ι → MvPowerSeries σ F)
    (x : ι → F) (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i) (P : κ → MvPolynomial ι ℤ)
    (P₀ : MvPolynomial ι ℤ) (h₀ : aeval x P₀ ≠ 0) :
    Specialises2
      (Sum.elim (fun i => algebraMap (MvPowerSeries σ F) (FractionRing (MvPowerSeries σ F)) (w i))
        fun j => algebraMap (MvPowerSeries σ F) (FractionRing (MvPowerSeries σ F)) (aeval w (P j)) /
          algebraMap (MvPowerSeries σ F) (FractionRing (MvPowerSeries σ F)) (aeval w P₀))
      (Sum.elim x fun j => aeval x (P j) / aeval x P₀) := by
  set s : MvPowerSeries σ F := aeval w P₀ with hsDef2
  have hc : ∀ p : MvPolynomial ι ℤ, MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
    intro p
    simp only [aeval_def, algebraMap_int_eq,
      RingHom.ext_int (algebraMap ℤ (MvPowerSeries σ F)) (Int.castRingHom _)]
    exact (map_eval2_intCast MvPowerSeries.constantCoeff w p).trans
      (congrArg (fun y => eval₂ (Int.castRingHom F) y p) (funext hw0))
  have hcs : MvPowerSeries.constantCoeff s ≠ 0 := by rw [hc]; exact h₀
  have hs0 : s ≠ 0 := fun h => hcs (by rw [h, map_zero])
  have hsK : algebraMap _ (FractionRing (MvPowerSeries σ F)) s ≠ 0 := fun h =>
    hs0 (IsFractionRing.to_map_eq_zero_iff.1 h)
  set L := Localization.Away s
  have hle : Submonoid.powers s ≤ nonZeroDivisors (MvPowerSeries σ F) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hs0
  let φ : L →+* F := IsLocalization.Away.lift s (g := MvPowerSeries.constantCoeff) (Ne.isUnit hcs)
  let ψ : L →+* FractionRing (MvPowerSeries σ F) :=
    IsLocalization.Away.lift s (g := algebraMap _ (FractionRing (MvPowerSeries σ F)))
      (Ne.isUnit hsK)
  have hψ : Function.Injective ψ := by
    refine (IsLocalization.lift_injective_iff _).2 fun a b => ?_
    rw [(IsLocalization.injective L hle).eq_iff,
      (IsFractionRing.injective (MvPowerSeries σ F) _).eq_iff]
  let q : κ → L := fun j =>
    IsLocalization.mk' L (aeval w (P j)) (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)
  let v : ι ⊕ κ → L := Sum.elim (fun i => algebraMap _ L (w i)) q
  have hSumCoord : (fun t => ψ (v t)) =
      Sum.elim (fun i => algebraMap _ (FractionRing (MvPowerSeries σ F)) (w i))
        fun j => algebraMap _ (FractionRing (MvPowerSeries σ F)) (aeval w (P j)) /
          algebraMap _ (FractionRing (MvPowerSeries σ F)) s := by
    funext t
    rcases t with i | j
    · exact IsLocalization.lift_eq _ _
    · refine (IsLocalization.lift_mk'_spec _ _ _ _).2 ?_
      exact (mul_div_cancel₀ _ hsK).symm
  have hPhiEq2 : (fun t => φ (v t)) = Sum.elim x fun j => aeval x (P j) / aeval x P₀ := by
    funext t
    rcases t with i | j
    · exact (IsLocalization.lift_eq _ _).trans (hw0 i)
    · refine (IsLocalization.lift_mk'_spec _ _ _ _).2 ?_
      change MvPowerSeries.constantCoeff (aeval w (P j)) =
        MvPowerSeries.constantCoeff s * (aeval x (P j) / aeval x P₀)
      rw [hc, hsDef2, hc, mul_div_cancel₀ _ h₀]
  intro f hf
  simp only [aeval_def, algebraMap_int_eq] at hf hPhiEq2 ⊢
  have hf' : eval₂ (Int.castRingHom L) v f = 0 :=
    hψ (by rw [map_eval2_intCast, hSumCoord, map_zero]; exact hf)
  rw [← hPhiEq2, ← map_eval2_intCast, hf', map_zero]

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
