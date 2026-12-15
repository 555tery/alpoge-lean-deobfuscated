/- Reading edition
Derives an auxiliary bound from arithmetic and relation hypotheses by introducing the
scale factor 5k(d + 1).
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds
public import P.Arithmetic.P.PrimeSelectionByParameterRescaling

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

theorem scaled_bound_of_relation : weightedWittVanishingReduction := by
  intro dimension_bounds hRelation d ι κ _ _ n s k hn hk
  obtain ⟨c, hcDef⟩ : ∃ c : ℕ, c = 5 * k * (d + 1) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcDef]; positivity
  have hKLe : k ≤ c * k := Nat.le_mul_of_pos_left k hc
  obtain ⟨J₀, Q, hC⟩ := hRelation d ι κ n s (c * k) hn (Nat.mul_pos hc hk)
  have hQ : (0 : ℝ) < (Q : ℝ) + J₀ + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + J₀ + 1), by positivity, ?_⟩
  intro F _ _ hd J z r u g τ γ M hLD hz hr hg hM hLeJ
  obtain ⟨hD1, hDistEq⟩ := dimension_bounds F
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + J₀ + 1) * J → ((Q : ℝ) + J₀ + 1) * x ≤ J := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hQ.le
    rwa [← mul_assoc, mul_one_div_cancel hQ.ne', one_mul] at this
  have hLow3 := scale _ hLD
  have hJ1 : (Q : ℝ) + J₀ + 1 ≤ J := by nlinarith
  have hJNonneg : 0 < J := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q), (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  have hOneLeK : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 5 * k * (d + 1) := by rw [hcDef]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hDNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hJLe : J ≤ c * J := by nlinarith
  have hCast5 : ((c * k : ℕ) : ℝ) = c * k := by push_cast; ring
  obtain ⟨p, hp, σ, hSigma, hkp, hnorm, hG⟩ := hC F hd (c * J) z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (by nlinarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)])
    (by
      have : (Q : ℝ) * onePlusLogAbsDiscriminant F ≤ ((Q : ℝ) + J₀ + 1) * onePlusLogAbsDiscriminant F := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      have e : onePlusLogAbsDiscriminant F = 1 + Real.log |(discr F : ℝ)| := rfl
      rw [← e]
      linarith)
    (fun l => by
      refine ⟨?_, ?_⟩
      · have h1 : logHouse (z l) ≤ τ l * J := (hz l).1
        have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact h1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨((hr i).1).trans hKLe, fun a => ?_, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ logHouse ((r i).coeff a) := (hDistEq ((r i).coeff a) 1).2.2.2.1
      have h2 : (Q : ℝ) * logHouse ((r i).coeff a) ≤ J := by
        nlinarith [(Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
      exact h2.trans hJLe)
    (fun j hj => by
      obtain ⟨hg1, hNormBound, hγ⟩ := hg j hj
      have hn1 : integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ d * logHouse (z (u j)) := by
        have := (hDistEq (z (u j)) 1).2.2.2.2.2.2.1
        rwa [hd] at this
      have hHtLe : logHouse (z (u j)) ≤ k * J := by
        nlinarith [(hz (u j)).1, (hz (u j)).2]
      refine ⟨hg1.trans hKLe, ?_, div_nonneg hNormBound hcpos.le, ?_⟩
      · rw [hcR]
        nlinarith [mul_le_mul_of_nonneg_left hHtLe hDNonneg]
      · have e₁ : γ j / c + 1 / ((c * k : ℕ) : ℝ) = (γ j + 1 / k) / c := by
          rw [hCast5]
          field_simp
        have e₂ : (g j : ℝ) * (integerLogHeight (Algebra.norm ℤ (z (u j))) / (c * J)) =
            (g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) / c := by
          field_simp
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hCast5]
      have hkReal : (0 : ℝ) ≤ k := by linarith
      have : (k : ℝ) * J ≤ (c * k) * (c * J) := mul_le_mul (by nlinarith) hJLe hJNonneg.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hSigma, lt_of_le_of_lt hKLe hkp, hnorm, fun G hG' =>
    hG G (ArithmeticCore.UniformSelection.Core.null_mono_of_rescale p _ n hKLe hcpos _ _ γ _ s hG')⟩

end ArithmeticCore.V.QuotientClosure
