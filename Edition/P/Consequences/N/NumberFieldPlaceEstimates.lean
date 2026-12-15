/- Reading edition
Constructs valuation subrings extending finite places and bounds polynomial evaluations
and families of linear combinations at finite and infinite places.
-/

module
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Algebraic.Denominator
public import Mathlib.RingTheory.Localization.Integral
public import P.Consequences.V.ValuationSubringExtension

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.SimultaneousNonintegrality
open NumberField MvPolynomial

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_le_one_of_is_integral5 (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) (x := (⟨x, hx⟩ : 𝓞 F))
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

def FinitePlaceExt2.valuationSubring2 (w : FinitePlace F) : ValuationSubring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_mul] at *
    exact mul_le_one₀ ha (apply_nonneg w b) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (FinitePlace.add_le w a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' x := by
    simp only [Set.mem_setOf_eq, map_inv₀]
    rcases le_total (w x) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)

theorem finite_place_sum_le {ι : Type} (w : FinitePlace F) (s : Finset ι) (g : ι → F) {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ i ∈ s, w (g i) ≤ c) : w (∑ i ∈ s, g i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (FinitePlace.add_le w _ _).trans
      (max_le (hg i (Finset.mem_insert_self i s)) (ih fun j hj => hg j (Finset.mem_insert_of_mem hj)))

theorem exists_valuation_subring_extension {E : Type} [Field E] [Algebra F E] (w : FinitePlace F) :
    ∃ O : ValuationSubring E, ∀ x : F, algebraMap F E x ∈ O ↔ w x ≤ 1 := by
  obtain ⟨O, hO⟩ := DifferentialDescentStatement.exists_valuationSubring_comap_eq (L := E) (FinitePlaceExt2.valuationSubring2 w)
  refine ⟨O, fun x => ?_⟩
  rw [← ValuationSubring.mem_comap, hO]
  rfl

theorem exists_pos_integral_multiple (x : F) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : F) * x) := by
  have hx : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  refine ⟨Algebra.natDenominator x, Nat.pos_of_ne_zero hx.natDenominator_ne_zero, ?_⟩
  simpa [nsmul_eq_mul] using Algebra.isIntegral_natDenominator_smul x

theorem finite_place_eq_one_of_dvd (w : FinitePlace F) {d R : ℕ} (hd : d ∣ R) (hR : w (R : F) = 1) :
    w (d : F) = 1 := by
  obtain ⟨e, rfl⟩ := hd
  have hBasicBound : w (d : F) ≤ 1 := finite_place_le_one_of_is_integral5 w (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (d : ℤ)))
  have he1 : w (e : F) ≤ 1 := finite_place_le_one_of_is_integral5 w (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (e : ℤ)))
  push_cast at hR
  rw [map_mul] at hR
  refine le_antisymm hBasicBound ?_
  calc (1 : ℝ) = w (d : F) * w (e : F) := hR.symm
    _ ≤ w (d : F) * 1 := mul_le_mul_of_nonneg_left he1 (apply_nonneg w _)
    _ = w (d : F) := mul_one _

theorem finite_place_mul_aeval_le_one {k σ : Type} [Field k] [Algebra k F] (w : FinitePlace F) (d : F)
    (c : MvPolynomial σ k) (x : σ → F) (hc : ∀ m, w (d * algebraMap k F (c.coeff m)) ≤ 1) (hx : ∀ l, w (x l) ≤ 1) :
    w (d * aeval x c) ≤ 1 := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine finite_place_sum_le w _ _ zero_le_one fun m _ => ?_
  rw [← mul_assoc, map_mul]
  have hMon : w (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hx l)
  exact mul_le_one₀ (hc m) (apply_nonneg w _) hMon

theorem infinite_place_aeval_le_coeff_sum {k σ : Type} [Field k] [Algebra k F] (v : InfinitePlace F) (c : MvPolynomial σ k)
    (x : σ → F) (hx : ∀ l, v (x l) ≤ 1) : v (aeval x c) ≤ ∑ m ∈ c.support, v (algebraMap k F (c.coeff m)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (AbsoluteValue.sum_le v.1 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← InfinitePlace.coe_apply, map_mul]
  have hMon : v (∏ l ∈ m.support, x l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg v _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg v _) (hx l)
  exact mul_le_of_le_one_right (apply_nonneg v _) hMon

theorem exists_finite_place_dominating_term (w : FinitePlace F) {Θ S : Type} [Fintype Θ] [Nonempty Θ] (f : S → F)
    (a : S → Θ → F) (L : Θ → F) (ha : ∀ s θ, w (a s θ) ≤ 1) (hf : ∀ s, f s = ∑ θ, a s θ * L θ) :
    ∃ θ, ∀ s, w (f s) ≤ w (L θ) := by
  obtain ⟨thetaZero, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨thetaZero, fun s => ?_⟩
  rw [hf s]
  refine finite_place_sum_le w _ _ (apply_nonneg w _) fun θ _ => ?_
  rw [map_mul]
  calc w (a s θ) * w (L θ) ≤ 1 * w (L thetaZero) :=
        mul_le_mul (ha s θ) (hθ₀ θ (Finset.mem_univ θ)) (apply_nonneg w _) zero_le_one
    _ = w (L thetaZero) := one_mul _

theorem exists_infinite_place_dominating_term (v : InfinitePlace F) {Θ S : Type} [Fintype Θ] [Nonempty Θ] (f : S → F)
    (a : S → Θ → F) (L : Θ → F) (B : ℝ) (ha : ∀ s θ, v (a s θ) ≤ B) (hf : ∀ s, f s = ∑ θ, a s θ * L θ) :
    ∃ θ, ∀ s, v (f s) ≤ Fintype.card Θ * B * v (L θ) := by
  obtain ⟨thetaZero, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => v (L θ)) Finset.univ_nonempty
  refine ⟨thetaZero, fun s => ?_⟩
  rw [hf s]
  calc v (∑ θ, a s θ * L θ) ≤ ∑ θ, v (a s θ * L θ) := AbsoluteValue.sum_le v.1 _ _
    _ ≤ ∑ coordSum : Θ, B * v (L thetaZero) := Finset.sum_le_sum fun θ _ => by
        rw [map_mul]
        calc v (a s θ) * v (L θ) ≤ v (a s θ) * v (L thetaZero) :=
              mul_le_mul_of_nonneg_left (hθ₀ θ (Finset.mem_univ θ)) (apply_nonneg v _)
          _ ≤ B * v (L thetaZero) := mul_le_mul_of_nonneg_right (ha s θ) (apply_nonneg v _)
    _ = Fintype.card Θ * B * v (L thetaZero) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end ArithmeticResults.LogCotangent2.SimultaneousNonintegrality
