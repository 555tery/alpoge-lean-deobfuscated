/- Reading edition
Constructs a monotone multiplicative filtration of chart polynomials from coefficient
bounds involving total weight and row penalties, and computes levels for constants and
variables.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open MvPolynomial WittAuxiliary

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem shiftedExponent_add {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b₁ b₂ : Fin s × Fin m →₀ ℕ) :
    coefficientFiltrationLevel p g α i₀ (x + y) (b₁ + b₂) = coefficientFiltrationLevel p g α i₀ x b₁ + coefficientFiltrationLevel p g α i₀ y b₂ := by
  simp only [coefficientFiltrationLevel, map_add, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  ring

theorem shifted_weight_eq_add_sub {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x y : ℤ) (b : Fin s × Fin m →₀ ℕ) :
    coefficientFiltrationLevel p g α i₀ y b = coefficientFiltrationLevel p g α i₀ x b + (y - x) := by
  simp only [coefficientFiltrationLevel]
  ring

theorem shifted_exponent_zero {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) :
    coefficientFiltrationLevel p g α i₀ x (0 : Fin s × Fin m →₀ ℕ) = x := by
  simp [coefficientFiltrationLevel]

theorem coeff_single_one {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (v : Fin s × Fin m) :
    coefficientFiltrationLevel p g α i₀ x (Finsupp.single v 1) =
      x - α * (((v.2 : ℕ) + 1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) +
        (chartRowPenalty g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp [coefficientFiltrationLevel, Finsupp.weight_apply, Finsupp.sum_single_index, chartVariableWeight, rowPrimePowerWeight]

def chartCoefficientSubgroup {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtrationScore K R s H) (m g α : ℕ) (i₀ : Fin s)
    (x : ℤ) : AddSubgroup (ChartPolynomial R s m) where
  carrier := {Q | HasChartCoefficientBound p K Φ g α i₀ x Q}
  zero_mem' := by
    intro b
    have e : (0 : ChartPolynomial R s m).coeff b = 0 := by simp
    exact ⟨fun _ => e, by rw [e]; exact zero_mem _⟩
  add_mem' := by
    intro Q₁ Q₂ h₁ h₂ b
    have e : (Q₁ + Q₂).coeff b = Q₁.coeff b + Q₂.coeff b := by simp
    refine ⟨fun h => by rw [e, (h₁ b).1 h, (h₂ b).1 h, add_zero], ?_⟩
    rw [e]
    exact add_mem (h₁ b).2 (h₂ b).2
  neg_mem' := by
    intro Q h b
    have e : (-Q).coeff b = -Q.coeff b := by simp
    refine ⟨fun hb => by rw [e, (h b).1 hb, neg_zero], ?_⟩
    rw [e]
    exact neg_mem (h b).2

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtrationScore K R s H) (m g α : ℕ) (i₀ : Fin s)

theorem mem_chart_coefficient_subgroup (x : ℤ) (Q : ChartPolynomial R s m) :
    Q ∈ chartCoefficientSubgroup (p := p) Φ m g α i₀ x ↔ HasChartCoefficientBound p K Φ g α i₀ x Q :=
  Iff.rfl

theorem constant_mem_chart_subgroup (D : ℕ) (r : R) (hr : r ∈ Φ.F D) :
    (C r : ChartPolynomial R s m) ∈ chartCoefficientSubgroup (p := p) Φ m g α i₀ D := by
  rw [mem_chart_coefficient_subgroup]
  intro b
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    rw [shifted_exponent_zero]
    exact ⟨fun h' => absurd h' (by omega), by simpa using hr⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem variable_mem_chart_subgroup (v : Fin s × Fin m) :
    (X v : ChartPolynomial R s m) ∈ chartCoefficientSubgroup (p := p) Φ m g α i₀
      ((α * ((v.2 : ℕ) + 1) - chartRowPenalty g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)) := by
  rw [mem_chart_coefficient_subgroup]
  intro b
  rw [coeff_X']
  split_ifs with h
  · subst h
    have e : coefficientFiltrationLevel p g α i₀ ((α * ((v.2 : ℕ) + 1) - chartRowPenalty g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        (Finsupp.single v 1) = 0 := by
      rw [coeff_single_one]
      ring
    rw [e]
    exact ⟨fun h' => absurd h' (lt_irrefl 0), by simpa using Φ.one⟩
  · exact ⟨fun _ => rfl, zero_mem _⟩

theorem chart_coefficient_subgroup_monotone : Monotone (chartCoefficientSubgroup (p := p) Φ m g α i₀) := by
  intro x y hxy Q hQ
  rw [mem_chart_coefficient_subgroup] at hQ ⊢
  intro b
  have e := shifted_weight_eq_add_sub (p := p) g α i₀ x y b
  exact ⟨fun h => (hQ b).1 (by omega),
    Φ.mono (by omega : (coefficientFiltrationLevel p g α i₀ x b).toNat ≤ (coefficientFiltrationLevel p g α i₀ y b).toNat) (hQ b).2⟩

theorem mul_mem_chart_coefficient_subgroup {x y : ℤ} {a b : ChartPolynomial R s m} (ha : a ∈ chartCoefficientSubgroup (p := p) Φ m g α i₀ x)
    (hb : b ∈ chartCoefficientSubgroup (p := p) Φ m g α i₀ y) : a * b ∈ chartCoefficientSubgroup (p := p) Φ m g α i₀ (x + y) := by
  rw [mem_chart_coefficient_subgroup] at ha hb ⊢
  intro c
  rw [MvPolynomial.coeff_mul]
  have key : ∀ q : (Fin s × Fin m →₀ ℕ) × (Fin s × Fin m →₀ ℕ), q.1 + q.2 = c → (coefficientFiltrationLevel p g α i₀ (x + y) c < 0 → a.coeff q.1 * b.coeff q.2 = 0) ∧
      a.coeff q.1 * b.coeff q.2 ∈ Φ.F (coefficientFiltrationLevel p g α i₀ (x + y) c).toNat := by
    rintro ⟨c₁, c₂⟩ hq
    dsimp only at hq ⊢
    subst hq
    rw [shiftedExponent_add]
    by_cases h₁ : coefficientFiltrationLevel p g α i₀ x c₁ < 0
    · rw [(ha c₁).1 h₁, zero_mul]
      exact ⟨fun _ => rfl, zero_mem _⟩
    by_cases h₂ : coefficientFiltrationLevel p g α i₀ y c₂ < 0
    · rw [(hb c₂).1 h₂, mul_zero]
      exact ⟨fun _ => rfl, zero_mem _⟩
    refine ⟨fun h => absurd h (by omega), ?_⟩
    have e : (coefficientFiltrationLevel p g α i₀ x c₁ + coefficientFiltrationLevel p g α i₀ y c₂).toNat =
        (coefficientFiltrationLevel p g α i₀ x c₁).toNat + (coefficientFiltrationLevel p g α i₀ y c₂).toNat := by omega
    rw [e]
    exact Φ.mul (ha c₁).2 (hb c₂).2
  exact ⟨fun h => Finset.sum_eq_zero fun q hq => (key q (by simpa using hq)).1 h,
    Submodule.sum_mem _ fun q hq => (key q (by simpa using hq)).2⟩

def chartPolynomialFiltration : Filtration2 (ChartPolynomial R s m) where
  F := chartCoefficientSubgroup (p := p) Φ m g α i₀
  one := by
    simpa using constant_mem_chart_subgroup (p := p) Φ m g α i₀ 0 1 Φ.one
  mul := mul_mem_chart_coefficient_subgroup (p := p) Φ m g α i₀

theorem chartFiltration : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], ChartPolynomialFiltrationProperties p K := by
  intro p _ K _ _ s H m g α R _ _ Φ i₀
  exact ⟨chartPolynomialFiltration (p := p) Φ m g α i₀, chart_coefficient_subgroup_monotone (p := p) Φ m g α i₀, fun x Q => Iff.rfl,
    fun D r hr => constant_mem_chart_subgroup (p := p) Φ m g α i₀ D r hr, fun v => variable_mem_chart_subgroup (p := p) Φ m g α i₀ v⟩

end ArithmeticCore.UniformSelection.AuxVar
