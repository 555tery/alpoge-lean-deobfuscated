/- Reading edition
Shows that finite exponential sums on integer tuples include constants and individual
coordinate powers and are closed under addition and multiplication.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

section HeightBounds10

variable {K : Type} [Field K] {k : ℕ}

private lemma pow_product_mul (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    unitMonomial2 (γ * δ) n = unitMonomial2 γ n * unitMonomial2 δ n := by
  simp only [unitMonomial2, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private lemma pow_product_mul_single (i : Fin k) (μ : Kˣ) (n : Fin k → ℤ) :
    unitMonomial2 (Pi.mulSingle i μ) n = μ ^ n i := by
  unfold unitMonomial2
  rw [Fintype.prod_eq_single i fun l hl => by simp [Pi.mulSingle_eq_of_ne hl]]
  simp

private lemma pow_product_one (n : Fin k → ℤ) : unitMonomial2 (1 : Fin k → Kˣ) n = 1 := by
  simp [unitMonomial2]

private lemma is_exponential_sum_const (c : K) : IsExponentialSum (fun _ : Fin k → ℤ => c) :=
  ⟨1, fun _ => c, fun _ => 1, fun n => by simp [exponentialSum, pow_product_one]⟩

private lemma is_exponential_sum_coord_zpow (i : Fin k) (μ : Kˣ) :
    IsExponentialSum (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K)) :=
  ⟨1, fun _ => 1, fun _ => Pi.mulSingle i μ, fun n => by simp [exponentialSum, pow_product_mul_single]⟩

private lemma is_exponential_sum_add {f g : (Fin k → ℤ) → K} (hf : IsExponentialSum f)
    (hg : IsExponentialSum g) : IsExponentialSum (f + g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ + r₂, Fin.append a₁ a₂, Fin.append β₁ β₂, fun n => ?_⟩
  simp [exponentialSum, Fin.sum_univ_add, h₁ n, h₂ n]

private lemma is_exponential_sum_mul {f g : (Fin k → ℤ) → K} (hf : IsExponentialSum f)
    (hg : IsExponentialSum g) : IsExponentialSum (f * g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ * r₂, fun j => a₁ (finProdFinEquiv.symm j).1 * a₂ (finProdFinEquiv.symm j).2,
    fun j => β₁ (finProdFinEquiv.symm j).1 * β₂ (finProdFinEquiv.symm j).2, fun n => ?_⟩
  rw [Pi.mul_apply, h₁ n, h₂ n]
  unfold exponentialSum
  rw [← finProdFinEquiv.sum_comp, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  simp only [Equiv.symm_apply_apply, pow_product_mul, Units.val_mul]
  ring

theorem exponential_sum_ring_closure : ExponentialSumClosureLaws := fun _ _ _ =>
  ⟨is_exponential_sum_const, is_exponential_sum_coord_zpow, fun _ _ => is_exponential_sum_add,
    fun _ _ => is_exponential_sum_mul⟩

end HeightBounds10

end ArithmeticCore.Roth2.Subspace2
