/- Reading edition
Uses generic Witt vectors and a coefficientwise weight filtration to control coefficients
of polynomial combinations under assumptions on all scalar specializations.
-/

module
public import P.Roth.W.WittTwoSlotCoefficientExtraction

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Universal
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (m : ℕ)

def genericWittCoefficients {N : ℕ} (b : Fin (N - 1)) :
    WittVector p (MvPolynomial (Fin (N - 1) × ℕ) (CoordPolynomial K fun _ : ι => m + 1)) :=
  WittVector.mk p fun k => X (b, k)

theorem map_polynomial_linear_combination_family {N : ℕ} (y : Fin (N - 1) → Fin N → ι) {S : Type} [CommRing S]
    (ψ : MvPolynomial (Fin (N - 1) × ℕ) (CoordPolynomial K fun _ : ι => m + 1) →+* S) (e : CoordPolynomial K (fun _ : ι => m + 1) →+* S)
    (f : Fin (N - 1) × ℕ → S) (hX : ∀ v, ψ (X v) = f v) (hC : ∀ u, ψ (C u) = e u) (i : Fin N) :
    WittVector.map ψ (wittSolutionFamily p K (Fin (N - 1) × ℕ) m N y (genericWittCoefficients p K m) i) =
      ∑ b, WittVector.mk p (fun k => f (b, k)) * WittVector.map e (wittVariables p (fun _ : ι => m + 1) K (y b i)) := by
  simp only [wittSolutionFamily, map_sum, map_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · ext k
    simp [genericWittCoefficients, WittVector.map_coeff, hX]
  · ext k
    simp [WittVector.map_coeff, hC]

theorem coeff_mem_of_linear_combination_eval_mem [Infinite K] {N : ℕ} (y : Fin (N - 1) → Fin N →
    ι) (Q : CoordPolynomial K fun _ : Fin N => m + 1)
    (hNLeMul3 : Submodule K (CoordPolynomial K fun _ : ι => m + 1))
    (hNN : ∀ a : Fin (N - 1) → WittVector p K, ev K (fun _ : Fin N => m + 1) (wittLinearCombinationFamily p K m N y a) Q ∈ hNLeMul3)
    (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (ev K (fun _ : Fin N => m + 1) (wittSolutionFamily p K (Fin (N - 1) × ℕ) m N y (genericWittCoefficients p
        K m)) Q).coeff α ∈ hNLeMul3 := by
  set G := ev K (fun _ : Fin N => m + 1) (wittSolutionFamily p K (Fin (N - 1) × ℕ) m N y (genericWittCoefficients p K m)) Q with hG
  have hspec : ∀ x : Fin (N - 1) × ℕ → K,
      aeval (R := CoordPolynomial K fun _ : ι => m + 1) (fun v => C (x v)) G =
        ev K (fun _ : Fin N => m + 1) (wittLinearCombinationFamily p K m N y fun b => WittVector.mk p fun k => x (b, k)) Q := by
    intro x
    have h := ev_map_eq (K := K)
      ((aeval (R := CoordPolynomial K fun _ : ι => m + 1) fun v => (C (x v) : CoordPolynomial K fun _ : ι => m + 1)).restrictScalars K)
      (wittSolutionFamily p K (Fin (N - 1) × ℕ) m N y (genericWittCoefficients p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have hPoint4 : CoordinateFamily.map (((aeval (R := CoordPolynomial K fun _ : ι => m + 1) fun v =>
        (C (x v) : CoordPolynomial K fun _ : ι => m + 1)).restrictScalars
        K : MvPolynomial (Fin (N - 1) × ℕ) (CoordPolynomial K fun _ : ι => m + 1) →ₐ[K] CoordPolynomial K fun _ : ι => m + 1) :
          MvPolynomial (Fin (N - 1) × ℕ) (CoordPolynomial K fun _ : ι => m + 1) →+* CoordPolynomial K fun _ : ι => m + 1)
        (wittSolutionFamily p K (Fin (N - 1) × ℕ) m N y (genericWittCoefficients p K m)) =
          wittLinearCombinationFamily p K m N y fun b => WittVector.mk p fun k => x (b, k) := by
      funext i
      rw [CoordinateFamily.map, map_polynomial_linear_combination_family p K m y _ (RingHom.id _) (fun v => C (x v)) (fun v => by simp)
        (fun u => by simp)]
      simp only [wittLinearCombinationFamily]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1 <;> ext k <;> simp [WittVector.map_coeff]
    rw [hG, h, hPoint4]
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff hNLeMul3 (G.coeff α)).1 fun φ hφ => ?_
  rw [Submodule.mem_dualAnnihilator] at hφ
  set H : MvPolynomial (Fin (N - 1) × ℕ) K := ∑ d ∈ G.support, monomial d (φ (G.coeff d)) with hH
  have hEvalH : ∀ x, eval x H = φ (aeval (R := CoordPolynomial K fun _ : ι => m + 1) (fun v => C (x v)) G) := by
    intro x
    rw [hH, map_sum, aeval_def, eval₂_eq, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hProdBound : (∏ i ∈ d.support, (C (x i) : CoordPolynomial K fun _ : ι => m + 1) ^ d i) = C (∏ i ∈ d.support, x i ^ d i) := by
      simp [map_prod, map_pow]
    rw [eval_monomial, hProdBound, Algebra.algebraMap_self, RingHom.id_apply, mul_comm (G.coeff d), ← smul_eq_C_mul, map_smul,
      smul_eq_mul, mul_comm]
    rfl
  have hHZero : H = 0 := MvPolynomial.funext fun x => by
    rw [hEvalH, hspec, map_zero, hφ _ (hNN _)]
  have hcoeff : H.coeff α = φ (G.coeff α) := by
    rw [hH, coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  rw [← hcoeff, hHZero]
  simp

theorem linear_combination_support_weight_le {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (Q : CoordPolynomial K fun _ : Fin N => m + 1) (γ : ℝ)
    (hQ : Q ∈ weightAtMost p (fun _ : Fin N => m + 1) K 1 γ) (α : Fin (N - 1) × ℕ →₀ ℕ)
    (hα : α ∈ (ev K (fun _ : Fin N => m + 1) (wittSolutionFamily p K (Fin (N - 1) × ℕ) m N y
        (genericWittCoefficients p K m)) Q).support) :
    (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ) ≤ γ * (p : ℝ) ^ m := by
  have hz : ∀ i, WittAuxiliary.HasWittDegreeBound (WittAuxiliary.weightFiltration2 (CoordPolynomial K fun _ : ι =>
      m + 1) fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) 1 m
      (wittSolutionFamily p K (Fin (N - 1) × ℕ) m N y (genericWittCoefficients p K m) i) := by
    intro i
    unfold wittSolutionFamily
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun b _ => (WittAuxiliary.HasWittDegreeBound.mul (δ := 0) ?_ ?_).of_eq2 (add_zero 1)
    · intro j _
      simp only [genericWittCoefficients, WittVector.coeff_mk]
      convert WittAuxiliary.X_mem_weightFiltration (R := CoordPolynomial K fun _ : ι => m + 1)
        (fun v : Fin (N - 1) × ℕ => ((p ^ v.2 : ℕ) : ℤ)) (b, j) using 2
      push_cast
      ring
    · intro j _
      rw [WittVector.map_coeff, zero_mul]
      exact WittAuxiliary.C_mem_weightFiltration _ _
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem := ev_mem_filtration_of_slot_bound (Q := Q) (K := K) (dep := fun _ : Fin N => m + 1)
    (WittAuxiliary.weightFiltration2 (CoordPolynomial K fun _ : ι => m + 1) fun v : Fin (N - 1) × ℕ =>
        ((p ^ v.2 : ℕ) : ℤ)) (WittAuxiliary.weightFiltration_monotone _)
    (fun c => by rw [MvPolynomial.algebraMap_apply]; exact WittAuxiliary.C_mem_weightFiltration _ _) (g := fun _ => 1)
    (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) (x := ⌊γ * (p : ℝ) ^ m⌋) (fun a ha => by
      have h := (mem_weightAtMost_iff.1 hQ) a ha
      rw [indexWeight_eq_sum] at h
      simp only [one_mul]
      rw [Int.le_floor]
      push_cast
      calc (∑ l, (slotDegree p a l : ℝ))
          = (∑ l, (1 : Fin N → ℝ) l * ((slotDegree p a l : ℝ) * p / (p : ℝ) ^ (m + 1))) * (p : ℝ) ^ m := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Pi.one_apply, one_mul]
            field_simp
            ring
        _ ≤ γ * (p : ℝ) ^ m := mul_le_mul_of_nonneg_right h (by positivity))
  have h := (WittAuxiliary.mem_weightFiltration_iff.1 hmem) α hα
  rw [WittAuxiliary.weight_nat_cast] at h
  exact_mod_cast Int.le_floor.1 h
end Universal

section WittCoordinates
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ)

def coefficientWeightFiltration (σ : Type) : WittAuxiliary.Filtration2 (MvPolynomial σ (CoordPolynomial K fun _ : ι => m + 1)) where
  F x :=
    { carrier := {P | ∀ β, P.coeff β ∈ (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hP hR β => by rw [MvPolynomial.coeff_add]; exact add_mem (hP β) (hR β)
      neg_mem' := fun hP β => by rw [MvPolynomial.coeff_neg]; exact neg_mem (hP β) }
  one := by
    classical
    show ∀ β, _
    intro β
    rw [coeff_one]
    split_ifs
    · exact (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
    · exact zero_mem _
  mul := by
    classical
    intro x y P R hP hR
    show ∀ β, _
    intro β
    rw [coeff_mul]
    exact sum_mem fun d _ => (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).mul (hP _) (hR _)

theorem coefficient_weight_filtration_mono (σ : Type) : Monotone (coefficientWeightFiltration p K ι m σ).F :=
  fun _ _ hxy _ hP β => WittAuxiliary.weightFiltration_monotone (R := K) _ hxy (hP β)

theorem prod_pow_mem_coefficient_weight_filtration {N : ℕ} (σ : Type) (c : ℕ)
    (f : Fin (N - 1) × ℕ → MvPolynomial σ (CoordPolynomial K fun _ : ι => m + 1))
    (hf : ∀ v, f v ∈ (coefficientWeightFiltration p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2)) (α : Fin (N - 1) × ℕ →₀ ℕ) :
    (α.prod fun v e => f v ^ e) ∈
      (coefficientWeightFiltration p K ι m σ).F ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℕ)) := by
  have hK : ∀ r : K, algebraMap K (MvPolynomial σ (CoordPolynomial K fun _ : ι =>
      m + 1)) r ∈ (coefficientWeightFiltration p K ι m σ).F 0 := by
    classical
    intro r β
    rw [MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · exact WittAuxiliary.C_mem_weightFiltration _ _
    · exact zero_mem _
  have h := WittAuxiliary.Filtration2.aeval_mem_of_weight_le (R := K) (coefficientWeightFiltration p K ι m σ)
      (coefficient_weight_filtration_mono p K ι m σ) hK
    (fun v => (c : ℤ) * (p : ℤ) ^ v.2) f ((c : ℤ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℕ))
    (monomial α (1 : K)) (fun v _ => hf v) (fun a ha => by
      rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
      refine le_of_eq (Finset.sum_congr rfl fun v _ => ?_)
      simp only [nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring)
  rwa [aeval_monomial, map_one, one_mul] at h

theorem weight_at_most_of_mem_weight_filtration {P : CoordPolynomial K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) ≤ γ * (p : ℝ) ^ m) :
    P ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ := by
  refine mem_weightAtMost_iff.2 fun μ hμ => ?_
  have h1 := (WittAuxiliary.mem_weightFiltration_iff.1 hP) μ hμ
  rw [WittAuxiliary.weight_nat_cast] at h1
  have h2 := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ μ
  have hind : (indicatorWeight2 (Finset.univ : Finset ι) : ι → ℝ) = 1 := funext fun l => by simp [indicatorWeight2]
  rw [hind] at h2
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h3 : (Finsupp.weight (scaledCoordWeight p (m + 1) Finset.univ) μ : ℝ) ≤ γ * (p : ℝ) ^ m :=
    le_trans (by exact_mod_cast h1) hx
  have h4 : indexWeight p 1 μ * (p : ℝ) ^ (m + 1) ≤ γ * (p : ℝ) ^ (m + 1) := by
    rw [← h2, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 hp.le
  exact le_of_mul_le_mul_right h4 (by positivity)
end WittCoordinates

theorem polynomial_combination_weight_bound : PolynomialCombinationWeightSpec := by
  intro p _ K _ _ ι _ _ N m y Q γ hNLeMul3 hQ hNN σ c a ha β
  set f : Fin (N - 1) × ℕ → MvPolynomial σ (CoordPolynomial K fun _ : ι => m + 1) :=
    fun v => if v.2 ≤ m then (a v.1).coeff v.2 else 0 with hf
  have hEvEq : ev K (fun _ : Fin N => m + 1) (wittSolutionFamily p K σ m N y a) Q =
      ev K (fun _ : Fin N => m + 1) (wittSolutionFamily p K σ m N y fun b => WittVector.mk p fun k => f (b, k)) Q := by
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) Q
    simp only [wittSolutionFamily, map_sum, map_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    refine TruncatedWittVector.ext fun k => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_mk]
    simp only [hf, if_pos (Nat.lt_succ_iff.1 k.2)]
  have hφ : ev K (fun _ : Fin N => m + 1) (wittSolutionFamily p K σ m N y fun b => WittVector.mk p fun k => f (b, k)) Q =
      aeval (R := CoordPolynomial K fun _ : ι => m + 1) f
        (ev K (fun _ : Fin N => m + 1) (wittSolutionFamily p K (Fin (N - 1) × ℕ) m N y (genericWittCoefficients p K m)) Q) := by
    have h := ev_map_eq (K := K) ((aeval (R := CoordPolynomial K fun _ : ι => m + 1) f).restrictScalars K)
      (wittSolutionFamily p K (Fin (N - 1) × ℕ) m N y (genericWittCoefficients p K m)) Q
    rw [AlgHom.restrictScalars_apply] at h
    have hPoint4 : CoordinateFamily.map (((aeval (R := CoordPolynomial K fun _ : ι => m + 1) f).restrictScalars K :
        MvPolynomial (Fin (N - 1) × ℕ) (CoordPolynomial K fun _ : ι => m + 1) →ₐ[K] MvPolynomial σ
            (CoordPolynomial K fun _ : ι => m + 1)) :
          MvPolynomial (Fin (N - 1) × ℕ) (CoordPolynomial K fun _ : ι => m + 1) →+* MvPolynomial σ (CoordPolynomial K fun _ : ι => m + 1))
        (wittSolutionFamily p K (Fin (N - 1) × ℕ) m N y (genericWittCoefficients p K m)) =
          wittSolutionFamily p K σ m N y fun b => WittVector.mk p fun k => f (b, k) := by
      funext i
      rw [CoordinateFamily.map, map_polynomial_linear_combination_family p K m y _ C f (fun v => by simp) (fun u => by simp)]
      rfl
    rw [h, hPoint4]
  have hFMem : ∀ v, f v ∈ (coefficientWeightFiltration p K ι m σ).F ((c : ℤ) * (p : ℤ) ^ v.2) := by
    intro v β
    simp only [hf]
    split_ifs with hWitness
    · exact ha v.1 v.2 hWitness β
    · rw [MvPolynomial.coeff_zero]; exact zero_mem _
  rw [hEvEq, hφ, aeval_def, eval₂_eq, coeff_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  rw [MvPolynomial.algebraMap_eq, coeff_C_mul]
  refine Submodule.mul_mem_mul (coeff_mem_of_linear_combination_eval_mem p K m y Q hNLeMul3 hNN α) ?_
  refine weight_at_most_of_mem_weight_filtration p K ι m (prod_pow_mem_coefficient_weight_filtration p K ι m σ c f hFMem α β) ?_
  have hw := linear_combination_support_weight_le p K m y Q γ hQ α hα
  push_cast
  calc (c : ℝ) * (Finsupp.weight (fun v : Fin (N - 1) × ℕ => p ^ v.2) α : ℝ)
      ≤ c * (γ * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg c)
    _ = c * γ * (p : ℝ) ^ m := by ring

end ArithmeticCore.Roth2.Subspace2
