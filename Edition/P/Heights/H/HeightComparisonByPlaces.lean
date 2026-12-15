/- Reading edition
Extends absolute values through algebraic extensions in archimedean and non-archimedean
cases. Combines placewise inequalities between sup norms to compare logarithmic heights,
normalized by field degree.
-/

import Mathlib
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P.Northcott2
open Height NumberField AdmissibleAbsValues

theorem exists_nonarch_extension_of_complete {F L K : Type} [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (φ : F →+* K) : ∃ v : AbsoluteValue L ℝ, IsNonarchimedean v ∧ ∀ a, v (algebraMap F L a) = ‖φ a‖ := by
  let _ : Algebra F (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp φ).toAlgebra
  let ψ : L →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
  let N := spectralMulAlgNorm K (AlgebraicClosure K)
  let w : AbsoluteValue (AlgebraicClosure K) ℝ := ⟨⟨N, map_mul N⟩, apply_nonneg N, fun _ => map_eq_zero_iff_eq_zero N, map_add_le_add N⟩
  refine ⟨w.comp ψ.toRingHom.injective, fun a b => ?_, fun a => ?_⟩
  · show spectralNorm K _ (ψ (a + b)) ≤ max (spectralNorm K _ (ψ a)) (spectralNorm K _ (ψ b))
    rw [map_add]
    exact isNonarchimedean_spectralNorm _ _
  · show spectralNorm K _ (ψ (algebraMap F L a)) = _
    rw [ψ.commutes]
    exact spectralNorm_extends (φ a)

theorem exists_nonarch_absval_extension {F L : Type} [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) :
    ∃ v : AbsoluteValue L ℝ, IsNonarchimedean v ∧ ∀ a, v (algebraMap F L a) = w a := by
  classical
  by_cases h : ∃ a ≠ 0, w a ≠ 1
  · obtain ⟨a, a0, a1⟩ := h
    let φ : F →+* w.Completion := UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv w).symm.toRingHom
    have hφ : ∀ b, ‖φ b‖ = w b := fun b => UniformSpace.Completion.norm_coe ((WithAbs.equiv w).symm b)
    let _ : NontriviallyNormedField w.Completion := NontriviallyNormedField.ofNormNeOne ⟨φ a, (map_ne_zero φ).2 a0, by rwa [hφ]⟩
    have : IsUltrametricDist w.Completion := isUltrametricDist_iff_forall_norm_natCast_le_one.2 fun n => by
      rw [← map_natCast φ, hφ]
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ]; exact (hw _ _).trans (max_le ih (map_one w).le)
    obtain ⟨v, h1, h2⟩ := exists_nonarch_extension_of_complete (L := L) φ
    exact ⟨v, h1, fun b => (h2 b).trans (hφ b)⟩
  · push Not at h
    refine ⟨AbsoluteValue.trivial, fun a b => ?_, fun a => ?_⟩
    · by_cases ha : a = 0
      · rw [ha, zero_add]; exact le_max_right _ _
      · refine le_trans ?_ (le_max_left _ _)
        rw [AbsoluteValue.trivial_apply ha]
        by_cases hb : a + b = 0
        · rw [hb, map_zero]; exact zero_le_one
        · exact (AbsoluteValue.trivial_apply hb).le
    · by_cases ha : a = 0
      · rw [ha, map_zero, map_zero, map_zero]
      · rw [h a ha, AbsoluteValue.trivial_apply ((map_ne_zero _).2 ha)]

theorem exists_absval_extension_of_infinite {F L : Type} [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] (w : AbsoluteValue F ℝ) (hw : IsInfinitePlace w) :
    ∃ v : AbsoluteValue L ℝ, ∀ a, v (algebraMap F L a) = w a := by
  obtain ⟨φ, rfl⟩ := hw
  let _ : Algebra F ℂ := φ.toAlgebra
  let ψ : L →ₐ[F] ℂ := IsAlgClosed.lift
  refine ⟨place ψ.toRingHom, fun a => ?_⟩
  show ‖ψ (algebraMap F L a)‖ = ‖φ a‖
  rw [ψ.commutes]
  rfl

section
variable {K ι κ μ : Type} [Field K] [Finite ι] [Finite κ] [Finite μ]
theorem top (v : AbsoluteValue K ℝ) {x : ι → K} (hx : x ≠ 0) : ∃ i, x i ≠ 0 ∧ ⨆ j, v (x j) = v (x i) := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 hx
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => v (x j))
  refine ⟨i, fun e => ?_, hi.symm⟩
  have h1 : v (x i₀) ≤ ⨆ j, v (x j) := Finite.le_ciSup_of_le i₀ le_rfl
  rw [← hi, e, map_zero] at h1
  exact absurd (v.pos h₀) (not_lt.2 h1)

variable [AdmissibleAbsValues K]
theorem sup_absval_finite_mulSupport {x : ι → K} (hx : x ≠ 0) : (fun v : nonarchAbsVal (K := K) => ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  refine (Set.finite_iUnion fun i : {j // x j ≠ 0} => hasFiniteMulSupport i.2).subset fun v hWitness => ?_
  obtain ⟨i, h1, h2⟩ := top v.val hx
  exact Set.mem_iUnion.2 ⟨⟨i, h1⟩, fun e => hWitness (h2.trans e)⟩

theorem composeLeft {p : ι → K} {q : κ → K} (hp : p ≠ 0) (hq : q ≠ 0) (C : ℝ) (C0 : 0 < C) (h1 : ∀ v ∈ archAbsVal, ⨆ i, v (p i) ≤ C * ⨆ i, v (q i))
    (h2 : ∀ v ∈ nonarchAbsVal, ⨆ i, v (p i) ≤ ⨆ i, v (q i)) : logHeight p ≤ totalWeight K * Real.log C + logHeight q := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← Real.log_pow, ← Real.log_mul (by positivity) (mulHeight_ne_zero q)]
  refine Real.log_le_log (mulHeight_pos p) ?_
  have e : C ^ totalWeight K * (archAbsVal.map fun v => ⨆ i, v (q i)).prod = (archAbsVal.map fun v => C * ⨆ i, v (q i)).prod := by
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    rfl
  rw [mulHeight_eq hp, mulHeight_eq hq, ← mul_assoc, e]
  refine mul_le_mul (Multiset.prod_map_le_prod_map₀ _ _ (fun v _ => Real.iSup_nonneg fun _ => v.nonneg _) h1)
    (finprod_le_finprod₀ (sup_absval_finite_mulSupport hp) (fun v => Real.iSup_nonneg fun _ => v.val.nonneg _) (sup_absval_finite_mulSupport hq) fun v => h2 v v.2)
    (finprod_nonneg fun v => Real.iSup_nonneg fun _ => v.val.nonneg _) (Multiset.prod_nonneg fun t ht => ?_)
  obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 ht
  exact mul_nonneg C0.le (Real.iSup_nonneg fun _ => v.nonneg _)

theorem height_le_of_local_bounds (x : ι → K) {y : κ → K} {z : μ → K} {Δ : K} (a b : ℕ) (C : ℝ) (hDeltaNe16 : Δ ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (C1 : 1 ≤ C)
    (h1 : ∀ v ∈ archAbsVal, v Δ * (⨆ i, v (x i)) ^ a ≤ C * (⨆ i, v (y i)) ^ b * ⨆ i, v (z i))
    (h2 : ∀ v ∈ nonarchAbsVal, v Δ * (⨆ i, v (x i)) ^ a ≤ 1 * (⨆ i, v (y i)) ^ b * ⨆ i, v (z i)) :
    a * logHeight x ≤ totalWeight K * Real.log C + b * logHeight y + logHeight z := by
  by_cases hx : x = 0
  · have := logHeight_nonneg y
    have := logHeight_nonneg z
    have := Real.log_nonneg C1
    rw [hx, logHeight_zero, mul_zero]
    positivity
  have scale2 : ∀ {α : Type} {t : α → K}, t ≠ 0 → ∀ n : ℕ, t ^ n ≠ 0 := fun ht n e => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
    exact pow_ne_zero n hi (congrFun e i)
  have hq : (fun k : κ × μ => (y ^ b) k.1 * z k.2) ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (scale2 hy b)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hz
    exact mul_ne_zero hi hj (congrFun e (i, j))
  have key : ∀ (v : AbsoluteValue K ℝ) (c : ℝ), 0 ≤ c → v Δ * (⨆ i, v (x i)) ^ a ≤ c * (⨆ i, v (y i)) ^ b * ⨆ i, v (z i) →
      ⨆ i, v ((Δ • x ^ a) i) ≤ c * ⨆ k : κ × μ, v ((y ^ b) k.1 * z k.2) := by
    intro v c c0 h
    obtain ⟨i, -, hi⟩ := top v (smul_ne_zero hDeltaNe16 (scale2 hx a))
    obtain ⟨j, -, hj⟩ := top v hy
    obtain ⟨l, -, hl⟩ := top v hz
    rw [hj, hl, mul_assoc, ← map_pow, ← map_mul] at h
    rw [hi, Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.nonneg _) (Finite.le_ciSup_of_le i le_rfl) a) (v.nonneg _)) (h.trans ?_)
    exact mul_le_mul_of_nonneg_left (Finite.le_ciSup_of_le (j, l) le_rfl) c0
  have := composeLeft (smul_ne_zero hDeltaNe16 (scale2 hx a)) hq C (one_pos.trans_le C1) (fun v hWitness => key v C (zero_le_one.trans C1) (h1 v hWitness))
    fun v hWitness => (key v 1 zero_le_one (h2 v hWitness)).trans_eq (one_mul _)
  rwa [logHeight_smul_eq_logHeight _ hDeltaNe16, logHeight_pow, logHeight_fun_mul_eq (scale2 hy b) hz, logHeight_pow, ← add_assoc] at this
end

open Classical in
theorem normalized_logHeight_le_of_local_bounds {F L ι κ μ : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [Finite ι] [Finite κ] [Finite μ]
    (x : ι → F) {y : κ → F} {z : μ → F} {Δ : F} (a b C : ℕ) (hDeltaNe16 : Δ ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (C0 : 0 < C)
    (h : ∀ v : AbsoluteValue L ℝ, v (algebraMap F L Δ) * (⨆ i, v (algebraMap F L (x i))) ^ a ≤
      (if IsNonarchimedean v then (1 : ℝ) else C) * (⨆ i, v (algebraMap F L (y i))) ^ b * ⨆ i, v (algebraMap F L (z i))) :
    a * (logHeight x / Module.finrank ℚ F) ≤ Real.log C + b * (logHeight y / Module.finrank ℚ F) + logHeight z / Module.finrank ℚ F := by
  have C1 : (1 : ℝ) ≤ C := by exact_mod_cast C0
  have d0 : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have := height_le_of_local_bounds x a b C hDeltaNe16 hy hz C1 (fun w hw => by
    obtain ⟨v, hWitness⟩ := exists_absval_extension_of_infinite (L := L) w (mem_multisetInfinitePlace.1 hw)
    have := h v
    simp only [hWitness] at this
    refine this.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.iSup_nonneg fun _ => w.nonneg _) _))
      (Real.iSup_nonneg fun _ => w.nonneg _))
    split_ifs
    exacts [C1, le_rfl]) fun w hw => by
    obtain ⟨v, hAtom, hWitness⟩ := exists_nonarch_absval_extension (L := L) w (isNonarchimedean w hw)
    have := h v
    simp only [hWitness, if_pos hAtom] at this
    exact this
  rw [totalWeight_eq_finrank] at this
  rw [← mul_div_assoc, ← mul_div_assoc, add_assoc, ← add_div, div_le_iff₀ d0, add_mul, div_mul_cancel₀ _ d0.ne']
  linarith

theorem exists_numberField_containing_finite_set (S : Set (AlgebraicClosure ℚ)) (hS : S.Finite) : ∃ (F : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField F), ∀ t ∈ S, t ∈ F := by
  have := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) := IntermediateField.finiteDimensional_adjoin fun t _ => Algebra.IsIntegral.isIntegral t
  exact ⟨IntermediateField.adjoin ℚ S, NumberField.of_module_finite ℚ _, fun t ht => IntermediateField.subset_adjoin ℚ S ht⟩

end CanonicalHeights2.P.Northcott2
