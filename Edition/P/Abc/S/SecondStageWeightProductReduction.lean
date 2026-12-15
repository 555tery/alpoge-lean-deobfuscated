/- Reading edition
Uses additivity of weight bounds under multiplication and monotonicity of submodule
products to establish the second stage reduction.
-/

import P.Abc.A.AuxiliaryPolynomialExports
import P.CoordinateModels.B.BinaryHomogeneousIdealMembership
import P.CoordinateModels.W.WeightSubmoduleMonotonicity

noncomputable section
namespace ArithBounds.Abc.TwoStageMethod
open ArithmeticCore
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem mul_mem_product_weightAtMost {S : Submodule K (CoordPolynomial K dep)} {γ γ' : ℝ} {x y : CoordPolynomial K dep}
    (hx : x ∈ S * weightAtMost p dep K 1 γ) (hy : y ∈ weightAtMost p dep K 1 γ') :
    x * y ∈ S * weightAtMost p dep K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (mul_mem_weightAtMost hb hy)
  · rw [add_mul]
    exact add_mem h₁ h₂

private theorem weightAtMost_mono {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p dep K 1 γ ≤ weightAtMost p dep K 1 γ' :=
  fun _ hx => WeightBounds.relax_weight_bound (fun _ => le_rfl) h hx

private theorem submodule_product_mono {M N P Q : Submodule K (CoordPolynomial K dep)} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

end Lemmas

theorem second_stage_membership : SecondStageReduction := by
  intro hU hF p _ r m D N κ k τ hC hm hDN hk hkp hτ
  have hk' : r + 4 * κ + 2 ≤ k := by
    have h1 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold minimumSize at hk
    omega
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hC p (by omega) (by omega)
  have hDepthAtLeastOne : ∀ l : PointIndex r, 1 ≤ (fun _ : PointIndex r => m + 1) l := fun _ => Nat.le_add_left 1 m
  set T : CoordPolynomial (PrimeFieldClosure p) (fun _ : PointIndex r => m + 1) :=
    wittFrobeniusSubstitution p _ (PrimeFieldClosure p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) with hT
  have hTWeight : T ∈ weightAtMost p _ (PrimeFieldClosure p) 1 ((2 * (2 * κ + 1) : ℕ) : ℝ) := by
    have hl : (X (.inl 1) * (X (.inl 0) + X (.inl 1)) : MvPolynomial (PointIndex r)
        (PrimeFieldClosure p)).IsHomogeneous 2 :=
      (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))
    exact WeightBounds.exactWeight_implies_upper_bound (homogeneous_lift_exactWeight (p := p) (K :=
        PrimeFieldClosure p) hDepthAtLeastOne (hl.pow (2 * κ + 1)))
  have hTWeightK : T ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k :=
    WeightBounds.relax_weight_bound (fun _ => le_rfl) (by exact_mod_cast
                                                                    (by omega : 2 * (2 * κ + 1) ≤ k)) hTWeight
  have hTWeightHalf : T ∈ weightAtMost p _ (PrimeFieldClosure p) τ ((2 * κ + 1) / 2) := by
    refine mem_weightAtMost_iff.2 fun a ha => ?_
    have h1 := indexWeight_mono (p := p) (ω' := fun _ => (1 / 4 : ℝ)) (fun l => (hτ l).2) a
    rw [WeightBounds.constant_indexWeight] at h1
    have h2 := mem_weightAtMost_iff.1 hTWeight a ha
    push_cast at h2
    linarith
  have key : ∀ (ℓ : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (q₁ q₂ : MvPolynomial (Fin 2) (PrimeFieldClosure p)),
      ℓ.IsHomogeneous 1 → q₁.IsHomogeneous (2 * (2 * κ + 1) - δ) → q₂.IsHomogeneous
          (2 * (2 * κ + 1) - (3 * κ + 2)) →
      (X 1 * (X 0 + X 1)) ^ (2 * κ + 1) = h * q₁ + ℓ ^ (3 * κ + 2) * q₂ →
      ∀ V, V = wittFrobeniusSubstitution p _ (PrimeFieldClosure p) (rename Sum.inl ℓ) ^ (3 * κ + 2) →
      T ∈ (Submodule.span (PrimeFieldClosure p) {V} ⊔ relationSpace p (PrimeFieldClosure p) (m +
          1) k (evaluatedWittTriple p (PrimeFieldClosure p) r m) ⊔
        stageSpace p (PrimeFieldClosure p) r m D N κ k τ 1) * weightAtMost p _ (PrimeFieldClosure p) 1 k := by
    intro ℓ q₁ q₂ hℓ hq₁ hq₂ e V hV
    have hTEq : T = embedTwoVariables p (PrimeFieldClosure p) r m (wittFrobeniusSubstitution p _
        (PrimeFieldClosure p) h) * wittFrobeniusSubstitution p _ (PrimeFieldClosure p) (rename Sum.inl q₁) +
        V * wittFrobeniusSubstitution p _ (PrimeFieldClosure p) (rename Sum.inl q₂) := by
      have e' := congrArg (fun f => wittFrobeniusSubstitution p (fun _ : PointIndex r =>
          m + 1) (PrimeFieldClosure p) (rename Sum.inl f)) e
      rw [hV, (hU p (PrimeFieldClosure p) r m).2, hT]
      simp only [map_add, map_mul, map_pow, rename_X] at e' ⊢
      linear_combination e'
    have hA : embedTwoVariables p (PrimeFieldClosure p) r m (wittFrobeniusSubstitution p _ (PrimeFieldClosure p) h) ∈
        stageSpace p (PrimeFieldClosure p) r m D N κ k τ 1 * weightAtMost p _ (PrimeFieldClosure p) 1 (δ : ℝ) := by
      have := Submodule.mem_map_of_mem (f := (embedTwoVariables p (PrimeFieldClosure p) r m).toLinearMap) hmem
      rw [Submodule.map_mul] at this
      refine submodule_product_mono ?_ ?_ this
      · rintro _ ⟨P, hP, rfl⟩
        exact hF p (PrimeFieldClosure p) r m D N κ k τ hm hDN hk hτ P hP
      · rintro _ ⟨P, hP, rfl⟩
        exact (hU p (PrimeFieldClosure p) r m).1 1 δ P hP
    have hQOneWeight : wittFrobeniusSubstitution p _ (PrimeFieldClosure p) (rename Sum.inl q₁) ∈ weightAtMost p _ (PrimeFieldClosure p) 1
        ((2 * (2 * κ + 1) - δ : ℕ) : ℝ) :=
      WeightBounds.exactWeight_implies_upper_bound (homogeneous_lift_exactWeight hDepthAtLeastOne (hq₁.rename_isHomogeneous))
    have hQTwoWeight : wittFrobeniusSubstitution p _ (PrimeFieldClosure p) (rename Sum.inl q₂) ∈
        weightAtMost p _ (PrimeFieldClosure p) 1 k :=
      WeightBounds.relax_weight_bound (fun _ => le_rfl) (by exact_mod_cast
                                                                      (by omega : 2 * (2 * κ + 1) -
                                                                            (3 * κ + 2) ≤ k))
        (WeightBounds.exactWeight_implies_upper_bound (homogeneous_lift_exactWeight hDepthAtLeastOne (hq₂.rename_isHomogeneous)))
    rw [hTEq]
    refine add_mem ?_ ?_
    · refine submodule_product_mono le_sup_right (weightAtMost_mono ?_) (mul_mem_product_weightAtMost hA hQOneWeight)
      have : δ + (2 * (2 * κ + 1) - δ) ≤ k := by omega
      exact_mod_cast this.trans' (by omega)
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self V))) hQTwoWeight
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hTWeightK, hTWeightHalf⟩, Submodule.mem_iInf _ |>.2 fun f => ?_⟩
  rcases f with x | i
  · simpa [stageExponent] using Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self (1 : CoordPolynomial (PrimeFieldClosure p) fun _ : PointIndex r => m + 1)))) hTWeightK
  · have hDegreeLeTargetPower : δ ≤ 2 * κ + 1 := by omega
    have hDegreeSumLeTargetDegree : δ + (3 * κ + 2) ≤ 2  * (2 * κ + 1) := by omega
    fin_cases i
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   WeightBounds.decompose_with_Y h0 hh hDegreeLeTargetPower hDegreeSumLeTargetDegree
      exact key (X 1) q₁ q₂ (isHomogeneous_X _ _) hq₁ hq₂ e _ (by simp [stageFactor, stageExponent, tripleForm])
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   WeightBounds.decompose_with_X_add_Y h0 hh hDegreeLeTargetPower hDegreeSumLeTargetDegree
      exact key (X 0 + X 1) q₁ q₂ ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) hq₁ hq₂ e _
        (by simp [stageFactor, stageExponent, tripleForm])

end ArithBounds.Abc.TwoStageMethod
