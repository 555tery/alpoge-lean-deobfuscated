/- Reading edition
Establishes renaming compatibility and ring homomorphism properties of the Witt lift,
weight bounds for Frobenius lifts and products, then combines them with an algebraic
identity to prove a main step.
-/

import P.Arithmetic.B.BinaryPeriodReductionStatements
import P.Arithmetic.W.WittRemainderIdentity
import P.NumberFields.W.WittWeightScalingUnderReindexingPart2
import P.NumberFields.F.FrobeniusLiftVariableReindexingPart2
import P.NumberFields.W.WittCoordinateEvaluationReindexingPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

namespace MainStep

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem ev_wittVariables_eq_rename {ι ι' : Type} (f : ι → ι') :
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) (fun l => wittVariables p (fun _ : ι' =>
        n) (PrimeCoordinates.PrimeFieldClosure p) (f l)) =
      reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n f := by
  refine AlgHom.ext fun G => ?_
  rw [← ev_reindex_witt_coordinates p (PrimeCoordinates.PrimeFieldClosure p) _ ι ι' n f (wittVariables p (fun _ : ι' =>
      n) (PrimeCoordinates.PrimeFieldClosure p)) G, ev_witt_variables]

theorem rename_frobeniusLift {ι ι' : Type} (f : ι → ι') (h : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)) :
    reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n f (wittFrobeniusSubstitution p (fun _ : ι =>
        n) (PrimeCoordinates.PrimeFieldClosure p) h) =
      wittFrobeniusSubstitution p (fun _ : ι' => n) (PrimeCoordinates.PrimeFieldClosure p) (rename f h) := by
  have e : (reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n f).comp (wittFrobeniusSubstitution p (fun _ :
      ι => n) (PrimeCoordinates.PrimeFieldClosure p)) =
      (wittFrobeniusSubstitution p (fun _ : ι' => n) (PrimeCoordinates.PrimeFieldClosure p)).comp (rename f) :=
    algHom_ext fun l => by
      simp only [AlgHom.comp_apply, rename_X]
      exact reindex_frobenius_lift_X p _ _ _ n f l
  exact DFunLike.congr_fun e h

theorem rename_lift {ι ι' : Type} (f : ι → ι') (g : MvPolynomial ι ℤ) :
    reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n f (frobeniusSymbol p n g) = frobeniusSymbol p n (rename f g) := by
  rw [frobeniusSymbol, frobeniusSymbol, rename_frobeniusLift, map_rename]

theorem rename_rename2 {ι ι' ι'' : Type} (f : ι → ι') (g : ι' → ι'') (Q : CombinationSystem p n ι) :
    reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n g (reindexWittCoordinates
        (PrimeCoordinates.PrimeFieldClosure p) n f Q) = reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n
        (g ∘ f) Q := by
  simp only [reindexWittCoordinates]
  exact rename_rename _ _ Q

theorem lift_mul2 {ι : Type} (a b : MvPolynomial ι ℤ) : frobeniusSymbol p n (a * b) = frobeniusSymbol p n a * frobeniusSymbol p n b := by
  simp only [frobeniusSymbol, map_mul]

theorem lift_sub {ι : Type} (a b : MvPolynomial ι ℤ) : frobeniusSymbol p n (a - b) = frobeniusSymbol p n a - frobeniusSymbol p n b := by
  simp only [frobeniusSymbol, map_sub]

theorem lift_sum {ι α : Type} (s : Finset α) (a : α → MvPolynomial ι ℤ) :
    frobeniusSymbol p n (∑ i ∈ s, a i) = ∑ i ∈ s, frobeniusSymbol p n (a i) := by
  simp only [frobeniusSymbol, map_sum]

theorem one_mem_weight_at_most_zero10 {ι : Type} (ω : ι → ℝ) :
    (1 : CombinationSystem p n ι) ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) ω 0 := by
  simpa using pow_mem_weight_le (p := p) (Submodule.zero_mem (weightAtMost p (fun _ : ι =>
      n) (PrimeCoordinates.PrimeFieldClosure p) ω 0)) 0

theorem prod_mem_weight_at_most_sum7 {ι α : Type} (ω : ι → ℝ) (s : Finset α) (Q : α → CombinationSystem p n ι) (γ : α → ℝ)
    (h : ∀ i ∈ s, Q i ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) ω (γ i)) :
    ∏ i ∈ s, Q i ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most_zero10 (p := p) (n := n) ω
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact mul_mem_weightAtMost (h b (Finset.mem_insert_self b s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem frobeniusLift_mem_weight (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (γ : ℝ) (g : MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p))
    (h : ∀ a ∈ g.support, (a.sum fun l m => (m : ℝ) * ω l) ≤ γ) :
    wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) g ∈ weightAtMost p (fun _ : ι =>
        n) (PrimeCoordinates.PrimeFieldClosure p) ω γ := by
  classical
  rw [g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [wittFrobeniusSubstitution, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (WittRemainderIdentity.mem_weight_at_most_of_le11 (h a ha) ?_)
  refine prod_mem_weight_at_most_sum7 ω a.support _ _ fun l _ => ?_
  have hX := WittRemainderIdentity.frobenius_lift_X_mem_weight_at_most3 (p := p) hn ω l
  rw [wittFrobeniusSubstitution, aeval_X] at hX
  exact pow_mem_weight_le hX (a l)

theorem mul_mem_mul_weight_at_most_of_add_le {ι : Type} (A : Submodule (PrimeCoordinates.PrimeFieldClosure p)
    (CombinationSystem p n ι)) {a b c : ℝ} {x y : CombinationSystem p n ι}
    (hx : x ∈ A * weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 a) (hy :
        y ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 b)
    (hab : a + b ≤ c) : x * y ∈ A * weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 c := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact Submodule.mul_le.2 (fun u hu v hWitness => Submodule.mul_mem_mul hu
    (Submodule.mul_le.2 (fun u' hu' v' hv' => WittRemainderIdentity.mem_weight_at_most_of_le11 hab
        (mul_mem_weightAtMost hu' hv')) hWitness)) h

theorem relation_space_mono2 {ι κ : Type} {k k' : ℕ} (hk : k ≤ k') (r : CoordinateFamily p κ (CombinationSystem p n ι)) :
    relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k r ≤ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ => WittRemainderIdentity.mem_weight_at_most_of_le11 (by exact_mod_cast hk) hQ)

theorem combination_identity {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (M β P : A) (B L D : Φ → A)
    (μ Y R r : Φ → Ψ → A) (hD : ∀ f, D f = L f * P - ∑ ψ ∈ use f, μ f ψ * R f ψ)
    (hr : ∀ f, ∀ ψ ∈ use f, r f ψ = β * Y f ψ - B f * μ f ψ) :
    M * (∑ f, B f * L f) * P = M * ∑ f, B f * D f - ∑ f, ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
  have hf : ∀ f, M * (B f * L f) * P = M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
    intro f
    have hs : ∑ ψ ∈ use f, r f ψ * (M * R f ψ) =
        β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) - M * (B f * ∑ ψ ∈ use f, μ f ψ * R f ψ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ψ hψ => by rw [hr f ψ hψ]; ring
    rw [hs, hD]
    ring
  calc M * (∑ f, B f * L f) * P = ∑ f, M * (B f * L f) * P := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ f, (M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) + β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ)) :=
      Finset.sum_congr rfl fun f _ => hf f
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

end MainStep

open MainStep in
theorem main_step_of_input : MainStepReduction := by
  intro hNoCurve F _ _ ι κ Φ Ψ _ p _ n k k' G W j c x u e τ γ t h hn hk ht hu0 he0 hGamma hTauCoord hTau9 hMapEqSum hBSpec5 hh
  classical
  have hkBound5 : 1 ≤ k' := by omega
  have h0 := hNoCurve p n k ι (BinaryExtendedVar ι Φ Ψ) κ _ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) c.ρ
    (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j) (x 0) (fun _ => Sum.inl (Sum.inl (x 0))) (fun _ => 1) τ γ
    (fun i => by simp only [Function.comp_apply, binaryExtendedSystem, extendedSystem2, rename_rename]) rfl rfl
  have h1 := hNoCurve p n k' (Ext ι Φ Ψ) (BinaryExtendedVar ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) _ Sum.inl Sum.inl
    (extendedSystem2 c.ρ c.Λ c.μ c.use) (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j) (Sum.inr (Sum.inl 0)) u e τ γ
    (fun i => rfl) hu0 he0
  dsimp only at h0 h1
  rw [ev_wittVariables_eq_rename (Sum.inl ∘ Sum.inl)] at h0
  rw [ev_wittVariables_eq_rename Sum.inl] at h1
  obtain ⟨hPolyRel, -, hDegreeAux3, -⟩ := h0
  obtain ⟨-, -, -, hGammaSpec5⟩ := h1
  rw [hGamma] at hGammaSpec5
  have hb1 : ∀ a : BinaryExtendedVar ι Φ Ψ, frobeniusSymbol p n (X a) ∈ weightAtMost p (fun _ : BinaryExtendedVar ι Φ Ψ =>
      n) (PrimeCoordinates.PrimeFieldClosure p) 1 1 :=
    fun a => by rw [frobeniusSymbol, map_X]; exact WittRemainderIdentity.frobenius_lift_X_mem_weight_at_most3 hn 1 a
  have hVarWeight : ∀ a : BinaryExtendedVar ι Φ Ψ, frobeniusSymbol p n (X a) ∈ weightAtMost p (fun _ :
      BinaryExtendedVar ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) τ (τ a) :=
    fun a => by rw [frobeniusSymbol, map_X]; exact WittRemainderIdentity.frobenius_lift_X_mem_weight_at_most3 hn τ a
  have hΛ : ∀ f, frobeniusSymbol p n (c.Λ f) ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k ⊓
      weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) (fun l => (c.w l : ℝ)) (c.lam f) := by
    intro f
    obtain ⟨⟨hdeg, -, hw, -⟩, -, -⟩ := c.lead f
    refine Submodule.mem_inf.2 ⟨frobeniusLift_mem_weight hn _ _ _ fun a ha => ?_, frobeniusLift_mem_weight hn _ _ _ fun a ha => ?_⟩
    · have ha' := support_map_subset _ _ ha
      have e : (a.sum fun l m => (m : ℝ) * (1 : ι → ℝ) l) = ((a.sum fun _ m => m : ℕ) : ℝ) := by
        simp [Finsupp.sum]
      rw [e]
      exact_mod_cast (le_totalDegree ha').trans hdeg
    · have ha' := support_map_subset _ _ ha
      have hwa := hw (mem_support_iff.1 ha')
      have e : (a.sum fun l m => (m : ℝ) * (c.w l : ℝ)) = ((Finsupp.weight c.w a : ℕ) : ℝ) := by
        simp [Finsupp.weight_apply, Finsupp.sum]
      rw [e, hwa]
  have hLBound2 : ∀ f, frobeniusSymbol p n (rename (Sum.inl ∘ Sum.inl : ι → BinaryExtendedVar ι Φ Ψ) (c.Λ f)) ∈
      weightAtMost p (fun _ : BinaryExtendedVar ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := fun f => by
    rw [← rename_lift]
    exact hDegreeAux3 _ _ (Submodule.mem_inf.1 (hΛ f)).1
  have hLinearAux8 : ∀ f, frobeniusSymbol p n (rename (Sum.inl ∘ Sum.inl : ι → BinaryExtendedVar ι Φ Ψ) (c.Λ f)) ∈
      weightAtMost p (fun _ : BinaryExtendedVar ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) τ (t * c.lam f) := fun f => by
    rw [← rename_lift]
    exact (reindex_weight_bounds p (PrimeCoordinates.PrimeFieldClosure p) ι (BinaryExtendedVar ι Φ Ψ) n (Sum.inl ∘
        Sum.inl) (fun l => (c.w l : ℝ)) τ t (c.lam f) ht
      (fun l => by rw [Function.comp_apply, hTauCoord, mul_comm])).1
      (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (hΛ f)).2)
  have hOmegaPos : frobeniusSymbol p n (omega (Ψ := Ψ) c.Λ) = frobeniusSymbol p n (X (.inl (.inr (.inl 1)))) *
      ∑ f, frobeniusSymbol p n (X (.inr (.inr f))) * frobeniusSymbol p n (rename (Sum.inl ∘ Sum.inl : ι →
          BinaryExtendedVar ι Φ Ψ) (c.Λ f)) := by
    rw [omega, lift_mul2, lift_sum]
    simp only [lift_mul2]
  have hOneLeOmega : frobeniusSymbol p n (omega (Ψ := Ψ) c.Λ) ∈ weightAtMost p (fun _ : BinaryExtendedVar ι Φ Ψ =>
      n) (PrimeCoordinates.PrimeFieldClosure p) 1 (2 * k + 2 : ℕ) := by
    rw [hOmegaPos]
    refine WittRemainderIdentity.mem_weight_at_most_of_le11 ?_ (mul_mem_weightAtMost (hb1 _)
        (Submodule.sum_mem _ fun f _ => mul_mem_weightAtMost (hb1 _) (hLBound2 f)))
    push_cast
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have hWeightMem6 : frobeniusSymbol p n (omega (Ψ := Ψ) c.Λ) ∈ weightAtMost p (fun _ : BinaryExtendedVar ι Φ Ψ =>
      n) (PrimeCoordinates.PrimeFieldClosure p) τ ((W + 1) * t) := by
    rw [hOmegaPos]
    have hPointwise : ∀ f, frobeniusSymbol p n (X (.inr (.inr f))) * frobeniusSymbol p n (rename (Sum.inl ∘ Sum.inl : ι →
        BinaryExtendedVar ι Φ Ψ) (c.Λ f)) ∈
        weightAtMost p (fun _ : BinaryExtendedVar ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) τ (W * t) := fun f =>
      WittRemainderIdentity.mem_weight_at_most_of_le11 (le_of_eq (by ring)) (mul_mem_weightAtMost
          (WittRemainderIdentity.mem_weight_at_most_of_le11 (hBSpec5 f) (hVarWeight _)) (hLinearAux8 f))
    refine WittRemainderIdentity.mem_weight_at_most_of_le11 (le_of_eq ?_) (mul_mem_weightAtMost (hVarWeight _)
        (Submodule.sum_mem _ fun f _ => hPointwise f))
    rw [hTau9]
    ring
  refine ⟨Submodule.mem_inf.2 ⟨hOneLeOmega, hWeightMem6⟩, ?_⟩
  set T := relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k' (fun i =>
      symbol p n (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j i)) ⊔
    wittNullSpace p n k' (fun i => map (Int.castRingHom (ResidueClosureWittVectors p))
        (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1
  have hAux : ∀ P, c.admitsExpansions p P → frobeniusSymbol p n (omega (Ψ := Ψ) c.Λ) * reindexWittCoordinates
      (PrimeCoordinates.PrimeFieldClosure p) n
      (Sum.inl ∘ Sum.inl : ι → BinaryExtendedVar ι Φ Ψ) P ∈ T * weightAtMost p (fun _ : BinaryExtendedVar ι Φ Ψ =>
          n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((k : ℝ) + 2) := by
    intro P hP
    obtain ⟨R, hN, hMapMem3, hDegR⟩ := exists_weighted_remainders p n k k' G c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use
      (τ ∘ Sum.inl) t P hn hk ht (fun l => hTauCoord l) hTau9 (fun f ψ => hMapEqSum f ψ) hP.1 hP.2
    have hN1 := hGammaSpec5 _ hN
    have hGoldenLe : reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl : Ext ι Φ Ψ → BinaryExtendedVar ι Φ Ψ)
        (frobeniusSymbol p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ c.use f, frobeniusSymbol p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          extend2 p n (R f ψ)) =
        frobeniusSymbol p n (X (.inl (.inr (.inl 1)))) * ∑ f, ∑ ψ ∈ c.use f,
          frobeniusSymbol p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) *
            reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι →
                BinaryExtendedVar ι Φ Ψ) (R f ψ) := by
      simp only [map_mul, map_sum, rename_lift, rename_X, WittRemainderIdentity.extend_eq_rename_inl, rename_rename2]
    have hD : ∀ f, reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι → BinaryExtendedVar ι Φ Ψ)
        (frobeniusSymbol p n (c.Λ f) * P - ∑ ψ ∈ c.use f, frobeniusSymbol p n (c.μ f ψ) * R f ψ) =
        frobeniusSymbol p n (rename (Sum.inl ∘ Sum.inl : ι → BinaryExtendedVar ι Φ Ψ) (c.Λ f)) *
          reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι → BinaryExtendedVar ι Φ Ψ) P -
        ∑ ψ ∈ c.use f, frobeniusSymbol p n (rename (Sum.inl ∘ Sum.inl : ι → BinaryExtendedVar ι Φ Ψ) (c.μ f ψ)) *
          reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι → BinaryExtendedVar ι Φ Ψ) (R f ψ) := by
      intro f
      simp only [map_sub, map_mul, map_sum, rename_lift]
    have hr : ∀ f, ∀ ψ ∈ c.use f, frobeniusSymbol p n (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))) =
        frobeniusSymbol p n (X (.inr (.inl 4))) * frobeniusSymbol p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) -
          frobeniusSymbol p n (X (.inr (.inr f))) * frobeniusSymbol p n (rename (Sum.inl ∘ Sum.inl : ι →
              BinaryExtendedVar ι Φ Ψ) (c.μ f ψ)) := by
      intro f ψ hψ
      simp only [binaryExtendedSystem, if_pos hψ, lift_sub, lift_mul2]
    rw [hOmegaPos, combination_identity (c.use) _ _ _ _ _ _ _ _ _ (fun f ψ =>
        frobeniusSymbol p n (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))))
      hD hr, ← hGoldenLe]
    have hRelLe2 : relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (fun i =>
        symbol p n (binaryExtendedSystem c.ρ c.Λ c.μ c.use x j i)) ≤ T :=
      (relation_space_mono2 (by omega) _).trans le_sup_left
    refine add_mem (sub_mem ?_ ?_) ?_
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ => ?_
      have hx := hPolyRel _ (hMapMem3 f)
      have hx' : _ ∈ T * weightAtMost p (fun _ : BinaryExtendedVar ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k :=
        Submodule.mul_le.2 (fun a ha b hb => Submodule.mul_mem_mul (hRelLe2 ha) hb) hx
      rw [show ∀ a b d : CombinationSystem p n (BinaryExtendedVar ι Φ Ψ), a * (b * d) = d * (a * b) from fun a b d => by ring]
      exact mul_mem_mul_weight_at_most_of_add_le T hx' (mul_mem_weightAtMost (hb1 _) (hb1 _)) (by norm_num)
    · refine Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun ψ hψ => ?_
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (WittRemainderIdentity.symbol_coeff_zero_pow_mem_relation_space
          hn k' hkBound5 _ _)) ?_
      exact WittRemainderIdentity.mem_weight_at_most_of_le11 (by linarith) (mul_mem_weightAtMost (hb1 _) (hDegreeAux3 _ _ (hDegR f ψ hψ)))
    · rw [mul_comm (frobeniusSymbol p n (X (Sum.inr (Sum.inl 4)) : MvPolynomial (BinaryExtendedVar ι Φ Ψ) ℤ))]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right hN1) (WittRemainderIdentity.mem_weight_at_most_of_le11 (by
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith) (hb1 _))
  have hFrob : wittFrobeniusSubstitution p (fun _ : BinaryExtendedVar ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p)
      (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) =
      reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι →
          BinaryExtendedVar ι Φ Ψ) (wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)
          (rename x h)) := by
    have hx : (![.inl (.inl (x 0)), .inl (.inl (x 1))] : Fin 2 → BinaryExtendedVar ι Φ Ψ) = (Sum.inl ∘ Sum.inl) ∘ x := by
      funext i
      fin_cases i <;> rfl
    rw [rename_frobeniusLift, rename_rename, hx]
  rw [hFrob]
  suffices hS : ∀ y ∈ Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {P | c.admitsExpansions p P} *
      weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k,
      frobeniusSymbol p n (omega (Ψ := Ψ) c.Λ) * reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n
          (Sum.inl ∘ Sum.inl : ι → BinaryExtendedVar ι Φ Ψ) y ∈
        T * weightAtMost p (fun _ : BinaryExtendedVar ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (2 * k + 2 : ℕ) from hS _ hh
  intro y hy
  refine Submodule.mul_induction_on hy (fun m hm q hq => ?_) (fun a b ha hb => by rw [map_add, mul_add]; exact add_mem ha hb)
  refine Submodule.span_induction (p := fun m _ => frobeniusSymbol p n (omega (Ψ := Ψ) c.Λ) *
      reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl ∘ Sum.inl : ι → BinaryExtendedVar ι Φ Ψ) (m * q) ∈
        T * weightAtMost p (fun _ : BinaryExtendedVar ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (2 * k + 2 : ℕ))
    (fun P hP => ?_) (by simp) (fun a b _ _ ha hb => by rw [add_mul, map_add, mul_add]; exact add_mem ha hb)
    (fun r a _ ha => by rw [smul_mul_assoc, map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r ha) hm
  rw [map_mul, ← mul_assoc]
  exact mul_mem_mul_weight_at_most_of_add_le T (hAux P hP) (hDegreeAux3 _ _ hq) (by push_cast; linarith)

end ArithmeticCore.Flat
