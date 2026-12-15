/- Reading edition
Applies Taylor expansions successively in two groups of variables to turn an analytic
translation identity into a formal factorization with an invertible multiplier.
-/

module
public import P.Consequences.T.TorsionMultiplicityEstimateFramework

@[expose] public section

noncomputable section
namespace ArithmeticResults.EllipticTorsionTheory
open MvPowerSeries

namespace FormalTranslationFromJets

theorem mem_entire_iff {φ : (Fin 2 → ℂ) → ℂ} : φ ∈ entireFunctions ↔ AnalyticOnNhd ℂ φ Set.univ := Iff.rfl

theorem translate_mem_entire_functions {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ entireFunctions) (y : Fin 2 → ℂ) : (fun z =>
    φ (z + y)) ∈ entireFunctions :=
  fun z _ => by
    have hy : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w + y) z := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (g := φ) (f := fun w => w + y) (hφ _ trivial) hy

def secondBlockPartial (i : Fin 2) (G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  fderiv ℂ G p (0, Pi.single i 1)

theorem analyticOnNhd_secondBlockPartial {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) :
    AnalyticOnNhd ℂ (secondBlockPartial i G) Set.univ := fun p _ =>
  (ContinuousLinearMap.apply ℂ ℂ ((0 : Fin 2 → ℂ), (Pi.single i 1 : Fin 2 → ℂ))).analyticAt _ |>.comp
    (hG.fderiv p trivial)

theorem analytic_iterate_secondBlockPartial {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) (n : ℕ) :
    AnalyticOnNhd ℂ ((secondBlockPartial i)^[n] G) Set.univ := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact analyticOnNhd_secondBlockPartial ih i

theorem partial_slice_eq_secondBlockPartial {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2)
    (a : Fin 2 → ℂ) : partialDeriv i (fun ε => G (a, ε)) = fun ε => secondBlockPartial i G (a, ε) := by
  funext ε
  have h := (hG (a, ε) trivial).differentiableAt.hasFDerivAt.comp ε (hasFDerivAt_prodMk_right a ε)
  unfold partialDeriv secondBlockPartial
  rw [show (fun ε => G (a, ε)) = G ∘ fun ε => (a, ε) from rfl, h.fderiv]
  rfl

theorem iterate_partial_slice_eq {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (i : Fin 2) (n : ℕ) (a : Fin 2 → ℂ) :
    (partialDeriv i)^[n] (fun ε => G (a, ε)) = fun ε => (secondBlockPartial i)^[n] G (a, ε) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, partial_slice_eq_secondBlockPartial (analytic_iterate_secondBlockPartial hG i n),
        Function.iterate_succ_apply']

def sliceJetCoeff (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) (a : Fin 2 → ℂ) : ℂ :=
  coeff μ (taylorSeries3 0 fun ε => U (a, ε))

theorem sliceJetCoeff_mem_entire {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hU : AnalyticOnNhd ℂ U Set.univ) (μ : Fin 2 →₀ ℕ) :
    sliceJetCoeff U μ ∈ entireFunctions := by
  have e : sliceJetCoeff U μ = fun a => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (secondBlockPartial 0)^[μ 0] ((secondBlockPartial 1)^[μ 1] U) (a, 0) := by
    funext a
    change _ * (partialDeriv 0)^[μ 0] ((partialDeriv 1)^[μ 1] fun ε => U (a, ε)) 0 = _
    rw [iterate_partial_slice_eq hU, iterate_partial_slice_eq (analytic_iterate_secondBlockPartial hU 1 _)]
  rw [e]
  intro a _
  have hp : AnalyticAt ℂ (fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ))) a := analyticAt_id.prod analyticAt_const
  exact analyticAt_const.mul (AnalyticAt.comp (f := fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ)))
    (analytic_iterate_secondBlockPartial (analytic_iterate_secondBlockPartial hU 1 _) 0 _ (a, 0) trivial) hp)

def iteratedJets (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) : BivariatePowerSeries (BivariatePowerSeries ℂ) := fun μ =>
    taylorSeries3 0 (sliceJetCoeff U μ)

theorem coeff_iteratedJets (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (iteratedJets U) = taylorSeries3 0 (sliceJetCoeff U μ) := rfl

theorem constant_coeff_taylor_series2 (x : Fin 2 → ℂ) (φ : (Fin 2 → ℂ) → ℂ) : constantCoeff (taylorSeries3 x φ) = φ x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change ((((0 : Fin 2 →₀ ℕ) 0).factorial * ((0 : Fin 2 →₀ ℕ) 1).factorial : ℕ) : ℂ)⁻¹ *
    (partialDeriv 0)^[(0 : Fin 2 →₀ ℕ) 0] ((partialDeriv 1)^[(0 : Fin 2 →₀ ℕ) 1] φ) x = φ x
  simp

theorem isUnit_iteratedJets {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hU3 : U 0 ≠ 0) : IsUnit (iteratedJets U) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_iteratedJets, isUnit_iff_constantCoeff,
    constant_coeff_taylor_series2, sliceJetCoeff, coeff_zero_eq_constantCoeff_apply, constant_coeff_taylor_series2]
  rw [Prod.zero_eq_mk] at hU3
  exact isUnit_iff_ne_zero.2 hU3

section Laws
variable (L : EntireJetLaws)
include L

theorem taylor_series_mul5 (x : Fin 2 → ℂ) {φ ψ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ entireFunctions) (hψ : ψ ∈ entireFunctions) :
    taylorSeries3 x (φ * ψ) = taylorSeries3 x φ * taylorSeries3 x ψ := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have h := hι (⟨φ, hφ⟩ * ⟨ψ, hψ⟩)
  rw [map_mul, hι, hι] at h
  exact h.symm

theorem jets_sum_smul (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) (c : κ → ℂ) {φ : κ → (Fin 2 → ℂ) → ℂ}
    (hφ : ∀ i, φ i ∈ entireFunctions) : taylorSeries3 x (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • taylorSeries3 x (φ i) := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have e : ((∑ i ∈ s, c i • (⟨φ i, hφ i⟩ : entireFunctions) : entireFunctions) : (Fin 2 → ℂ) → ℂ) = ∑ i ∈ s, c i • φ i := by simp
  rw [← e, ← hι, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hι]

theorem taylor_series_sum (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) {φ : κ → (Fin 2 → ℂ) → ℂ} (hφ : ∀ i, φ i ∈ entireFunctions) :
    taylorSeries3 x (∑ i ∈ s, φ i) = ∑ i ∈ s, taylorSeries3 x (φ i) := by
  simpa using jets_sum_smul L x s (fun _ => 1) hφ

theorem iterate_partial_mem_and_jets (x : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ entireFunctions) :
    (partialDeriv i)^[n] φ ∈ entireFunctions ∧ taylorSeries3 x ((partialDeriv i)^[n] φ) = (pderiv i)^[n] (taylorSeries3 x φ) := by
  induction n with
  | zero => exact ⟨hφ, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨h₁, h₂⟩ := ((L x).2 _ ih.1).1 i
    exact ⟨h₁, h₂.trans (congrArg _ ih.2)⟩

theorem jets_translated_coeff_eq_shift_coeff (x₀ : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ entireFunctions) (ν : Fin 2 →₀ ℕ) :
    (fun a => coeff ν (taylorSeries3 (x₀ + a) f)) ∈ entireFunctions ∧
      taylorSeries3 0 (fun a => coeff ν (taylorSeries3 (x₀ + a) f)) = coeff ν (shift (taylorSeries3 x₀ f)) := by
  obtain ⟨m₁, j₁⟩ := iterate_partial_mem_and_jets L x₀ 1 (ν 1) hf
  obtain ⟨m₀, j₀⟩ := iterate_partial_mem_and_jets L x₀ 0 (ν 0) m₁
  have e : (fun a => coeff ν (taylorSeries3 (x₀ + a) f)) = (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ •
      fun a => (partialDeriv 0)^[ν 0] ((partialDeriv 1)^[ν 1] f) (a + x₀) := by
    funext a
    change (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (partialDeriv 0)^[ν 0] ((partialDeriv 1)^[ν 1] f) (x₀ + a) =
      (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (partialDeriv 0)^[ν 0] ((partialDeriv 1)^[ν 1] f) (a + x₀)
    rw [add_comm]
  have m := translate_mem_entire_functions m₀ x₀
  refine ⟨e ▸ Subalgebra.smul_mem _ m _, ?_⟩
  have h := jets_sum_smul L 0 {()} (fun _ => (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹) (fun _ => m)
  simp only [Finset.sum_singleton] at h
  rw [e, h, ((L 0).2 _ m₀).2.1 x₀, zero_add, j₀, j₁]
  rfl

theorem jets_zero_translate {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ entireFunctions) (y : Fin 2 → ℂ) :
    taylorSeries3 0 (fun z => φ (z + y)) = taylorSeries3 y φ := by
  rw [((L 0).2 φ hφ).2.1 y, zero_add]

theorem jets_translation_identity {κ : Type} [Fintype κ] {f : (Fin 2 → ℂ) → ℂ} {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {g h : κ → (Fin 2 → ℂ) → ℂ} {x₀ x : Fin 2 → ℂ} (hf : f ∈ entireFunctions) (hU : AnalyticOnNhd ℂ U Set.univ)
    (hh : ∀ i, h i ∈ entireFunctions) (hfg : ∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) (a : Fin 2 → ℂ) :
    taylorSeries3 (x₀ + a) f * taylorSeries3 0 (fun ε => U (a, ε)) = ∑ i, g i a • taylorSeries3 x (h i) := by
  have m : (fun ε => U (a, ε)) ∈ entireFunctions := fun ε _ => by
    have hp : AnalyticAt ℂ (fun e : Fin 2 → ℂ => (a, e)) ε := analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (g := U) (f := fun e : Fin 2 → ℂ => (a, e)) (hU _ trivial) hp
  have e₁ : (fun ε => f (x₀ + a + ε) * U (a, ε)) = (fun ε => f (ε + (x₀ + a))) * fun ε => U (a, ε) := by
    funext ε; simp [add_comm]
  have e₂ : (fun ε => ∑ i, g i a * h i (x + ε)) = ∑ i, g i a • fun ε => h i (ε + x) := by
    funext ε; simp [add_comm]
  have k := congrArg (taylorSeries3 0) (funext (hfg a))
  rw [e₁, e₂, taylor_series_mul5 L 0 (translate_mem_entire_functions hf _) m, jets_sum_smul L 0 _ _ fun i =>
      translate_mem_entire_functions (hh i) x,
    jets_zero_translate L hf] at k
  rw [k]
  exact Finset.sum_congr rfl fun i _ => by rw [jets_zero_translate L (hh i)]

end Laws

theorem formal_factorization_of_jet_laws (L : EntireJetLaws) : FormalTranslationFactorization := by
  intro κ _ f U g h x₀ x hf hU hU3 hgh hfg
  refine ⟨iteratedJets U, isUnit_iteratedJets hU3, MvPowerSeries.ext fun μ => ?_⟩
  have hMem8 := fun ν => (jets_translated_coeff_eq_shift_coeff L x₀ hf ν).1
  have key : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (taylorSeries3 (x₀ + a) f)) * sliceJetCoeff U p.2) =
      ∑ i, coeff μ (taylorSeries3 x (h i)) • g i := by
    funext a
    have k := congrArg (coeff μ) (jets_translation_identity L hf hU (fun i => (hgh i).2) hfg a)
    rw [coeff_mul, map_sum] at k
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, sliceJetCoeff, coeff_smul] at k ⊢
    rw [k]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc coeff μ (shift (taylorSeries3 x₀ f) * iteratedJets U)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, taylorSeries3 0 (fun a => coeff p.1 (taylorSeries3 (x₀ +
          a) f)) * taylorSeries3 0 (sliceJetCoeff U p.2) := by
        rw [coeff_mul]
        exact Finset.sum_congr rfl fun p _ => by rw [(jets_translated_coeff_eq_shift_coeff L x₀ hf p.1).2, coeff_iteratedJets]
    _ = taylorSeries3 0 (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (taylorSeries3 (x₀ +
        a) f)) * sliceJetCoeff U p.2) := by
        rw [taylor_series_sum L 0 (Finset.HasAntidiagonal.antidiagonal μ)
          (φ := fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => (fun a => coeff p.1 (taylorSeries3 (x₀ + a) f)) * sliceJetCoeff U p.2)
          fun p => Subalgebra.mul_mem _ (hMem8 p.1) (sliceJetCoeff_mem_entire hU p.2)]
        exact Finset.sum_congr rfl fun p _ => (taylor_series_mul5 L 0 (hMem8 p.1) (sliceJetCoeff_mem_entire hU p.2)).symm
    _ = ∑ i, coeff μ (taylorSeries3 x (h i)) • taylorSeries3 0 (g i) := by rw [key, jets_sum_smul L 0 _ _ fun i => (hgh i).1]
    _ = coeff μ (∑ i, C (taylorSeries3 0 (g i)) * map C (taylorSeries3 x (h i))) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_map, smul_eq_C_mul, mul_comm]

end FormalTranslationFromJets

theorem formal_translation_from_jets : FormalTranslationFromJets := FormalTranslationFromJets.formal_factorization_of_jet_laws

end ArithmeticResults.EllipticTorsionTheory
