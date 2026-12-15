/- Reading edition
Constructs an injective algebra homomorphism from entire functions on ℂ² to formal power
series and proves compatibility with translations and directional derivatives.
-/

module
public import P.Consequences.E.EntireTwoVariablePartialDerivatives
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section
namespace ArithmeticResults.EllipticTorsionTheory
open MvPowerSeries _root_.ArithmeticResults.EllipticTorsionTheory.EntirePartialDerivs

namespace EntireJetLaws

variable {f g : (Fin 2 → ℂ) → ℂ}

theorem coeff_jets (x : Fin 2 → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (taylorSeries3 x f) = (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (partialDeriv 0)^[μ 0] ((partialDeriv 1)^[μ 1] f) x := rfl

theorem constantCoeff_jets (x : Fin 2 → ℂ) : constantCoeff (taylorSeries3 x f) = f x := by
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_jets]

theorem taylor_series_add4 (hf : f ∈ entireFunctions) (hg : g ∈ entireFunctions) (x : Fin 2 →
    ℂ) : taylorSeries3 x (f + g) = taylorSeries3 x f + taylorSeries3 x g := by
  ext μ
  rw [map_add, coeff_jets, coeff_jets, coeff_jets, iterate_partial_deriv_add hf hg, iterate_partial_deriv_add
      (iterate_partial_deriv_mem hf 1 _) (iterate_partial_deriv_mem hg 1 _)]
  simp [mul_add]

theorem taylor_series_smul3 (hf : f ∈ entireFunctions) (c : ℂ) (x : Fin 2 → ℂ) : taylorSeries3 x (c • f) = c • taylorSeries3 x f := by
  ext μ
  rw [map_smul, coeff_jets, coeff_jets, iterate_deriv_const_smul hf, iterate_deriv_const_smul (iterate_partial_deriv_mem hf 1 _)]
  simp [smul_eq_mul]
  ring

theorem jets_partial_deriv (hf : f ∈ entireFunctions) (x : Fin 2 → ℂ) (i : Fin 2) :
    taylorSeries3 x (partialDeriv i f) = pderiv i (taylorSeries3 x f) := by
  ext μ
  rw [coeff_pderiv, coeff_jets, coeff_jets]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      add_zero, iterate_partial_deriv_comm hf]
    rw [Nat.factorial_succ, Function.iterate_succ_apply]
    push_cast
    field_simp
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
      add_zero, ← Function.iterate_succ_apply (partialDeriv 1)]
    rw [Nat.factorial_succ]
    push_cast
    field_simp

theorem binary_multiindex_induction2 {P : (Fin 2 →₀ ℕ) → Prop} (h₀ : P 0) (h : ∀ μ i, P μ → P (μ + Finsupp.single i 1))
    (μ : Fin 2 →₀ ℕ) : P μ := by
  refine Finsupp.induction μ h₀ fun a b ν _ hb hν => ?_
  clear hb
  induction b with
  | zero => simpa using hν
  | succ b ih => rw [Finsupp.single_add, add_right_comm]; exact h _ _ ih

theorem coeff_add_single_eq_inv_mul_pderiv (F : BivariatePowerSeries ℂ) (ν : Fin 2 →₀ ℕ) (i : Fin 2) :
    coeff (ν + Finsupp.single i 1) F = ((ν i : ℂ) + 1)⁻¹ * coeff ν (pderiv i F) := by
  rw [coeff_pderiv, mul_comm, mul_inv_cancel_right₀ (Nat.cast_add_one_ne_zero _)]

theorem partial_deriv_zero (i : Fin 2) : partialDeriv i 0 = 0 := partial_deriv_const 0 i

theorem jets_zero (x : Fin 2 → ℂ) : taylorSeries3 x 0 = 0 := by
  ext μ
  rw [coeff_jets, Function.iterate_fixed (partial_deriv_zero 1), Function.iterate_fixed (partial_deriv_zero 0)]
  simp

theorem taylor_series_one (x : Fin 2 → ℂ) : taylorSeries3 x 1 = 1 := by
  refine pderiv.ext (fun i => ?_) ?_
  · rw [← jets_partial_deriv (one_mem entireFunctions), show (1 : (Fin 2 → ℂ) → ℂ) = fun _ => 1 from rfl, partial_deriv_const,
      jets_zero, pderiv_one]
  · rw [constantCoeff_jets, map_one]
    rfl

theorem taylor_series_mul4 (hf : f ∈ entireFunctions) (hg : g ∈ entireFunctions) (x : Fin 2 →
    ℂ) : taylorSeries3 x (f * g) = taylorSeries3 x f * taylorSeries3 x g := by
  suffices h : ∀ μ f g, f ∈ entireFunctions → g ∈ entireFunctions → coeff μ (taylorSeries3 x (f * g)) =
      coeff μ (taylorSeries3 x f * taylorSeries3 x g) from
    MvPowerSeries.ext fun μ => h μ f g hf hg
  refine binary_multiindex_induction2 (fun f g _ _ => ?_) fun ν i ih f g hf hg => ?_
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_jets,
      constantCoeff_jets, constantCoeff_jets]
    rfl
  · rw [coeff_add_single_eq_inv_mul_pderiv, coeff_add_single_eq_inv_mul_pderiv, ← jets_partial_deriv (mul_mem hf hg),
      partial_deriv_mul hf hg,
      taylor_series_add4 (mul_mem (partial_deriv_mem_entire hf i) hg) (mul_mem hf (partial_deriv_mem_entire hg i)), map_add,
      ih _ _ (partial_deriv_mem_entire hf i) hg, ih _ _ hf (partial_deriv_mem_entire hg i), Derivation.leibniz, ← jets_partial_deriv hf,
      ← jets_partial_deriv hg, smul_eq_mul, smul_eq_mul, map_add, add_comm (coeff ν (taylorSeries3 x f * _)),
          mul_comm (taylorSeries3 x g)]

def jetsAlgHom (x : Fin 2 → ℂ) : entireFunctions →ₐ[ℂ] BivariatePowerSeries ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun f => taylorSeries3 x f
      map_add' := fun f g => taylor_series_add4 f.2 g.2 x
      map_smul' := fun c f => taylor_series_smul3 f.2 c x }
    (taylor_series_one x) fun f g => taylor_series_mul4 f.2 g.2 x

theorem jets_translate (f : (Fin 2 → ℂ) → ℂ) (x y : Fin 2 → ℂ) : taylorSeries3 x (fun z => f (z + y)) = taylorSeries3 (x + y) f := by
  ext μ
  rw [coeff_jets, coeff_jets, iterate_deriv_translate, iterate_deriv_translate]

theorem deriv_line_eq_fderiv2 (hf : f ∈ entireFunctions) (x v : Fin 2 → ℂ) :
    deriv (fun t : ℂ => f (x + t • v)) = fun t => fderiv ℂ f (x + t • v) v := by
  funext t
  have hl : HasDerivAt (fun t : ℂ => x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact ((differentiable_at_of_mem hf _).hasFDerivAt.comp_hasDerivAt t hl).deriv

theorem fderiv_eq_sum_partial_derivs (v : Fin 2 → ℂ) :
    (fun z => fderiv ℂ f z v) = v 0 • partialDeriv 0 f + v 1 • partialDeriv 1 f := funext fun z => by
  have hWitness : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
    ext j
    fin_cases j <;> simp
  conv_lhs => rw [hWitness]
  simp [partialDeriv]

theorem jets_directional_deriv (hf : f ∈ entireFunctions) (x v : Fin 2 → ℂ) :
    taylorSeries3 x (fun z => fderiv ℂ f z v) = directionalDeriv3 v (taylorSeries3 x f) := by
  rw [fderiv_eq_sum_partial_derivs, taylor_series_add4 (entireFunctions.smul_mem (partial_deriv_mem_entire hf 0) _)
      (entireFunctions.smul_mem (partial_deriv_mem_entire hf 1) _),
    taylor_series_smul3 (partial_deriv_mem_entire hf 0), taylor_series_smul3 (partial_deriv_mem_entire hf 1),
        jets_partial_deriv hf, jets_partial_deriv hf, directionalDeriv3,
    Fin.sum_univ_two]

theorem iterate_directional_deriv_entire (hf : f ∈ entireFunctions) (v : Fin 2 → ℂ) (k : ℕ) :
    (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f ∈ entireFunctions := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact Function.iterate_succ_apply _ _ _ ▸ ih (fderiv_apply_mem_entire hf v)

theorem iterate_directional_deriv_jets (hf : f ∈ entireFunctions) (x v : Fin 2 → ℂ) (k : ℕ) :
    (directionalDeriv3 v)^[k] (taylorSeries3 x f) = taylorSeries3 x ((fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ← jets_directional_deriv hf, ih (fderiv_apply_mem_entire hf v),
      Function.iterate_succ_apply]

theorem iteratedDeriv_line_eq_directional (hf : f ∈ entireFunctions) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) =
      fun t => (fun (g : (Fin 2 → ℂ) → ℂ) z => fderiv ℂ g z v)^[k] f (x + t • v) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [iteratedDeriv_succ', deriv_line_eq_fderiv2 hf, ih (fderiv_apply_mem_entire hf v), Function.iterate_succ_apply]

theorem iteratedDeriv_line_zero_eq_jet (hf : f ∈ entireFunctions) (x v : Fin 2 → ℂ) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (x + t • v)) 0 = constantCoeff ((directionalDeriv3 v)^[k] (taylorSeries3 x f)) := by
  rw [iteratedDeriv_line_eq_directional hf, iterate_directional_deriv_jets hf, constantCoeff_jets]
  simp only [zero_smul, add_zero]

theorem eq_zero_of_jets_eq_zero (hf : f ∈ entireFunctions) (x : Fin 2 → ℂ) (h : taylorSeries3 x f = 0) : f = 0 := funext fun z => by
  have hk : ∀ k, iteratedDeriv k (fun t : ℂ => f (x + t • (z - x))) 0 = 0 := fun k => by
    rw [iteratedDeriv_line_zero_eq_jet hf, h, Function.iterate_fixed (by simp [directionalDeriv3]), map_zero]
  have hd : Differentiable ℂ fun t : ℂ => f (x + t • (z - x)) := fun t =>
    (differentiable_at_of_mem hf _).comp t ((differentiableAt_id.smul_const _).const_add x)
  have e := Complex.taylorSeries_eq_of_entire hd 0 1
  simp only [hk, smul_zero, tsum_zero, one_smul, add_sub_cancel] at e
  exact e.symm

end EntireJetLaws

open EntireJetLaws in
theorem entire_jet_laws : EntireJetLaws := fun x =>
  ⟨⟨jetsAlgHom x, (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (eq_zero_of_jets_eq_zero f.2 x hf), fun _ => rfl⟩,
    fun _ hf => ⟨fun i => ⟨partial_deriv_mem_entire hf i, jets_partial_deriv hf x i⟩, jets_translate _ x,
      iteratedDeriv_line_zero_eq_jet hf x⟩⟩

end ArithmeticResults.EllipticTorsionTheory
