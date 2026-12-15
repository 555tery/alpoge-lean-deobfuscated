/- Reading edition
Shows definable function field families are closed under constants, subtraction, division
and scalar multiplication, bound genus uniformly, and handle quantifiers over functions of
bounded degree.
-/

import P.Vojta.C.CurveFunctionFieldDefinabilityInterface
noncomputable section
namespace ArithmeticCore.Vojta
namespace DefinableFrameTools
open MvPolynomial ValuedFunctionFields
open scoped Classical

theorem zpow_eq_toNat_mul_inv {K : Type} [Field K] (a : K) (n : ℤ) : a ^ n = a ^ n.toNat * (a ^ (-n).toNat)⁻¹ := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp
  · simp [zpow_neg]

section
variable (hD : DefinableLogic) (hT : DefinableComplexFunctions) (hK : DefinableFieldElements)
variable {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField}

theorem exists_bounded_genus (hPD : planeModelDegreeBounds) (hC : UniformlyFilteredDefinable Γ C) : ∃ g : Γ.P → ℕ, ShiftChainCondition g ∧ ∀ π x, genus2 ℂ (C π x).K ≤ g π := by
  obtain ⟨n, ofFunction, hn⟩ := hC.1
  refine ⟨fun π => n π ^ 2, ofFunction.pow (ShiftChainCondition.const 2), fun π x => ?_⟩
  obtain ⟨G, hG, hd, hz⟩ := hn π x
  exact (hPD ℂ (C π x).K (C π x).z G (n π) (C π x).top hG hd hz).2.1

include hT hK

theorem definableFunction_zero (hC : UniformlyFilteredDefinable Γ C) : definableFunctionFamily Γ C fun _ _ => 0 :=
  definableFunctionFamily.congr (hK.const hC hT.zero) fun _ _ => (map_zero _).symm

theorem definable_one4 (hC : UniformlyFilteredDefinable Γ C) : definableFunctionFamily Γ C fun _ _ => 1 :=
  definableFunctionFamily.congr (hK.const hC hT.one) fun _ _ => (map_one _).symm

theorem definableFunction_natCast (hC : UniformlyFilteredDefinable Γ C) {n : Γ.P → ℕ} (ofFunction : ShiftChainCondition n) : definableFunctionFamily Γ C fun π _ => (n π : (C π _).K) :=
  definableFunctionFamily.congr (hK.const hC (hT.nat ofFunction)) fun _ _ => (map_natCast _ _).symm

theorem definableFunction_sub (hC : UniformlyFilteredDefinable Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) (hψ : definableFunctionFamily Γ C ψ) :
    definableFunctionFamily Γ C fun π x => φ π x - ψ π x :=
  definableFunctionFamily.congr (hK.add hC hφ (hK.mul hC (hK.const hC (hT.neg hT.one)) hψ)) fun _ _ => by simp [sub_eq_add_neg]

theorem definableFunction_div (hC : UniformlyFilteredDefinable Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) (hψ : definableFunctionFamily Γ C ψ) :
    definableFunctionFamily Γ C fun π x => φ π x / ψ π x :=
  definableFunctionFamily.congr (hK.mul hC hφ (hK.inv hC hψ)) fun _ _ => div_eq_mul_inv _ _

theorem definableFunction_smul (hC : UniformlyFilteredDefinable Γ C) {a : ∀ π, Γ.X π → ℂ} {φ : ∀ π x, (C π x).K} (ha : IsDefinableValue Γ a) (hφ : definableFunctionFamily Γ C φ) :
    definableFunctionFamily Γ C fun π x => a π x • φ π x :=
  definableFunctionFamily.congr (hK.mul hC (hK.const hC ha) hφ) fun _ _ => Algebra.smul_def _ _

omit hT in
theorem definable_exists_bounded_degree {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : UniformlyFilteredDefinable Γ C) (tensor_map_ringHom : ShiftChainCondition e)
    (hb : ∀ π x f, R π x f → ∃ f', functionDegree ℂ f' ≤ e π ∧ R π x f') (hR : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) f,
      definableFunctionFamily Γ' (ρ.pullback5 C) f → UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : UniformlyDefinable Γ fun π x => ∃ f, R π x f :=
  UniformlyDefinable.congr (hK.ex (W := fun _ => Unit) (R := fun π x f => R π x (f ())) e hC tensor_map_ringHom
    (fun π x f h => let ⟨f', h1, h2⟩ := hb π x _ h; ⟨fun _ => f', fun _ => h1, h2⟩)
    fun Γ' ρ f hf => hR Γ' ρ (fun π x => f π x ()) (uniformlyDefinableFunctions.pullback4 hf (Hom.identity4 Γ') fun _ => ()))
    fun _ _ => ⟨fun ⟨f, h⟩ => ⟨fun _ => f, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

omit hT in
include hD in
theorem definable_forall_bounded_degree {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) (hC : UniformlyFilteredDefinable Γ C) (tensor_map_ringHom : ShiftChainCondition e)
    (hb : ∀ π x, (∀ f, functionDegree ℂ f ≤ e π → R π x f) → ∀ f, R π x f) (hR : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) f,
      definableFunctionFamily Γ' (ρ.pullback5 C) f → UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : UniformlyDefinable Γ fun π x => ∀ f, R π x f :=
  UniformlyDefinable.congr (hD.not (definable_exists_bounded_degree hK (R := fun π x f => ¬R π x f) e hC tensor_map_ringHom
    (fun π x f h => by_contra fun hn => h (hb π x (fun f' hf' => by_contra fun h' => hn ⟨f', hf', h'⟩) f))
    fun Γ' ρ f hf => hD.not (hR Γ' ρ f hf))) fun _ _ => not_exists_not.symm

end
end DefinableFrameTools
end ArithmeticCore.Vojta
