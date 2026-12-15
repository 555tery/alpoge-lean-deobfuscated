/- Reading edition
Defines a residue sum on adele-like functions over places of a function field. It proves
linearity and vanishing on constants and divisor spaces, and an approximation statement
when residues of multiples vanish.
-/

module
public import P.AdditionalResults.R.ResidueDualityForRepartitions
public import P.AdditionalResults.R.ResidueChangeOfVariableRules

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable (k) in
def residueSum (x : F) (α : Place2 k F → F) : k := ∑ᶠ P : Place2 k F, localBallFamily k x P (α P)

theorem adeles_mul_mem {α β : Place2 k F → F} (hα : α ∈ adeleSpace k F) (hβ : β ∈ adeleSpace k F) : α * β ∈ adeleSpace k F := by
  obtain ⟨D, hD⟩ := hα
  obtain ⟨E, hE⟩ := hβ
  exact ⟨D + E, fun P => by
    simpa [map_mul, WithZero.exp_add] using mul_le_mul' (hD P) (hE P)⟩

theorem adeles_pow_mem {α : Place2 k F → F} (hα : α ∈ adeleSpace k F) (n : ℕ) : α ^ n ∈ adeleSpace k F := by
  induction n with
  | zero => rw [pow_zero]; exact constant_mem_adeles 1
  | succ n ih => simpa [pow_succ] using adeles_mul_mem ih hα

theorem adeles_smul_mem {α : Place2 k F → F} (hα : α ∈ adeleSpace k F) (c : k) : c • α ∈ adeleSpace k F := by
  obtain ⟨D, hD⟩ := hα
  exact ⟨D, (boundedAdeleSpace D).smul_mem c hD⟩

theorem adeles_mem_of_finite_bad {α : Place2 k F → F} (h : {P : Place2 k F | ¬ P.1 (α P) ≤ 1}.Finite) :
    α ∈ adeleSpace k F := by
  classical
  refine ⟨Finsupp.onFinset h.toFinset
    (fun P => if P ∈ h.toFinset then WithZero.log (P.1 (α P)) else 0)
    (fun P hP => by by_contra hc; exact hP (ite_eq_right hc)), fun P => ?_⟩
  rw [Finsupp.onFinset_apply]
  split_ifs with hP
  · have hS : ¬ P.1 (α P) ≤ 1 := by simpa using hP
    have h0 : P.1 (α P) ≠ 0 := fun e => hS (e ▸ zero_le)
    rw [WithZero.exp_log h0]
  · have hS : P.1 (α P) ≤ 1 := by simpa using hP
    simpa using hS

variable {x : F} (hx : isSeparatingParameter k x)
include hx

private theorem exists_canonical_pair : ∃ ω : (Place2 k F → F) →ₗ[k] k, IsDifferentialWithDivisor ω (differentialDivisor k x) ∧
    ∀ α ∈ adeleSpace k F, residueSum k x α = ω α := by
  obtain ⟨ω, hW, hω⟩ := exists_residue_sum_differential hx
  exact ⟨ω, hW, fun α hα => (hω α hα).symm⟩

theorem residueSum_add {α β : Place2 k F → F} (hα : α ∈ adeleSpace k F) (hβ : β ∈ adeleSpace k F) :
    residueSum k x (α + β) = residueSum k x α + residueSum k x β := by
  obtain ⟨ω, -, hω⟩ := exists_canonical_pair hx
  rw [hω _ (add_mem hα hβ), hω _ hα, hω _ hβ, map_add]

theorem residueSum_smul {α : Place2 k F → F} (hα : α ∈ adeleSpace k F) (c : k) :
    residueSum k x (c • α) = c * residueSum k x α := by
  obtain ⟨ω, -, hω⟩ := exists_canonical_pair hx
  rw [hω _ (adeles_smul_mem hα c), hω _ hα, map_smul, smul_eq_mul]

theorem residueSum_sub {α β : Place2 k F → F} (hα : α ∈ adeleSpace k F) (hβ : β ∈ adeleSpace k F) :
    residueSum k x (α - β) = residueSum k x α - residueSum k x β := by
  obtain ⟨ω, -, hω⟩ := exists_canonical_pair hx
  rw [hω _ (sub_mem hα hβ), hω _ hα, hω _ hβ, map_sub]

theorem residueSum_finset_sum {ι : Type} (s : Finset ι) {α : ι → Place2 k F → F} (hα : ∀ i ∈ s, α i ∈ adeleSpace k F) :
    residueSum k x (∑ i ∈ s, α i) = ∑ i ∈ s, residueSum k x (α i) := by
  obtain ⟨ω, -, hω⟩ := exists_canonical_pair hx
  rw [hω _ (Submodule.sum_mem _ hα), map_sum]
  exact Finset.sum_congr rfl fun i hi => (hω _ (hα i hi)).symm

theorem residueSum_const (f : F) : residueSum k x (fun _ => f) = 0 := by
  obtain ⟨ω, hW, hω⟩ := exists_canonical_pair hx
  rw [hω _ (constant_mem_adeles f), hW.const]

theorem residueSum_of_mem_divisorSpace {α : Place2 k F → F} (hα : α ∈ boundedAdeleSpace (differentialDivisor k x)) :
    residueSum k x α = 0 := by
  obtain ⟨ω, hW, hω⟩ := exists_canonical_pair hx
  rw [hω _ ⟨_, hα⟩]
  exact (hW.kill _).2 le_rfl α hα

theorem residueSum_change_parameter {t : F} (ht : isSeparatingParameter k t) (α : Place2 k F → F) :
    residueSum k t α = residueSum k x (derivWithRespectTo k x t • α) := by
  unfold residueSum
  refine finsum_congr fun P => ?_
  rw [residue_change_parameter hx ht P, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem exists_functional_residueSum {α : Place2 k F → F} (hα : α ∈ adeleSpace k F) :
    ∃ φ : F →ₗ[k] k, ∀ h : F, φ h = residueSum k x (h • α) := by
  obtain ⟨ω, -, hω⟩ := exists_canonical_pair hx
  refine ⟨ω ∘ₗ LinearMap.smulRight (LinearMap.id : F →ₗ[k] F) α, fun h => ?_⟩
  rw [hω _ ((adeleSpace k F).smul_mem h hα)]
  rfl

theorem exists_const_approx_of_residues_vanish (B : Divisor3 k F) {α : Place2 k F → F} (hα : α ∈ adeleSpace k F)
    (h0 : ∀ h ∈ combinedStageValue (differentialDivisor k x - B), residueSum k x (h • α) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ boundedAdeleSpace B := by
  refine exists_global_of_residue_pairing_zero hx B hα fun h hh => ?_
  simpa [residueSum, mul_comm] using h0 h hh

end ArithmeticCore.FrobeniusProjectiveFiltration
