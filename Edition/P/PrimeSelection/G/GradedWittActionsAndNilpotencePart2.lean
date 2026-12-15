/- Reading edition
Tracks weight shifts across graded operator blocks and proves that polynomials with zero
constant term act nilpotently, making those with constant term one act invertibly.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2
import P.CoordinateModels.S.ScaledWeightPredicatesOnMonomials

noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (WittMultiIndex CoordIndex CoordPolynomial dualIndexWeight)
open AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedFamilies (weight_eq_sum_fintype scaledWeight_add scaledWeight_single)

section Degrees
variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem label_weight_add (ω : ι → ℝ) (t s : CoordIndex dep → ℕ) :
    weightedCoordSum p ω (t + s) = weightedCoordSum p ω t + weightedCoordSum p ω s := by
  simp only [weightedCoordSum, scaledCoord2, Pi.add_apply, Nat.cast_add, add_div, mul_add,
    Finset.sum_add_distrib]

private theorem label_weight_eq_dual_index_weight (ω : ι → ℝ) (s : WittMultiIndex dep) :
    weightedCoordSum p ω s = dualIndexWeight p ω s := by
  rw [dualIndexWeight, weight_eq_sum_fintype]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [scaledCoord2]
  ring

variable (p) in
private def HasWeightAndDegreeShift (a : WittMultiIndex dep) (t u : CoordIndex dep → ℕ) : Prop :=
  (∀ ω : ι → ℝ, weightedCoordSum p ω u = weightedCoordSum p ω t + dualIndexWeight p ω a) ∧
    ∑ β, t β + ∑ β, a β ≤ ∑ β, u β

private theorem weight_degree_shift_comp {a b : WittMultiIndex dep} {t e u : CoordIndex dep → ℕ} (hb : HasWeightAndDegreeShift p b t e)
    (ha : HasWeightAndDegreeShift p a e u) : HasWeightAndDegreeShift p (a + b) t u := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [ha.1, hb.1, scaledWeight_add]
    ring
  · have hsum : ∑ β, (a + b) β = ∑ β, a β + ∑ β, b β := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := hb.2
    have := ha.2
    omega

private theorem weight_degree_shift_add_index (t : CoordIndex dep → ℕ) (s : WittMultiIndex dep) : HasWeightAndDegreeShift p s t (t + s) := by
  refine ⟨fun ω => by rw [label_weight_add, label_weight_eq_dual_index_weight], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, le_refl]

end Degrees

private theorem dual_weight_eq_single_of_same_slot {p : ℕ} {ι : Type} {dep : ι → ℕ} {β : CoordIndex dep} {s : WittMultiIndex dep}
    (hs : (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ dualIndexWeight p 1 s = 1 / (p : ℝ) ^ β.1.2)
    (ω : ι → ℝ) : dualIndexWeight p ω s = dualIndexWeight p ω (Finsupp.single β 1) := by
  have key : dualIndexWeight p ω s = ω β.1.1 * dualIndexWeight p 1 s := by
    rw [dualIndexWeight, dualIndexWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' hβ' => ?_
    rw [(hs.1 β' hβ').1, Pi.one_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [key, hs.2, scaledWeight_single]
  ring

namespace GradedWittAction
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (Z : GradedWittAction p dep)

private def HasBlockRelation (R : (CoordIndex dep → ℕ) → (CoordIndex dep → ℕ) → Prop) (f : Z.N.toSubmoduleModel.endomorphismAlgebra) : Prop :=
  ∀ t u, Z.G.π u * f * Z.G.π t ≠ 0 → R t u

private theorem sum_projections_eq_one : ∑ u ∈ Z.G.π.support, Z.G.π u = 1 := Z.G.total

private theorem eq_sum_blocks (f : Z.N.toSubmoduleModel.endomorphismAlgebra) :
    f = ∑ u ∈ Z.G.π.support, ∑ t ∈ Z.G.π.support, Z.G.π u * f * Z.G.π t := by
  calc f = (∑ u ∈ Z.G.π.support, Z.G.π u) * f * ∑ t ∈ Z.G.π.support, Z.G.π t := by
        rw [Z.sum_projections_eq_one, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _

private theorem block_mul_eq_sum (f g : Z.N.toSubmoduleModel.endomorphismAlgebra) (t u : CoordIndex dep → ℕ) :
    Z.G.π u * (f * g) * Z.G.π t =
      ∑ e ∈ Z.G.π.support, Z.G.π u * f * Z.G.π e * (Z.G.π e * g * Z.G.π t) := by
  rw [show f * g = f * (∑ e ∈ Z.G.π.support, Z.G.π e) * g by rw [Z.sum_projections_eq_one, mul_one],
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← Z.G.idem e]
  simp only [mul_assoc]

private theorem zero_has_block_relation (R : (CoordIndex dep → ℕ) → (CoordIndex dep → ℕ) → Prop) : Z.HasBlockRelation R 0 :=
  fun _ _ h => (h (by rw [mul_zero, zero_mul])).elim

private theorem block_relation_add {R : (CoordIndex dep → ℕ) → (CoordIndex dep → ℕ) → Prop} {f g : Z.N.toSubmoduleModel.endomorphismAlgebra}
    (hf : Z.HasBlockRelation R f) (hg : Z.HasBlockRelation R g) : Z.HasBlockRelation R (f + g) := fun t u h => by
  rw [mul_add, add_mul] at h
  by_cases hProductZero : Z.G.π u * f * Z.G.π t = 0
  · rw [hProductZero, zero_add] at h
    exact hg t u h
  · exact hf t u hProductZero

private theorem block_relation_sum {R : (CoordIndex dep → ℕ) → (CoordIndex dep → ℕ) → Prop} {κ : Type} (s : Finset κ)
    (f : κ → Z.N.toSubmoduleModel.endomorphismAlgebra) (h : ∀ k ∈ s, Z.HasBlockRelation R (f k)) : Z.HasBlockRelation R (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Z.HasBlockRelation R) (fun _ _ => Z.block_relation_add) (Z.zero_has_block_relation R) h

private theorem block_relation_smul {R : (CoordIndex dep → ℕ) → (CoordIndex dep → ℕ) → Prop} {f : Z.N.toSubmoduleModel.endomorphismAlgebra}
    (c : PrimeFieldClosure2 p) (hf : Z.HasBlockRelation R f) : Z.HasBlockRelation R (c • f) := fun t u h =>
  hf t u fun h0 => h (by rw [mul_smul_comm, smul_mul_assoc, h0, smul_zero])

private theorem block_relation_mul_of_comp {R R' R'' : (CoordIndex dep → ℕ) → (CoordIndex dep → ℕ) → Prop}
    {f g : Z.N.toSubmoduleModel.endomorphismAlgebra} (hf : Z.HasBlockRelation R f) (hg : Z.HasBlockRelation R' g)
    (h : ∀ t e u, R' t e → R e u → R'' t u) : Z.HasBlockRelation R'' (f * g) := fun t u hNonzero => by
  rw [Z.block_mul_eq_sum] at hNonzero
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNonzero
  exact h t e u (hg t e (right_ne_zero_of_mul he)) (hf e u (left_ne_zero_of_mul he))

private theorem block_relation_of_shift {R : (CoordIndex dep → ℕ) → (CoordIndex dep → ℕ) → Prop}
    {f : Z.N.toSubmoduleModel.endomorphismAlgebra} (s : CoordIndex dep → ℕ) (hf : ∀ t, f * Z.G.π t = Z.G.π (t + s) * f)
    (hR : ∀ t, R t (t + s)) : Z.HasBlockRelation R f := fun t u hNonzero => by
  by_cases hu : u = t + s
  · exact hu ▸ hR t
  · rw [mul_assoc, hf, ← mul_assoc, Z.G.trace_zero_on_real_span u _ hu, zero_mul] at hNonzero
    exact (hNonzero rfl).elim

private theorem block_relation_mono {R R' : (CoordIndex dep → ℕ) → (CoordIndex dep → ℕ) → Prop} {f : Z.N.toSubmoduleModel.endomorphismAlgebra}
    (hf : Z.HasBlockRelation R f) (h : ∀ t u, R t u → R' t u) : Z.HasBlockRelation R' f :=
  fun t u hNonzero => h t u (hf t u hNonzero)

section FieldSection
variable [Fintype ι]

private theorem one_has_zero_shift : Z.HasBlockRelation (HasWeightAndDegreeShift p 0) 1 :=
  Z.block_relation_of_shift 0 (fun t => by rw [add_zero, one_mul, mul_one]) fun t => by
    simpa using weight_degree_shift_add_index (p := p) t 0

private theorem variable_action_has_shift (β : CoordIndex dep) :
    Z.HasBlockRelation (HasWeightAndDegreeShift p (Finsupp.single β 1)) (Z.ϱ (MvPolynomial.X β)) := by
  rw [Z.generator]
  refine Z.block_relation_add (Z.block_relation_of_shift (Pi.single β 1) (Z.exists_uniform_gram_eq β) fun t => ?_)
    (Z.block_relation_sum _ _ fun s hs => Z.block_relation_of_shift s (Z.hCommute β s) fun t => ?_)
  · rw [← Finsupp.single_eq_pi_single]
    exact weight_degree_shift_add_index t _
  · have hl := Z.hChain3 β s hs
    have hNonzero : s ≠ 0 := by
      rintro rfl
      have h0 := hl.2
      simp only [dualIndexWeight, map_zero] at h0
      exact one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
        h0.symm
    obtain ⟨β', hβ'⟩ := Finsupp.ne_iff.1 hNonzero
    refine ⟨fun ω => ?_, ?_⟩
    · rw [(weight_degree_shift_add_index (p := p) t s).1, dual_weight_eq_single_of_same_slot hl]
    · have h1 : 1 ≤ ∑ γ, s γ :=
        (Nat.one_le_iff_ne_zero.2 hβ').trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β'))
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.add_apply, Finset.sum_add_distrib]
      omega

private theorem variable_power_action_has_shift (β : CoordIndex dep) (k : ℕ) :
    Z.HasBlockRelation (HasWeightAndDegreeShift p (Finsupp.single β k)) (Z.ϱ (MvPolynomial.X β) ^ k) := by
  induction k with
  | zero =>
    rw [Finsupp.single_zero, pow_zero]
    exact Z.one_has_zero_shift
  | succ k ih =>
    rw [pow_succ, Finsupp.single_add]
    exact Z.block_relation_mul_of_comp ih (Z.variable_action_has_shift β) fun _ _ _ hb ha => weight_degree_shift_comp hb ha

private theorem monomial_action_has_shift (a : WittMultiIndex dep) :
    Z.HasBlockRelation (HasWeightAndDegreeShift p a) (Z.ϱ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    exact Z.one_has_zero_shift
  | add a b ha hb =>
    rw [← mul_one (1 : PrimeFieldClosure2 p), ← MvPolynomial.monomial_mul_monomial, map_mul]
    exact Z.block_relation_mul_of_comp ha hb fun _ _ _ hb' ha' => weight_degree_shift_comp hb' ha'
  | single β k =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    exact Z.variable_power_action_has_shift β k

end FieldSection

private theorem nilpotent_of_constant_coeff_zero [Finite ι] (ψ : CoordPolynomial (PrimeFieldClosure2 p) dep)
    (hψ : MvPolynomial.constantCoeff ψ = 0) : IsNilpotent (Z.ϱ ψ) := by
  have := Fintype.ofFinite ι
  have hRelStep : Z.HasBlockRelation (fun t u => ∑ β, t β + 1 ≤ ∑ β, u β) (Z.ϱ ψ) := by
    rw [MvPolynomial.as_sum ψ, map_sum]
    refine Z.block_relation_sum _ _ fun a ha => ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 ha (by rwa [← MvPolynomial.constantCoeff_eq])
    obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 ha0
    have h1 : 1 ≤ ∑ γ, a γ :=
      (Nat.one_le_iff_ne_zero.2 hβ).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
    rw [show MvPolynomial.monomial a (ψ.coeff a) = ψ.coeff a • MvPolynomial.monomial a 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Z.block_relation_smul _ (Z.block_relation_mono (Z.monomial_action_has_shift a) fun t u h => by have := h.2; omega)
  have hRelPow : ∀ m : ℕ, Z.HasBlockRelation (fun t u => ∑ β, t β + m ≤ ∑ β, u β) (Z.ϱ ψ ^ m) := fun m => by
    induction m with
    | zero =>
      exact Z.block_relation_of_shift 0 (fun t => by rw [add_zero, pow_zero, one_mul, mul_one])
        fun t => by simp
    | succ m ih =>
      rw [pow_succ]
      exact Z.block_relation_mul_of_comp ih hRelStep fun _ _ _ h h' => by omega
  set top := Z.G.π.support.sup fun u => ∑ β, u β
  refine ⟨top + 1, ?_⟩
  rw [Z.eq_sum_blocks (Z.ϱ ψ ^ (top + 1))]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
  by_contra hNonzero
  have hle : ∑ β, u β ≤ top := Finset.le_sup (f := fun u => ∑ β, u β) hu
  have := hRelPow (top + 1) t u hNonzero
  omega

end GradedWittAction

theorem monomialShiftAndUnits : gradingShiftUnit := by
  intro p _ ι _ _ dep Z
  refine ⟨fun a t u h ω => (Z.monomial_action_has_shift a t u h).1 ω, fun φ hφ => ?_⟩
  have hψ : MvPolynomial.constantCoeff (φ - 1) = 0 := by rw [map_sub, hφ, map_one, sub_self]
  have h := (Z.nilpotent_of_constant_coeff_zero (φ - 1) hψ).isUnit_one_add
  rwa [map_sub, map_one, add_sub_cancel] at h

end ArithmeticCore.PrimeBounds
