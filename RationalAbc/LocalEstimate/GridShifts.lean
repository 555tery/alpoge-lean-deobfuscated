import RationalAbc.LocalEstimate.GridAction

/-!
# Monomial shifts and units

Insert the sum of the grid projections between two operators to compose
their support relations. The resulting monomial bound gives a uniform
nilpotence exponent for elements with zero constant coefficient. Applying
this to φ − 1 gives invertibility when φ has constant coefficient one.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.WeightedPoint
open RationalAbcReading.Certificates renaming PrimeFieldClosure → ResidueField
open RationalAbcReading.WeightedCount.Support
open scoped NNReal

noncomputable section

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M76083 · lines 59–211 · adapted
namespace GridAction
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
  {W : Type} [AddCommGroup W] [Module (ResidueField p) W]
  {A : Subalgebra (ResidueField p) (Module.End (ResidueField p) W)}
  (Z : GridAction p dep A)

def SupportedOn (R : (WittCoordIdx dep → ℕ) → (WittCoordIdx dep → ℕ) → Prop) (f : A) : Prop :=
  ∀ t u, Z.grid u * f * Z.grid t ≠ 0 → R t u

private theorem sum_grid : ∑ u ∈ Z.grid.support, Z.grid u = 1 := Z.total

private theorem sum_blocks (f : A) :
    f = ∑ u ∈ Z.grid.support, ∑ t ∈ Z.grid.support, Z.grid u * f * Z.grid t := by
  calc f = (∑ u ∈ Z.grid.support, Z.grid u) * f * ∑ t ∈ Z.grid.support, Z.grid t := by
        rw [Z.sum_grid, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _

private theorem mul_block (f g : A) (t u : WittCoordIdx dep → ℕ) :
    Z.grid u * (f * g) * Z.grid t =
      ∑ e ∈ Z.grid.support, Z.grid u * f * Z.grid e * (Z.grid e * g * Z.grid t) := by
  rw [show f * g = f * (∑ e ∈ Z.grid.support, Z.grid e) * g by rw [Z.sum_grid, mul_one],
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← Z.idem e]
  simp only [mul_assoc]

private theorem supported_zero (R : (WittCoordIdx dep → ℕ) → (WittCoordIdx dep → ℕ) → Prop) : Z.SupportedOn R 0 :=
  fun _ _ h => (h (by rw [mul_zero, zero_mul])).elim

private theorem supported_add {R : (WittCoordIdx dep → ℕ) → (WittCoordIdx dep → ℕ) → Prop} {f g : A}
    (hf : Z.SupportedOn R f) (hg : Z.SupportedOn R g) : Z.SupportedOn R (f + g) := fun t u h => by
  rw [mul_add, add_mul] at h
  by_cases hblock : Z.grid u * f * Z.grid t = 0
  · rw [hblock, zero_add] at h
    exact hg t u h
  · exact hf t u hblock

private theorem supported_sum {R : (WittCoordIdx dep → ℕ) → (WittCoordIdx dep → ℕ) → Prop} {κ : Type} (s : Finset κ)
    (f : κ → A) (h : ∀ k ∈ s, Z.SupportedOn R (f k)) : Z.SupportedOn R (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Z.SupportedOn R) (fun _ _ => Z.supported_add) (Z.supported_zero R) h

private theorem supported_smul {R : (WittCoordIdx dep → ℕ) → (WittCoordIdx dep → ℕ) → Prop} {f : A}
    (c : ResidueField p) (hf : Z.SupportedOn R f) : Z.SupportedOn R (c • f) := fun t u h =>
  hf t u fun h0 => h (by rw [mul_smul_comm, smul_mul_assoc, h0, smul_zero])

private theorem supported_mul {R R' R'' : (WittCoordIdx dep → ℕ) → (WittCoordIdx dep → ℕ) → Prop}
    {f g : A} (hf : Z.SupportedOn R f) (hg : Z.SupportedOn R' g)
    (h : ∀ t e u, R' t e → R e u → R'' t u) : Z.SupportedOn R'' (f * g) := fun t u hne => by
  rw [Z.mul_block] at hne
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact h t e u (hg t e (right_ne_zero_of_mul he)) (hf e u (left_ne_zero_of_mul he))

private theorem supported_of_shift {R : (WittCoordIdx dep → ℕ) → (WittCoordIdx dep → ℕ) → Prop}
    {f : A} (s : WittCoordIdx dep → ℕ) (hf : ∀ t, f * Z.grid t = Z.grid (t + s) * f)
    (hR : ∀ t, R t (t + s)) : Z.SupportedOn R f := fun t u hne => by
  by_cases hu : u = t + s
  · exact hu ▸ hR t
  · rw [mul_assoc, hf, ← mul_assoc, Z.orthogonal u _ hu, zero_mul] at hne
    exact (hne rfl).elim

private theorem supported_mono {R R' : (WittCoordIdx dep → ℕ) → (WittCoordIdx dep → ℕ) → Prop} {f : A}
    (hf : Z.SupportedOn R f) (h : ∀ t u, R t u → R' t u) : Z.SupportedOn R' f :=
  fun t u hne => h t u (hf t u hne)

section Monomials
variable [Fintype ι]

private theorem supported_one : Z.SupportedOn (MonomialShift p 0) 1 :=
  Z.supported_of_shift 0 (fun t => by rw [add_zero, one_mul, mul_one]) fun t => by
    simpa using monomialShift_self (p := p) t 0

private theorem supported_variable (β : WittCoordIdx dep) :
    Z.SupportedOn (MonomialShift p (Finsupp.single β 1)) (Z.action (MvPolynomial.X β)) := by
  rw [Z.generator]
  refine Z.supported_add (Z.supported_of_shift (Pi.single β 1) (Z.shift β) fun t => ?_)
    (Z.supported_sum _ _ fun s hs => Z.supported_of_shift s (Z.remainder_shift β s) fun t => ?_)
  · rw [← Finsupp.single_eq_pi_single]
    exact monomialShift_self t _
  · have hl := Z.higher_level β s hs
    have hne : s ≠ 0 := by
      rintro rfl
      have h0 := hl.2
      simp only [dualWeight, map_zero] at h0
      exact one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
        h0.symm
    obtain ⟨β', hβ'⟩ := Finsupp.ne_iff.1 hne
    refine ⟨fun ω => ?_, ?_⟩
    · rw [(monomialShift_self (p := p) t s).1, remainder_dualWeight hl]
    · have h1 : 1 ≤ ∑ γ, s γ :=
        (Nat.one_le_iff_ne_zero.2 hβ').trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β'))
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.add_apply, Finset.sum_add_distrib]
      omega

private theorem supported_power (β : WittCoordIdx dep) (k : ℕ) :
    Z.SupportedOn (MonomialShift p (Finsupp.single β k)) (Z.action (MvPolynomial.X β) ^ k) := by
  induction k with
  | zero =>
    rw [Finsupp.single_zero, pow_zero]
    exact Z.supported_one
  | succ k ih =>
    rw [pow_succ, Finsupp.single_add]
    exact Z.supported_mul ih (Z.supported_variable β) fun _ _ _ hb ha => monomialShift_add hb ha

theorem supported_monomial (a : WittMultiIndex dep) :
    Z.SupportedOn (MonomialShift p a) (Z.action (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    exact Z.supported_one
  | add a b ha hb =>
    rw [← mul_one (1 : ResidueField p), ← MvPolynomial.monomial_mul_monomial, map_mul]
    exact Z.supported_mul ha hb fun _ _ _ hb' ha' => monomialShift_add hb' ha'
  | single β k =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    exact Z.supported_power β k

end Monomials

theorem nilpotent_of_constant_zero [Finite ι] (ψ : WittCoordinatePolynomial (ResidueField p) dep)
    (hψ : MvPolynomial.constantCoeff ψ = 0) : IsNilpotent (Z.action ψ) := by
  have := Fintype.ofFinite ι
  -- Each nonconstant monomial raises the total grid index by at least one.
  have hStep : Z.SupportedOn (fun t u => ∑ β, t β + 1 ≤ ∑ β, u β) (Z.action ψ) := by
    rw [MvPolynomial.as_sum ψ, map_sum]
    refine Z.supported_sum _ _ fun a ha => ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 ha (by rwa [← MvPolynomial.constantCoeff_eq])
    obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 ha0
    have h1 : 1 ≤ ∑ γ, a γ :=
      (Nat.one_le_iff_ne_zero.2 hβ).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
    rw [show MvPolynomial.monomial a (ψ.coeff a) = ψ.coeff a • MvPolynomial.monomial a 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Z.supported_smul _ (Z.supported_mono (Z.supported_monomial a) fun t u h => by have := h.2; omega)
  have hPower : ∀ m : ℕ, Z.SupportedOn (fun t u => ∑ β, t β + m ≤ ∑ β, u β) (Z.action ψ ^ m) := fun m => by
    induction m with
    | zero =>
      exact Z.supported_of_shift 0 (fun t => by rw [add_zero, pow_zero, one_mul, mul_one])
        fun t => by simp
    | succ m ih =>
      rw [pow_succ]
      exact Z.supported_mul ih hStep fun _ _ _ h h' => by omega
  -- All blocks of the next power must vanish, since the grid has finite support.
  set top := Z.grid.support.sup fun u => ∑ β, u β
  refine ⟨top + 1, ?_⟩
  rw [Z.sum_blocks (Z.action ψ ^ (top + 1))]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
  by_contra hne
  have hle : ∑ β, u β ≤ top := Finset.le_sup (f := fun u => ∑ β, u β) hu
  have := hPower (top + 1) t u hne
  omega

end GridAction

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {W : Type} [AddCommGroup W] [Module (ResidueField p) W]
  {A : Subalgebra (ResidueField p) (Module.End (ResidueField p) W)}

-- Project 11 · P.M57609 · lines 27–30 · adapted
-- Project 11 · P.M76083 · lines 213–218 · adapted
theorem monomial_shift_and_units (Z : GridAction p dep A) :
    (∀ (a : WittMultiIndex dep) t u, Z.grid u * Z.action (monomial a 1) * Z.grid t ≠ 0 →
      ∀ ω : ι → ℝ, gridWeight p ω u = gridWeight p ω t + dualWeight p ω a) ∧
      ∀ φ, constantCoeff φ = 1 → IsUnit (Z.action φ) := by
  refine ⟨fun a t u h ω => (Z.supported_monomial a t u h).1 ω, fun φ hφ => ?_⟩
  have hψ : MvPolynomial.constantCoeff (φ - 1) = 0 := by rw [map_sub, hφ, map_one, sub_self]
  have h := (Z.nilpotent_of_constant_zero (φ - 1) hψ).isUnit_one_add
  rwa [map_sub, map_one, add_sub_cancel] at h

end RationalAbcReading.LocalEstimate
