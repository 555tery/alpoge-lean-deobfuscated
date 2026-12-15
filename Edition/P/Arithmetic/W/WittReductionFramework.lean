/- Reading edition
Defines chart trees and three weighted Witt reduction problems, proves normalization and
homogenization identities, and establishes the reduction for zero exponents.
-/

import P.Arithmetic.F.FilteredChartTreesAndWittSubstitutions
import Q.AdditionalResults.T.TruncatedWittChartRepresentation

section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar

structure ChartTree (Λ 𝒜 : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (s g ρ : ℕ)
    (G B : Type) where
  gen : G → 𝒜
  fr : B → Fin s → G
  fr' : B → Fin s → G
  inv : ∀ β i, gen (fr β i) * gen (fr' β i) = 1
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  rk_le : ∀ β, rk β ≤ s
  rk_root : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
  P : B → MvPolynomial (Option (Fin s)) Λ
  u : B → G
  u' : B → G
  deg : ∀ β, (P β).totalDegree < g
  rel : ∀ β ≠ root, aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
      (P β) = 0 ∧
    gen (u β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv none (P β)) = 1 ∧
    gen (u' β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β)))
        (pderiv (some (pos β)) (P β)) = 1
  jac : B → 𝒜
  hJacRoot : jac root = 1
  jacStep : ∀ β ≠ root, jac β * gen (u' β) = -(jac (par β) * gen (u β))
  δ : MvPolynomial (Fin s) Λ
  ω : Fin (ρ + 1) → 𝒜
  hOmegaZero : ω 0 = 1
  hDiscUnit : IsUnit (aeval (fun i => gen (fr root i)) δ) ∧ δ.totalDegree ≤ g
  table : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval (fun i => gen (fr root i)) δ * gen x * ω a = ∑ b,
        aeval (fun i => gen (fr root i)) (μ b) * ω b

namespace ChartTree
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}

end ChartTree

abbrev WittReductionVar (s m : ℕ) := (Option (Fin s) × Fin (m + 1)) ⊕ Fin s

variable (p : ℕ) [Fact p.Prime]

def wittReductionWeight {s m : ℕ} : WittReductionVar s m → ℕ := Sum.elim (fun v => p ^ (v.2 : ℕ)) fun _ => 1

def wittVarEval {s m : ℕ} {A : Type} [CommRing A] (u : WittVector p A) (u' : Fin s → WittVector p A)
    (t : Fin s → A) :
    WittReductionVar s m → A :=
  Sum.elim (fun v => (v.1.elim u u').coeff v.2) t

variable (K : Type) [Field K] [CharP K p]

end ArithmeticCore.UniformSelection.Approximation3

end

end

section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def HasWittReduction {R : Type} [CommRing R] [Algebra K R] {s m : ℕ} (V : Submodule K R) (κ : ℕ)
    (q : ChartPolynomial R s m)
    (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ liftedSum : MvPolynomial (WittReductionVar s m) R, (∀ a, liftedSum.coeff a ∈ V) ∧ WeightedDegeneration (wittReductionWeight p) κ liftedSum ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (x u' : Fin s → WittVector p A)
        (u : WittVector p A)
      (x' t : Fin s → A), (∀ i, (x i).coeff 0 * x' i = 1) → IsUnit (u.coeff 0) →
      (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, ∀ j ≤ m, (x i * u ^ (-e i).toNat).coeff j = (u ^ (e i).toNat * u' i).coeff j) →
      u.coeff 0 ^ N * eval₂ f.toRingHom (fun v =>
          (x v.1).coeff (v.2 + 1) * x' v.1 ^ p ^ (v.2 + 1 : ℕ)) q =
        eval₂ f.toRingHom (wittVarEval p u u' t) liftedSum

def ZeroExponentWittReduction : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : ChartPolynomial R s m),
  (∀ b, q.coeff b ∈ V) → WeightedDegeneration (chartVariableWeight p) W q → HasWittReduction p K V (2 * W) q 0 0 0

def PivotWittReduction : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : ChartPolynomial R s m),
  (∀ b, q.coeff b ∈ V) → WeightedDegeneration (chartVariableWeight p) W q → ∀ (e : Fin s → ℤ) (i₀ : Fin s) (N : ℕ), ¬ (p : ℤ) ∣ e i₀ →
    WeightedDegeneration (rowPrimePowerWeight p i₀) N (wittPowerSubstitution p R m e i₀ q) → HasWittReduction p K V (4 * W) q e 0 (min N W)

def UnitShiftWittReduction : Prop := ∀ (R : Type) [CommRing R] [Algebra K R] (s m W : ℕ) (V : Submodule K R)
    (q : ChartPolynomial R s m),
  (∀ b, q.coeff b ∈ V) → WeightedDegeneration (chartVariableWeight p) W q → ∀ e : Fin s → ℤ, HasWittReduction p K V (2 * W) q e 1 W

def TruncatedWittNormalization : Prop := ∀ (A : Type) [CommRing A] [CharP A p] (m : ℕ) (e : ℤ)
    (x u u' : WittVector p A) (x' a : A),
  x.coeff 0 * x' = 1 → u.coeff 0 * a = 1 →
      (∀ j ≤ m, (x * u ^ (-e).toNat).coeff j = (u ^ e.toNat * u').coeff j) →
  ∀ j ≤ m, (WittVector.teichmuller p x' * x).coeff j =
    ((WittVector.teichmuller p a * u) ^ (e % (p : ℤ) ^ m).toNat *
      (WittVector.teichmuller p (x' * u.coeff 0 ^ e.toNat * a ^ (-e).toNat) * u')).coeff j

def WeightedHomogenization2 : Prop := ∀ (R A ι κ : Type) [CommRing R] [CommRing A] (f : R →+* A)
    (d : ι → ℕ) (N : ℕ)
  (q : MvPolynomial ι R) (y : ι → A) (G : ι → MvPolynomial κ R) (z : κ → A) (i₀ : κ), WeightedDegeneration d N q →
  (∀ v, z i₀ ^ d v * y v = eval₂ f z (G v)) →
  z i₀ ^ N * eval₂ f y q = eval₂ f z (∑ b ∈ q.support,
      C (q.coeff b) * X i₀ ^ (N - Finsupp.weight d b) *
    ∏ v ∈ b.support, G v ^ b v)

def ZeroReductionOfWeightedHomogenization : Prop := WeightedHomogenization2 → ZeroExponentWittReduction p K

def PivotReductionOfNormalization : Prop := TruncatedWittNormalization p → WeightedHomogenization2 → PivotWittReduction p K

def ShiftReductionOfNormalization : Prop := TruncatedWittNormalization p → WeightedHomogenization2 → UnitShiftWittReduction p K

end ArithmeticCore.UniformSelection.Approximation3

end

end

section

namespace ArithmeticCore.UniformSelection.Approximation3

theorem coeff_eq_iff_truncate_succ_eq {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (m : ℕ)
    (x y : WittVector p A) :
    (∀ j ≤ m, x.coeff j = y.coeff j) ↔ WittVector.truncate (m + 1) x =
        WittVector.truncate (m + 1) y := by
  constructor
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.mp i.isLt)
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1))) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem to_nat_mod_pow_eq_residue_add_neg (e : ℤ) {p : ℕ} (hp : 0 < p) (m : ℕ) :
    e.toNat % p ^ m = ((e % (p : ℤ) ^ m).toNat + (-e).toNat) % p ^ m := by
  have hn : (p : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have h1 : ((e % (p : ℤ) ^ m).toNat : ℤ) = e % (p : ℤ) ^ m :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  have h2 := Int.toNat_sub_toNat_neg e
  rw [← Int.natCast_inj, Int.natCast_mod, Int.natCast_mod, Nat.cast_add, h1, Nat.cast_pow,
      Int.emod_add_emod]
  congr 1
  linarith

theorem mul_eq_pow_mul_of_unit_power_eq {R : Type} [CommRing R] {X u' v c a w y : R} {N P r : ℕ}
    (h : X * (c * v) ^ N = (c * v) ^ P * u') (hWitness : v ^ P = v ^ (r + N)) (hc : c * a = 1)
    (hw : v * w = 1) :
    y * X = v ^ r * (y * c ^ P * a ^ N * u') := by
  have h1 : (c * a) ^ N = 1 := by rw [hc, one_pow]
  have h2 : (c * a * (v * w)) ^ N = 1 := by rw [hc, hw, one_mul, one_pow]
  linear_combination (a * w) ^ N * (y * h + y * c ^ P * u' * hWitness - y * c ^ P * u' *
      v ^ (r + N) * h1) -
    (y * X - v ^ r * (y * c ^ P * a ^ N * u')) * h2

theorem truncated_witt_normalization : ∀ (p : ℕ) [Fact p.Prime], TruncatedWittNormalization p := by
  intro p _ A _ _ m e x u u' x' a _ hu h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have key : u = WittVector.teichmuller p (u.coeff 0) * (WittVector.teichmuller p a * u) := by
    rw [← mul_assoc, ← map_mul, hu, map_one, one_mul]
  have hTeichMulConstCoeff : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hu]
  generalize WittVector.teichmuller p a * u = v at key hTeichMulConstCoeff ⊢
  generalize u.coeff 0 = c at key hu ⊢
  subst key
  rw [coeff_eq_iff_truncate_succ_eq] at h ⊢
  simp only [map_mul, map_pow] at h ⊢
  refine mul_eq_pow_mul_of_unit_power_eq (w := WittVector.truncate (m + 1) v ^ (p ^ m - 1)) h ?_ ?_ ?_
  · rw [← map_pow, ← map_pow, WittAuxiliary.WittChartRepresentation.truncate_pow_eq_pow_mod hTeichMulConstCoeff e.toNat,
        WittAuxiliary.WittChartRepresentation.truncate_pow_eq_pow_mod hTeichMulConstCoeff (_ + _),
      to_nat_mod_pow_eq_residue_add_neg e hp m]
  · rw [← map_mul, ← map_mul, hu, map_one, map_one]
  · rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp m), ← map_pow, WittAuxiliary.truncate_pow_p_pow_eq_one hTeichMulConstCoeff]

end ArithmeticCore.UniformSelection.Approximation3

end

section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open MvPolynomial

theorem weight_eq_sum_mul3 {ι : Type} (d : ι → ℕ) (b : ι →₀ ℕ) :
    Finsupp.weight d b = ∑ v ∈ b.support, d v * b v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [smul_eq_mul, mul_comm]

end ArithmeticCore.UniformSelection.Approximation3

open MvPolynomial in
theorem ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization : ArithmeticCore.UniformSelection.Approximation3.WeightedHomogenization2 := by
  intro R A ι κ _ _ f d N q y G z i₀ hq hG
  rw [eval₂_eq, Finset.mul_sum]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hz : z i₀ ^ N = z i₀ ^ (N - Finsupp.weight d b) * ∏ v ∈ b.support, (z i₀ ^ d v) ^ b v := by
    rw [Finset.prod_congr rfl (fun v _ => (pow_mul (z i₀) (d v) (b v)).symm),
        Finset.prod_pow_eq_pow_sum,
      ← ArithmeticCore.UniformSelection.Approximation3.weight_eq_sum_mul3, ← pow_add, Nat.sub_add_cancel (hq b hb)]
  have hG' : ∏ v ∈ b.support, eval₂ f z (G v) ^ b v =
      (∏ v ∈ b.support, (z i₀ ^ d v) ^ b v) * ∏ v ∈ b.support, y v ^ b v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => by rw [← hG v, mul_pow]
  rw [hG', hz]
  ring

end

end

section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar

variable (p : ℕ)

def frobeniusSubstitution {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    MvPolynomial (WittReductionVar s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

def frobeniusSubstitutionExponent {s m : ℕ} (v : Fin s × Fin m) : WittReductionVar s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 + Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

theorem frobenius_substitution_eq_monomial {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    (frobeniusSubstitution p v : MvPolynomial (WittReductionVar s m) R) = monomial (frobeniusSubstitutionExponent p v) 1 := by
  simp only [frobeniusSubstitution, frobeniusSubstitutionExponent, X, monomial_pow, one_pow, Finsupp.smul_single_one,
      monomial_mul_monomial,
    mul_one]

theorem frobenius_substitution_weight {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (wittReductionWeight p) (frobeniusSubstitutionExponent p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [frobeniusSubstitutionExponent, map_add, Finsupp.weight_apply, wittReductionWeight, Fin.val_succ]
  ring

theorem bind_frobenius_eq_sum_monomials {R : Type} [CommRing R] {s m : ℕ} (q : ChartPolynomial R s m) :
    bind₁ (frobeniusSubstitution p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • frobeniusSubstitutionExponent p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [bind₁_monomial, frobenius_substitution_eq_monomial, monomial_pow, one_pow, ← monomial_sum_one,
    C_mul_monomial, mul_one]

theorem bind_frobenius_coeff_mem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s m : ℕ}
    (V : Submodule K R) (q : ChartPolynomial R s m) (hq : ∀ b, q.coeff b ∈ V) (a : WittReductionVar s m →₀ ℕ) :
    (bind₁ (frobeniusSubstitution p) q).coeff a ∈ V := by
  rw [bind_frobenius_eq_sum_monomials, coeff_sum]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq b
  · exact V.zero_mem

theorem bind_frobenius_weight_bound {R : Type} [CommRing R] {s m W : ℕ} (q : ChartPolynomial R s m)
    (hW : WeightedDegeneration (chartVariableWeight p) W q) :
    WeightedDegeneration (wittReductionWeight p) (2 * W) (bind₁ (frobeniusSubstitution p) q) := by
  intro a ha
  rw [bind_frobenius_eq_sum_monomials] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [Finset.mem_singleton.mp (support_monomial_subset hab), map_sum]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hW b hb))
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [map_nsmul, frobenius_substitution_weight, smul_eq_mul, smul_eq_mul, chartVariableWeight]
  calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
    _ ≤ 2 * (b v * ((v.2 + 1 : ℕ) * p ^ (v.2 + 1 : ℕ))) := by
      gcongr
      omega

end ArithmeticCore.UniformSelection.Approximation3

theorem ArithmeticCore.UniformSelection.Approximation3.approximation_field_condition : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    ArithmeticCore.UniformSelection.Approximation3.ZeroReductionOfWeightedHomogenization p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨MvPolynomial.bind₁ (ArithmeticCore.UniformSelection.Approximation3.frobeniusSubstitution p) q,
    ArithmeticCore.UniformSelection.Approximation3.bind_frobenius_coeff_mem p V q hq,
    ArithmeticCore.UniformSelection.Approximation3.bind_frobenius_weight_bound p q hW, ?_⟩
  intro A _ _ f x u' u x' t hx' _ ht hxu
  have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by
    intro i j hj
    simpa using hxu i j hj
  have hinv : ∀ i, x' i = t i := by
    intro i
    have h1 := hx' i
    have h2 := ht i
    rw [hcoeff i 0 (Nat.zero_le m)] at h1
    rw [pow_zero] at h2
    calc x' i = (t i * (u' i).coeff 0) * x' i := by rw [h2, one_mul]
      _ = t i * ((u' i).coeff 0 * x' i) := by ring
      _ = t i := by rw [h1, mul_one]
  rw [pow_zero, one_mul, ← MvPolynomial.coe_eval₂Hom, ← MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂Hom_bind₁]
  congr 1
  congr 1
  funext v
  simp only [ArithmeticCore.UniformSelection.Approximation3.frobeniusSubstitution, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow, ArithmeticCore.UniformSelection.Approximation3.wittVarEval, Sum.elim_inl, Sum.elim_inr,
    Option.elim_some, Fin.val_succ, hinv]
  rw [hcoeff v.1 (v.2 + 1) v.2.isLt]

end

end
