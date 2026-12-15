/- Reading edition
Computes the zeroth and first Witt coefficients of sums, differences, products and powers,
identifies coordinates of symbols of variables, evaluates coordinate weights, and shows
certain symbol coefficient products lie in the relation submodule.
-/

import P.Arithmetic.E.ExplicitAbcWittFormDefinitions

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc.WittFormWeightedSpanBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]

theorem mul_coeff_zero2 (x y : WittVector p S) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 :=
  WittVector.mul_coeff_zero x y

theorem pow_coeff_zero (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e :=
  map_pow (WittVector.constantCoeff (p := p) (R := S)) x e

theorem neg_coeff_zero (x : WittVector p S) : (-x).coeff 0 = -x.coeff 0 :=
  map_neg (WittVector.constantCoeff (p := p) (R := S)) x

theorem sub_coeff_zero (x y : WittVector p S) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (WittVector.constantCoeff (p := p) (R := S)) x y

variable (hs : SecondWittCoordinateFormulas) (hp : p ≠ 2)
include hs hp

theorem add_coeff_one (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (teichmullerSumCoeffOne p) :=
  ((hs p hp).2 S x y).1

theorem mul_coeff_one2 (x y : WittVector p S) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 :=
  ((hs p hp).2 S x y).2.1

theorem sub_coeff_one (x y : WittVector p S) :
    (x - y).coeff 1 = x.coeff 1 - y.coeff 1 + aeval ![x.coeff 0, -y.coeff 0] (teichmullerSumCoeffOne p) := by
  rw [sub_eq_add_neg, add_coeff_one hs hp, ((hs p hp).2 S y y).2.2, neg_coeff_zero, ← sub_eq_add_neg]

theorem pow_succ_coeff_one (x : WittVector p S) (e : ℕ) :
    (x ^ (e + 1)).coeff 1 = ((e + 1 : ℕ) : S) * (x.coeff 0 ^ p) ^ e * x.coeff 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, mul_coeff_one2 hs hp, ih, pow_coeff_zero, ← pow_mul, mul_comm (e + 1) p, pow_mul]
    push_cast; ring

theorem mul_witt_determinant_eq_sub_expansion [CharP S p] (u v L m : WittVector p S) (e : ℕ) :
    ((e + 1 : ℕ) : S) * u.coeff 0 ^ p * (L.coeff 0 ^ p) ^ e * wittDeterminant L m =
      ((e + 1 : ℕ) : S) * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 0 ^ p * m.coeff 1 -
        m.coeff 0 ^ p * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 1 +
        m.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * u.coeff 1 - (m.coeff 0 ^ p) ^ (e + 2) * v.coeff 1 +
        m.coeff 0 ^ p * aeval ![u.coeff 0 * L.coeff 0 ^ (e + 1), -(v.coeff 0 * m.coeff 0 ^ (e + 1))] (teichmullerSumCoeffOne p) := by
  have hPowBound8 : ∀ (z : S) (k : ℕ), (z ^ k) ^ p = (z ^ p) ^ k := fun z k => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [sub_coeff_one hs hp, mul_coeff_one2 hs hp, mul_coeff_one2 hs hp, pow_succ_coeff_one hs hp, pow_succ_coeff_one hs hp]
  simp only [sub_coeff_zero, mul_coeff_zero2, pow_coeff_zero]
  rw [sub_pow_char, mul_pow, mul_pow, hPowBound8, hPowBound8]
  simp only [wittDeterminant]
  ring

section CombinationSystem
variable {ι : Type}
omit hs hp

instance instCharPCoordRing : CharP (CombinationSystem p 2 ι) p := inferInstance

theorem symbol_X_coeff_zero (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0 = X (⟨(l, 0), by norm_num⟩ : CoordIndex fun _ : ι => 2) := by
  simp [symbol, wittVariables]; rfl

theorem symbol_X_coeff_one (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1 = X (⟨(l, 1), by norm_num⟩ : CoordIndex fun _ : ι => 2) := by
  simp [symbol, wittVariables]; rfl

theorem lift_eq_symbol_coeff_zero_pow (f : MvPolynomial ι ℤ) : frobeniusSymbol p 2 f = (symbol p 2 f).coeff 0 ^ p := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    have h1 : ZMod.castHom (dvd_refl p) (CombinationSystem p 2 ι) (z : ZMod p) ^ p =
        ZMod.castHom (dvd_refl p) (CombinationSystem p 2 ι) (z : ZMod p) := by
      rw [← map_pow, ZMod.pow_card]
    rw [map_intCast] at h1
    have hw : (symbol p 2 (C z : MvPolynomial ι ℤ)).coeff 0 = (z : CombinationSystem p 2 ι) := by
      rw [symbol, eval₂_C, Int.coe_castRingHom]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := CombinationSystem p 2 ι)) z
    rw [hw, h1]
    simp [frobeniusSymbol, wittFrobeniusSubstitution]
  | add f g hf hg =>
    have hs : symbol p 2 (f + g) = symbol p 2 f + symbol p 2 g := eval₂_add _ _
    rw [frobeniusSymbol, map_add, map_add, ← frobeniusSymbol, ← frobeniusSymbol, hf, hg, hs, WittVector.add_coeff_zero, add_pow_char]
  | mul_X f l hf =>
    have hs : symbol p 2 (f * X l) = symbol p 2 f * symbol p 2 (X l) := eval₂_mul _ _
    rw [frobeniusSymbol, map_mul, map_mul, ← frobeniusSymbol, hf, hs, mul_coeff_zero2, mul_pow, symbol_X_coeff_zero]
    congr 1
    rw [map_X, wittFrobeniusSubstitution, aeval_X]
    simp [wittVariables]
    rfl

theorem multiIndexWeight_single (ω : ι → ℝ) (v : CoordIndex fun _ : ι => 2) (k : ℕ) :
    indexWeight p ω (Finsupp.single v k) = k * (ω v.1.1 * coordWeight p v) := by
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem x_pow_mem_weight_at_most {ω : ι → ℝ} {γ : ℝ} (v : CoordIndex fun _ : ι => 2) (k : ℕ) (h : k * (ω v.1.1 * coordWeight p v) ≤ γ) :
    (X v ^ k : CombinationSystem p 2 ι) ∈ weightAtMost p _ (PrimeFieldClosure p) ω γ := by
  rw [mem_weightAtMost_iff]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), multiIndexWeight_single]; exact h

theorem X_pow_mem_weight_at_least {ω : ι → ℝ} {γ : ℝ} (v : CoordIndex fun _ : ι => 2) (k : ℕ) (h : γ ≤ k * (ω v.1.1 * coordWeight p v)) :
    (X v ^ k : CombinationSystem p 2 ι) ∈ weightAtLeast p _ (PrimeFieldClosure p) ω γ := by
  rw [mem_weightedDegGeOne]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), multiIndexWeight_single]; exact h

theorem coord_weight_eq_one_div_of_index_zero (v : CoordIndex fun _ : ι => 2) (h : v.1.2 = 0) : coordWeight p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, h]; field_simp; ring

theorem coordWeight_of_index_one2 (v : CoordIndex fun _ : ι => 2) (h : v.1.2 = 1) : coordWeight p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, h]; field_simp

end CombinationSystem

section Rel
variable {ι κ : Type}
omit hs hp

theorem symbol_coeff_zero_pow_mul_mem {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : CombinationSystem p 2 ι}
    (hQ : Q ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k) : (symbol p 2 (ρ i)).coeff 0 ^ p * Q ∈ truncatedRelationSpace p 2 k ρ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let v : CoordIndex fun _ : κ => 2 := ⟨(i, 0), by norm_num⟩
  have hd : (p : ℝ) * ((1 : κ → ℝ) v.1.1 * coordWeight p v) = 1 := by
    rw [coord_weight_eq_one_div_of_index_zero v rfl]; simp [hp]
  refine Submodule.mul_mem_mul ⟨X v ^ p, ⟨X_pow_mem_weight_at_least v p hd.ge, x_pow_mem_weight_at_most v p (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow]
  exact congrArg (· ^ p) (aeval_X _ _)

theorem symbol_coeff_one_mul_mem {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : CombinationSystem p 2 ι}
    (hQ : Q ∈ weightAtMost p _ (PrimeFieldClosure p) 1 k) : (symbol p 2 (ρ i)).coeff 1 * Q ∈ truncatedRelationSpace p 2 k ρ := by
  let v : CoordIndex fun _ : κ => 2 := ⟨(i, 1), by norm_num⟩
  have hd : ((1 : ℕ) : ℝ) * ((1 : κ → ℝ) v.1.1 * coordWeight p v) = 1 := by rw [coordWeight_of_index_one2 v rfl]; simp
  refine Submodule.mul_mem_mul ⟨X v ^ 1, ⟨X_pow_mem_weight_at_least v 1 hd.ge, x_pow_mem_weight_at_most v 1 (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow, pow_one]
  exact aeval_X _ _
end Rel

end ArithmeticCore.Flat.ExplicitAbc.WittFormWeightedSpanBound
