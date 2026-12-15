/- Reading edition
Defines a filtration on iterated jet polynomial rings bounding coefficients by index
weight, a quotient ring killing high-weight monomials, and a deformation of unit families
used in lifting arguments.
-/

import P.Vojta.W.WittHenselLiftAndHomogeneousClearing
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import P.CoordinateModels.W.WittAdditionPullbackVariables
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
import Q.AdditionalResults.W.WeightedDegreeAndOrderCalculus

section

noncomputable section
namespace ArithmeticCore.V.WittConstruction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.AuxiliaryTower
open ArithmeticCore.UniformSelection.Core (ImportedModel)

namespace WeightBounds2

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (κ : FrameExponentData Φ B s)

end Tower

section Weight
variable (p : ℕ)

def perturbationWeight {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) : ℤ :=
  Finsupp.weight (fun v : CoordIndex dep => (p : ℤ) ^ v.1.2) a

theorem perturbation_weight_add {ι : Type} {dep : ι → ℕ} (a b : WittMultiIndex dep) :
    perturbationWeight p (a + b) = perturbationWeight p a + perturbationWeight p b := map_add _ _ _

theorem perturbation_weight_zero {ι : Type} {dep : ι → ℕ} : perturbationWeight p (0 : WittMultiIndex dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem indexWeight_mul_pow_eq_pPowWeight {ι : Type} (n : ℕ) (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a * (p : ℝ) ^ n = p * (perturbationWeight p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, perturbationWeight, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
      Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, coordWeight]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem index_weight_le_iff {ι : Type} {n : ℕ} (hn : 0 < n) (a : WittMultiIndex fun _ : ι => n) (k : ℝ) :
    indexWeight p 1 a ≤ k ↔ (perturbationWeight p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := indexWeight_mul_pow_eq_pPowWeight p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (perturbationWeight p a : ℝ) = indexWeight p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem C_mem_weight_at_most_zero {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : CoordPolynomial K dep) ∈ weightAtMost p dep K 1 0 := by
  classical
  rw [mem_weightAtMost_iff]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def shiftedWeightSubgroup (x : ℤ) : AddSubgroup (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ =>
    n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J) ∧
    (x < perturbationWeight p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem mem_filtration_of_nonneg {h : CoordPolynomial K fun _ : Φ => n} (hh : h ∈ weightAtMost p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ =>
        n) ∈ shiftedWeightSubgroup p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hIndexJ
  · rw [coeff_C]
    split_ifs with ha
    · subst hIndexJ ha
      refine ⟨by simpa [indexWeight] using hh, fun h => ?_⟩
      rw [perturbation_weight_zero] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem coeff_mem_weightAtMost2 {P : CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ weightAtMost p _ K 1 (N * indexWeight p 1 J)) :
    (MvPolynomial.map C P : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι =>
        n) fun _ : κ => n) ∈ shiftedWeightSubgroup p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [perturbation_weight_zero]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem C_X_mem_filtration (v : CoordIndex fun _ : ι => n) :
    (C (X v) : CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ =>
        n) ∈ shiftedWeightSubgroup p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with hIndexJ
  · subst hIndexJ
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [indexWeight] using C_mem_weight_at_most_zero p (1 : K),
        fun h => absurd h (by subst ha; simp [perturbationWeight, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def tripleFiltration : WittAuxiliary.Filtration2 (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ =>
    n) fun _ : ι => n) fun _ : κ => n) where
  F := shiftedWeightSubgroup p n N
  one := by simpa using mem_filtration_of_nonneg (ι := ι) (κ := κ) (N := N) (C_mem_weight_at_most_zero p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have hIndexJ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mul_mem_weightAtMost (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← multiIndexWeight_add, hIndexJ] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, perturbation_weight_add] at h
      rcases lt_or_ge x (perturbationWeight p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem tripleFiltration_monotone : Monotone (tripleFiltration (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem algebraMap_mem_triple (c : K) :
    algebraMap K (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (tripleFiltration p n N).F 0 := by
  have : algebraMap K (CoordPolynomial (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact mem_filtration_of_nonneg (C_mem_weight_at_most_zero p c) le_rfl

theorem pow_mem_filtration_zero3 {S : Type} [CommRing S] (Ψ : WittAuxiliary.Filtration2 S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B)
  (κ : FrameExponentData Φ B s) (n : ℕ)

end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : ImportedModel γ s Φ B) (κ : FrameExponentData Φ B s)

end Clear

end WeightBounds2
end ArithmeticCore.V.WittConstruction

end

end

section

noncomputable section
namespace ArithmeticCore.V.WittConstruction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.AuxiliaryTower
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement2)

namespace TaylorQuotient
open WeightBounds2

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B)

theorem isPoint_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : IsPoint2 𝓜 c T Θ v) :
    IsPoint2 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, evalParamsVars (fun g => f (c g)) (fun i => f (T i)) P = f (evalParamsVars c T P) := fun P => by
    rw [evalParamsVars, evalParamsVars, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalCoeffPoly (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (evalCoeffPoly c T Θ a) :=
      fun a => by
    rw [evalCoeffPoly, evalCoeffPoly, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem vanishesOnIdeal_map2 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : VanishesOnIdeal I c) : VanishesOnIdeal I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem witt_coordinate_eval_eq {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : CoordPolynomial K dep) :
    ev K dep (wittVariables p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (wittVariables p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, AdditionPullback.witt_variable_coeff_of_lt (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ev_map_C {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : CoordinateFamily p ι S)
    (Q : CoordPolynomial K dep) : ev K dep (CoordinateFamily.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (ev_map_eq (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def weightIdeal : Ideal (CoordPolynomial S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ indexWeight p 1 J})

abbrev TruncQuotient : Type := CoordPolynomial S (fun _ : Fin s => n) ⧸ weightIdeal p S s n t

def truncWittFamily : CoordinateFamily p (Fin s) (TruncQuotient p S s n t) := CoordinateFamily.map (Ideal.Quotient.mk _)
    (wittVariables p _ S)

def truncMap : WittVector p S →+* WittVector p (TruncQuotient p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem map_monomial_eq {K : Type} [CommRing K] [Algebra K S] (Q : CoordPolynomial K fun _ : Fin s => n) :
    ev K _ (truncWittFamily p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← witt_coordinate_eval_eq p]
  exact (ev_map_eq (Ideal.Quotient.mkₐ K (weightIdeal p S s n t)) (wittVariables p _ S) Q).symm

theorem quotient_mk_C (x : S) : Ideal.Quotient.mk (weightIdeal p S s n t) (C x) =
    algebraMap S (TruncQuotient p S s n t) x := rfl

theorem coeff_eq_of_quotient_eq {P P' : CoordPolynomial S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (weightIdeal p S s n t) P = Ideal.Quotient.mk _ P')
    {J : WittMultiIndex fun _ : Fin s => n}
    (hIndexJ : indexWeight p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, weightIdeal, mem_ideal_span_monomial_image] at h
  by_contra hNonzero
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hNonzero)
  have : indexWeight p 1 J' ≤ indexWeight p 1 J := by
    rw [← add_tsub_cancel_of_le hle, multiIndexWeight_add]
    exact le_add_of_nonneg_right (indexWeight_nonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ indexWeight p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : FrameExponentData Φ B s)

def taylorFamily {A : Type} [CommRing A] [Algebra K A]
    (ρ : CoordinateFamily p Φ (CoordPolynomial (CoordPolynomial K fun _ : Φ => n) fun _ : Fin s => n))
    (w : CoordinateFamily p Φ A) (ε : CoordinateFamily p (Fin s) A) : CoordinateFamily p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : CoordIndex (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end TaylorQuotient

end ArithmeticCore.V.WittConstruction

end

end
