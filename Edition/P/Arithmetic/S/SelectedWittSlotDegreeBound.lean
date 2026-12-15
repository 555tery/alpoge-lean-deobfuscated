/- Reading edition
Defines weights supported on selected Witt slots and applies the filtration criterion to
bound auxiliary monomial weights by the sum of their slot degrees.
-/

import P.Arithmetic.F.FilteredWittCoefficientCalculus
import P.Arithmetic.W.WittIncrementSpecialisation

noncomputable section
namespace ArithmeticCore.FixedDegree2.WittGroundRelation
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section OrderedLevels
variable {K S μ : Type} [Field K] [CommRing S] [Algebra K S]

def scaledWeightFiltration6 (L : ℤ) (n : ℤ) (U : ℕ) : Submodule K S :=
  if L * U ≤ n then ⊤ else ⊥

private theorem mem_weighted_coeff_submodule_iff {p m : ℕ} {Ψ : ℤ → ℕ → Submodule K S} {n : ℤ}
    {f : CoordPolynomial S fun _ : μ => m + 1} :
    f ∈ weightedCoeffSubmodule p m Ψ n ↔
      ∀ d, f.coeff d ∈ Ψ n (Finsupp.weight (fun v : CoordIndex fun _ : μ => m + 1 => p ^ v.1.2) d) :=
  Iff.rfl

theorem scaled_weight_filtration_laws (p m : ℕ) (L : ℤ) :
    IsMultiplicativeFiltration (weightedCoeffSubmodule (μ := μ) p m (scaledWeightFiltration6 (K := K) (S := S) L)) := by
  refine coeffwiseFiltration_isMultiplicative (fun U a b hab => ?_) ?_ (fun a b U U' => ?_)
  · unfold scaledWeightFiltration6
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hab) h2
    · exact bot_le
    · exact le_rfl
  · simp [scaledWeightFiltration6]
  · unfold scaledWeightFiltration6
    split_ifs with h1 h2 h3 <;> simp_all
    push_cast
    linarith

theorem C_mem_weighted_coeff_submodule {p m : ℕ} {L n : ℤ} (hn : 0 ≤ n) (s : S) :
    (C s : CoordPolynomial S fun _ : μ => m + 1) ∈ weightedCoeffSubmodule p m (scaledWeightFiltration6 (K := K) L) n := by
  classical
  rw [mem_weighted_coeff_submodule_iff]
  intro d
  rw [coeff_C]
  split_ifs with h
  · subst h
    simp [scaledWeightFiltration6, hn]
  · exact zero_mem _

theorem X_mem_weighted_coeff_submodule {p m : ℕ} {L n : ℤ} (v : CoordIndex fun _ : μ => m + 1)
    (hn : L * p ^ v.1.2 ≤ n) :
    (X v : CoordPolynomial S fun _ : μ => m + 1) ∈ weightedCoeffSubmodule p m (scaledWeightFiltration6 (K := K) L) n := by
  classical
  rw [mem_weighted_coeff_submodule_iff]
  intro d
  rw [coeff_X']
  split_ifs with h
  · subst h
    simp [scaledWeightFiltration6, Finsupp.weight_single, hn]
  · exact zero_mem _
end OrderedLevels

section Frame
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

def selectedSlotWeight (A : Finset κ) (L : ℤ) (v : CoordIndex fun _ : κ => m + 1) : ℤ :=
  if v.1.1 ∈ A then L * p ^ v.1.2 else 0

theorem weight_eq_mul_sum_slotDegree (A : Finset κ) (L : ℤ) (I : WittMultiIndex fun _ : κ => m + 1) :
    Finsupp.weight (selectedSlotWeight (p := p) A L) I = L * ∑ a ∈ A, (slotDegree p I a : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, slotDegree, Nat.cast_sum, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [selectedSlotWeight, Nat.cast_mul, Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, mul_ite,
    mul_zero]
  rw [Finset.sum_ite_eq, nsmul_eq_mul]
  split_ifs <;> ring

theorem ground_relation_of_double_constants {R : Type} [CommRing R] {L : ℤ} {A : Finset κ}
    (f : R →+* AuxiliaryWittPolynomial2 m S ν κ A) (hf : ∀ r, ∃ s : S, f r = C (C s)) (y : WittVector p R) :
    GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0
      (WittVector.map f y) := by
  classical
  intro j _ I
  rw [WittVector.map_coeff]
  obtain ⟨s, hs⟩ := hf (y.coeff j)
  rw [hs, coeff_C]
  split_ifs with h
  · subst h
    refine C_mem_weighted_coeff_submodule ?_ s
    simp only [map_zero, zero_sub]
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    linarith
  · exact zero_mem _

theorem ground_relation_selected_slots (hSub : WittFiltrationCriterion) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (x : CoordinateFamily p (σ ⊕ ν) S) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) {L : ℤ}
    (hL : 0 ≤ L) (l : σ ⊕ ν) :
    GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0
      (formalWittSubstitution ρ x v A l) := by
  have hΦ := scaled_weight_filtration_laws (K := K) (S := S) (μ := ν × A) p m L
  have hUnitPow2 : ∀ {a b : WittVector p (AuxiliaryWittPolynomial2 m S ν κ A)},
      GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0 a →
      GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0 b →
      GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0
        (a * b) := fun ha hb => by
    have := GroundRelation.mul hSub hΦ ha hb
    rwa [zero_add] at this
  have hK : ∀ b : WittVector p K, GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
      (selectedSlotWeight (p := p) A L) 0 (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)) b) :=
    ground_relation_of_double_constants _ fun r => ⟨algebraMap K S r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hS : ∀ s : WittVector p S, GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
      (selectedSlotWeight (p := p) A L) 0 (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) s) :=
    ground_relation_of_double_constants _ fun r => ⟨r, by simp [MvPolynomial.algebraMap_apply]⟩
  have hu : ∀ a : κ, GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
      (selectedSlotWeight (p := p) A L) 0 (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) :=
    fun a => GroundRelation.wittVariables hΦ a fun j hj => by
      have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      have h2 : (0 : ℤ) ≤ (p : ℤ) ^ j * L := by positivity
      simp only [selectedSlotWeight]
      split_ifs <;> nlinarith
  have hfr : ∀ l, GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
      (selectedSlotWeight (p := p) A L) 0 (liftedLinearIncrement (m := m) v A l) := fun l =>
    GroundRelation.sum2 hSub hΦ _ _ fun a _ => hUnitPow2 (hS _) (hu a)
  have hRealization : ∀ z : σ ⊕ ν → WittVector p (AuxiliaryWittPolynomial2 m S ν κ A),
      (∀ l, GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0
        (z l)) → ∀ F : MvPolynomial (σ ⊕ ν) (WittVector p K),
      GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L)) (selectedSlotWeight (p := p) A L) 0
        (eval₂ (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A))) z F) :=
    fun z hz F => GroundRelation.eval hSub hΦ _ z hK hz F
  have hx : ∀ l, GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
      (selectedSlotWeight (p := p) A L) 0 (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l)) :=
    fun l => hS _
  cases l with
  | inl s => exact hfr _
  | inr i =>
    have hT : ∀ a : A, GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
        (selectedSlotWeight (p := p) A L) (-L)
        (WittVector.map C (formalDirectionalDerivative (m := m) ρ x v A (i, a))) := fun a =>
      GroundRelation.map_C2 _ fun j hj => by
        simp only [formalDirectionalDerivative, WittVector.coeff_mk, dif_pos (show j < m + 1 by omega)]
        refine X_mem_weighted_coeff_submodule _ ?_
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        nlinarith
    have hUAux : ∀ a : A, GroundRelation p m (weightedCoeffSubmodule (μ := ν × A) p m (scaledWeightFiltration6 (K := K) L))
        (selectedSlotWeight (p := p) A L) L
        (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) := fun a =>
      GroundRelation.wittVariables hΦ (a : κ) fun j hj => by
        have h1 : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
        simp only [selectedSlotWeight, if_pos a.2]
        nlinarith
    show GroundRelation _ _ _ _ _ (_ + _ + _)
    refine (GroundRelation.add hSub hΦ (GroundRelation.add hSub hΦ ?_ ?_).1 ?_).1
    · exact GroundRelation.sub2 hSub hΦ (GroundRelation.sub2 hSub hΦ (hRealization _ (fun l => (GroundRelation.add hSub hΦ (hx l) (hfr l)).1) _)
        (hRealization _ hx _)) (GroundRelation.sum2 hSub hΦ _ _ fun l _ => hUnitPow2 (hRealization _ hx _) (hfr l))
    · exact GroundRelation.sum2 hSub hΦ _ _ fun a _ =>
        hUnitPow2 (GroundRelation.sum2 hSub hΦ _ _ fun l _ => hUnitPow2 (hRealization _ hx _) (hS _)) (hu a)
    · refine GroundRelation.sum2 hSub hΦ _ _ fun a _ => ?_
      have := GroundRelation.mul hSub hΦ (hT a) (hUAux a)
      rwa [neg_add_cancel] at this

theorem aux_weight_le_sum_slotDegree (hSub : WittFiltrationCriterion)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1)
    (I : WittMultiIndex fun _ : κ => m + 1) (d : WittMultiIndex fun _ : ν × A => m + 1)
    (h : ((ev (CoordPolynomial S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (formalWittSubstitution ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d ≤ ∑ a ∈ A, slotDegree p I a := by
  set E : ℤ := Finsupp.weight (fun w : CoordIndex fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 * (2 * w.1.2)) I'
    with hE
  have hENonneg : 0 ≤ E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hEPrime : Finsupp.weight (fun w : CoordIndex fun _ : σ ⊕ ν => m + 1 =>
      (p : ℤ) ^ w.1.2 * ((fun _ => (0 : ℤ)) w.1.1 - 2 * w.1.2)) I' = -E := by
    simp only [hE, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hΦ := scaled_weight_filtration_laws (K := K) (S := S) (μ := ν × A) p m (E + 1)
  have hmem := GroundRelation.ev_monomial_coeff_mem hSub hΦ (fun _ => (0 : ℤ)) (formalWittSubstitution ρ x v A)
    (ground_relation_selected_slots hSub ρ x v A (by linarith)) I' I
  rw [mem_weighted_coeff_submodule_iff] at hmem
  have hd := hmem d
  rw [hEPrime, weight_eq_mul_sum_slotDegree] at hd
  unfold scaledWeightFiltration6 at hd
  split_ifs at hd with hc
  · have hT : (0 : ℤ) ≤ ∑ a ∈ A, (slotDegree p I a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have key : ((Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d  : ℕ) : ℤ) ≤
        ∑ a ∈ A, (slotDegree p I a : ℤ) := by
      by_contra hlt
      push_neg at hlt
      have h1 : ∑ a ∈ A, (slotDegree p I a : ℤ) + 1 ≤
          ((Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d : ℕ) : ℤ) := by
        omega
      nlinarith
    exact_mod_cast key
  · exact absurd (by simpa using hd) h
end Frame

end ArithmeticCore.FixedDegree2.WittGroundRelation
