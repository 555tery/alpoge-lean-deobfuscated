/- Reading edition
Uses a filtration defined by lower weight thresholds to bound the input index plus right
slot degrees by the output index, complementary slot degrees, and auxiliary weight.
-/

import P.Arithmetic.F.FilteredWittCoefficientCalculus
import P.Arithmetic.W.WittIncrementSpecialisation

noncomputable section
namespace ArithmeticCore.FixedDegree2.WittGroundRelation
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

private def negativeWeightFiltration (K S : Type) [Field K] [CommRing S] [Algebra K S] (n : ℤ) (U : ℕ) :
    Submodule K S :=
  if 0 ≤ n + (U : ℤ) then ⊤ else ⊥

section FieldAlgebra
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]

private theorem negative_weight_filtration_laws (p m : ℕ) (μ : Type) :
    IsMultiplicativeFiltration (weightedCoeffSubmodule (μ := μ) p m (negativeWeightFiltration K S)) := by
  apply coeffwiseFiltration_isMultiplicative
  · intro U a b hab
    unfold negativeWeightFiltration
    by_cases h : 0 ≤ a + (U : ℤ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · simp [negativeWeightFiltration]
  · intro a b U U'
    unfold negativeWeightFiltration
    by_cases h : 0 ≤ a + b + ((U + U' : ℕ) : ℤ)
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      by_cases ha : 0 ≤ a + (U : ℤ)
      · have hb : ¬ 0 ≤ b + (U' : ℤ) := by push_cast at h; omega
        rw [if_neg hb, Submodule.mul_bot]
      · rw [if_neg ha, Submodule.bot_mul]

private theorem mem_negative_weight_of_nonneg {p m : ℕ} {μ : Type} {n : ℤ} (hn : 0 ≤ n)
    (f : CoordPolynomial S fun _ : μ => m + 1) : f ∈ weightedCoeffSubmodule p m (negativeWeightFiltration K S) n := by
  refine fun d => ?_
  unfold negativeWeightFiltration
  rw [if_pos (by positivity)]
  exact Submodule.mem_top

private theorem add_weight_nonneg_of_coeff_ne_zero {p m : ℕ} {μ : Type} {n : ℤ} {f : CoordPolynomial S fun _ : μ => m + 1}
    (hf : f ∈ weightedCoeffSubmodule p m (negativeWeightFiltration K S) n) {d : WittMultiIndex fun _ : μ => m + 1} (hd : f.coeff d ≠ 0) :
    0 ≤ n + (Finsupp.weight (fun v : CoordIndex fun _ : μ => m + 1 => p ^ v.1.2) d : ℤ) := by
  have h := hf d
  unfold negativeWeightFiltration at h
  split_ifs at h with h'
  · exact h'
  · exact absurd ((Submodule.mem_bot K).1 h) hd
private theorem X_mem_negative_weight_filtration {p m : ℕ} {μ : Type} (w : CoordIndex fun _ : μ => m + 1) {n : ℤ}
    (hn : 0 ≤ n + (p : ℤ) ^ w.1.2) :
    (X w : CoordPolynomial S fun _ : μ => m + 1) ∈ weightedCoeffSubmodule p m (negativeWeightFiltration K S) n := by
  classical
  refine fun e => ?_
  by_cases he : Finsupp.single w 1 = e
  · subst he
    unfold negativeWeightFiltration
    rw [if_pos]
    · exact Submodule.mem_top
    · simpa [Finsupp.weight_apply, Finsupp.sum_single_index] using hn
  · rw [MvPolynomial.coeff_X, if_neg he]
    exact zero_mem _
end FieldAlgebra

private theorem weight_eq_index_add_compl_slotDegree {p m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : ℕ}
    (hΓ : 2 * m + 2 ≤ Γ) (A : Finset κ) (I : WittMultiIndex fun _ : κ => m + 1) :
    Finsupp.weight (fun w : CoordIndex fun _ : κ => m + 1 =>
        (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2) I =
      (index p m Γ I : ℤ) + ((∑ a ∈ Aᶜ, slotDegree p I a : ℕ) : ℤ) := by
  simp only [index, slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Aᶜ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq]
  by_cases ha : w.1.1 ∈ A
  · rw [if_pos ha, if_neg (by simpa using ha)]
    push_cast
    ring
  · rw [if_neg ha, if_pos (by simpa using ha)]
    push_cast
    ring

private theorem weight_eq_index_add_inr_slotDegree {p m : ℕ} {σ ν : Type} [Fintype ν] [DecidableEq σ]
    [DecidableEq ν] {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ) (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1) :
    Finsupp.weight (fun w : CoordIndex fun _ : σ ⊕ ν => m + 1 => (p : ℤ) ^ w.1.2 *
        ((Sum.elim (fun _ => (Γ : ℤ)) (fun _ => (Γ : ℤ) + 1) : σ ⊕ ν → ℤ) w.1.1 - 2 * w.1.2)) I' =
      (index p m Γ I' : ℤ) + ((∑ i, slotDegree p I' (Sum.inr i) : ℕ) : ℤ) := by
  simp only [index, slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : 2 * w.1.2 ≤ Γ := by have : w.1.2 < m + 1 := w.2; omega
  rw [Nat.cast_sub hw, ← Finset.mul_sum]
  obtain ⟨⟨l, j⟩, hj⟩ := w
  cases l with
  | inl s => simp
  | inr i =>
    simp only [Sum.elim_inr, Sum.inr.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S σ ν κ : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ] [DecidableEq κ]

theorem index_le [DecidableEq σ] [DecidableEq ν] (hSub : WittFiltrationCriterion) {Γ : ℕ} (hΓ : 2 * m + 2 ≤ Γ)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (I' : WittMultiIndex fun _ : σ ⊕ ν => m + 1)
    (I : WittMultiIndex fun _ : κ => m + 1) (d : WittMultiIndex fun _ : ν × A => m + 1)
    (h : ((ev (CoordPolynomial S fun _ : ν × A => m + 1) (fun _ : σ ⊕ ν => m + 1) (formalWittSubstitution ρ x v A)
      (monomial I' 1)).coeff I).coeff d ≠ 0) :
    index p m Γ I' + ∑ i, slotDegree p I' (Sum.inr i) ≤ index p m Γ I + ∑ a ∈ Aᶜ, slotDegree p I a +
      Finsupp.weight (fun q : CoordIndex fun _ : ν × A => m + 1 => p ^ q.1.2) d := by
  let Φ : ℤ → Submodule K (CoordPolynomial S fun _ : ν × A => m + 1) := weightedCoeffSubmodule p m (negativeWeightFiltration K S)
  have hΦ : IsMultiplicativeFiltration Φ := negative_weight_filtration_laws p m (ν × A)
  let ω : (CoordIndex fun _ : κ => m + 1) → ℤ := fun w =>
    (p : ℤ) ^ w.1.2 * ((Γ : ℤ) - 2 * w.1.2) + if w.1.1 ∈ A then 0 else (p : ℤ) ^ w.1.2
  let γ : σ ⊕ ν → ℤ := Sum.elim (fun _ => (Γ : ℤ)) fun _ => (Γ : ℤ) + 1
  have hC : ∀ s : WittVector p (CoordPolynomial S fun _ : ν × A => m + 1),
      GroundRelation p m Φ ω 0 (WittVector.map (C : _ →+* AuxiliaryWittPolynomial2 m S ν κ A) s) := fun s =>
    GroundRelation.map_C2 s fun j _ => mem_negative_weight_of_nonneg (by
      have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
      linarith) _
  have hS : ∀ s : WittVector p S, GroundRelation p m Φ ω 0 (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap S (CoordPolynomial S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hK : ∀ s : WittVector p K, GroundRelation p m Φ ω 0 (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)) s) := by
    intro s
    have e : WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)) s =
        WittVector.map C (WittVector.map (algebraMap K (CoordPolynomial S fun _ : ν × A => m + 1)) s) := by
      ext n
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    rw [e]
    exact hC _
  have hGroundIn : ∀ a ∈ A, GroundRelation p m Φ ω Γ (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine GroundRelation.wittVariables hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_pos ha, add_zero]
  have hGroundOut : ∀ a ∉ A, GroundRelation p m Φ ω (Γ + 1) (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) := by
    intro a ha
    refine GroundRelation.wittVariables hΦ a fun j hj => ?_
    show _ ≤ (p : ℤ) ^ j * ((Γ : ℤ) - 2 * j) + if a ∈ A then 0 else (p : ℤ) ^ j
    rw [if_neg ha]
    exact le_of_eq (by ring)
  have hGroundAll : ∀ a, GroundRelation p m Φ ω Γ (wittVariables p (fun _ : κ => m + 1) (CoordPolynomial S fun _ : ν × A => m + 1) a) := by
    intro a
    by_cases ha : a ∈ A
    · exact hGroundIn a ha
    · exact GroundRelation.mono hΦ (by omega) (hGroundOut a ha)
  have hGroundL : ∀ l, GroundRelation p m Φ ω Γ (liftedLinearIncrement v A l) := by
    intro l
    refine GroundRelation.sum2 hSub hΦ _ _ fun a _ => ?_
    exact GroundRelation.mono hΦ (by omega) (GroundRelation.mul hSub hΦ (hS (v l a)) (hGroundAll a))
  have hx : ∀ l, GroundRelation p m Φ ω 0 (WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l)) := fun l => hS _
  have hGroundConst : ∀ q, GroundRelation p m Φ ω 1 (WittVector.map (C : _ →+* AuxiliaryWittPolynomial2 m S ν κ A)
      (formalDirectionalDerivative (m := m) ρ x v A q)) := by
    intro q
    refine GroundRelation.map_C2 _ fun j hj => ?_
    have hj' : j < m + 1 := by omega
    simp only [formalDirectionalDerivative, WittVector.coeff_mk, dif_pos hj']
    refine X_mem_negative_weight_filtration _ ?_
    show (0 : ℤ) ≤ _ + (p : ℤ) ^ j
    have : (0 : ℤ) ≤ (p : ℤ) ^ j * (2 * j) := by positivity
    nlinarith
  have hGroundSubst : ∀ l, GroundRelation p m Φ ω (γ l) (formalWittSubstitution ρ x v A l) := by
    rintro (s | i)
    · exact hGroundL (.inl s)
    · have hT := (GroundRelation.ev_add_taylor hSub hΦ (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)))
        (fun l => WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l)) (liftedLinearIncrement v A) hK hx
        (Int.natCast_nonneg Γ) hGroundL (ρ i)).2
      show GroundRelation p m Φ ω ((Γ : ℤ) + 1) (_ + _ + _)
      refine (GroundRelation.add hSub hΦ (GroundRelation.add hSub hΦ (GroundRelation.mono hΦ (by omega) hT) ?_).1 ?_).1
      · refine GroundRelation.sum2 hSub hΦ _ _ fun a ha => ?_
        have h0 : GroundRelation p m Φ ω 0 (∑ l, eval₂ (WittVector.map (algebraMap K (AuxiliaryWittPolynomial2 m S ν κ A)))
            (fun l => WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (x l)) (pderiv l (ρ i)) *
              WittVector.map (algebraMap S (AuxiliaryWittPolynomial2 m S ν κ A)) (v l a)) :=
          GroundRelation.sum2 hSub hΦ _ _ fun l _ =>
            GroundRelation.mono hΦ (by omega) (GroundRelation.mul hSub hΦ (GroundRelation.eval hSub hΦ _ _ hK hx _) (hS _))
        exact GroundRelation.mono hΦ (by omega) (GroundRelation.mul hSub hΦ h0 (hGroundOut a (Finset.mem_compl.1 ha)))
      · refine GroundRelation.sum2 hSub hΦ _ _ fun a _ => ?_
        exact GroundRelation.mono hΦ (by omega) (GroundRelation.mul hSub hΦ (hGroundConst (i, a)) (hGroundIn a a.2))
  have hM := GroundRelation.ev_monomial_coeff_mem hSub hΦ γ (formalWittSubstitution ρ x v A) hGroundSubst I' I
  have h0 := add_weight_nonneg_of_coeff_ne_zero hM h
  rw [weight_eq_index_add_compl_slotDegree hΓ A I, weight_eq_index_add_inr_slotDegree hΓ I'] at h0
  omega

end ArithmeticCore.FixedDegree2.WittGroundRelation
