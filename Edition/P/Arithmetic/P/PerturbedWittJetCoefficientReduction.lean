/- Reading edition
Combines perturbed equation and evaluation reductions with shifted coefficient bounds and
Jacobian inverse estimates to establish the filtered span bound for perturbed Witt jets.
-/

import P.Arithmetic.P.PerturbedWittEvaluationReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (JetCoeffIndex evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

namespace PerturbedWittJetReduction

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem coeff_eq_zero_of_index_le {Γ T : ℕ} {κ S : Type} [CommRing S]
    {P : CoordPolynomial S fun _ : κ => m + 1} (hP : P ∈ highIndexIdeal2 p m Γ T κ S) {I : WittMultiIndex fun _ : κ => m + 1}
    (hI : index p m Γ I ≤ T) : P.coeff I = 0 := by
  by_contra h
  exact absurd (hP I (mem_support_iff.2 h)) (not_lt.2 hI)

omit [Fact p.Prime] in
private theorem witt_index_mono {Γ : ℕ} {κ : Type} {I J : WittMultiIndex fun _ : κ => m + 1} (h : I ≤ J) :
    index p m Γ I ≤ index p m Γ J := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold index; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem slot_degree_mono2 {κ : Type} [DecidableEq κ] {I J : WittMultiIndex fun _ : κ => m + 1} (h : I ≤ J)
    (l : κ) : slotDegree p I l ≤ slotDegree p J l := by
  obtain ⟨D, rfl⟩ := le_iff_exists_add.mp h
  unfold slotDegree; rw [map_add]; exact Nat.le_add_right _ _

omit [Fact p.Prime] in
private theorem coeff_mul_mem_submodule_mul {K S κ : Type} [Field K] [CommRing S] [Algebra K S]
    (P P' : CoordPolynomial S fun _ : κ => m + 1) (J : WittMultiIndex fun _ : κ => m + 1) (𝔄 𝔅 : Submodule K S)
    (hP : ∀ I ≤ J, P.coeff I ∈ 𝔄) (hP' : ∀ I ≤ J, P'.coeff I ∈ 𝔅) : (P * P').coeff J ∈ 𝔄 * 𝔅 := by
  classical
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  exact Submodule.mul_mem_mul (hP _ (hq ▸ le_self_add)) (hP' _ (hq ▸ le_add_self))

private theorem eval_coeff_eq_of_coeff_eq {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : CoordinateFamily p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

private theorem ev_eval_witt_polynomial_coeff {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : CoordinateFamily p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((evalWittPolynomial p K (wittVariables p (fun _ : ι => m + 1) K) f).coeff j) =
      (evalWittPolynomial p K x f).coeff j := by
  set φ := AuxiliaryTheory.CoordinateModels.WittPolynomials.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have hMapEq12 : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (CoordPolynomial K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((evalWittPolynomial p K (AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (evalWittPolynomial p K (AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [ArithmeticCore.UniformSelection.SplitGadget.evalWittPolynomial, coe_eval₂Hom]
  rw [eval₂_comp_left, hMapEq12]
  refine eval_coeff_eq_of_coeff_eq _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, AuxiliaryTheory.CoordinateModels.WittPolynomials.wittVariables,
    WittVector.coeff_mk]
  split
  · rw [hφ, AuxiliaryTheory.CoordinateModels.WittPolynomials.ev]
    exact MvPolynomial.aeval_X _ _
  · omega

private theorem eval_universal_witt_jet_substitution {K ι ν S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : CoordinateFamily p ι S) (ρ : ν → MvPolynomial ι (WittVector p K)) (M : JetCoeffIndex K (m + 1) ν) :
    ev K (fun _ : ι => m + 1) x
        (ev K (fun _ : ν => m + 1) (fun i => evalWittPolynomial p K (wittVariables p (fun _ : ι => m + 1) K) (ρ i)) M) =
      ev K (fun _ : ν => m + 1) (fun i => evalWittPolynomial p K x (ρ i)) M := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  exact ev_eval_witt_polynomial_coeff x (ρ v.1.1) (Nat.lt_succ_iff.mp v.2)

end PerturbedWittJetReduction

open PerturbedWittJetReduction in
theorem perturbed_witt_jet_reduction : PerturbedEquationReduction → ShiftedCoeffFilteredSpanBound →
    PerturbedEvaluationReduction → JacobianInverseBoundReduction → PerturbedWittJetReduction := by
  intro hSelect hSat2 hPD hJI hSL hSub p _ m Γ t c k T K S σ ν η _ _ _ _ _ _ _ _ ρ Q x g w I hΓ hk hT hρ hQ hEvalZero hx hu hg
    hI hSlotDegreeEq
  obtain ⟨E, hE, hmem⟩ := hEvalZero
  set z := perturbedWittFamily p m x g with hz
  set U := (evalWittPolynomial p K z (jacobian5 ρ)).coeff 0 ^ (E * p ^ m) with hU
  obtain ⟨V, hV, hVU⟩ := hJI hSL hSub p m Γ c k T E K S σ ν η ρ x g w hΓ hk hT hE hρ hx hu hg
  have hN : shiftedWittJetSubstitution p m x g Q = ev K _ z Q := rfl
  set 𝔐 := positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)) *
    evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) with hSupLe2
  let W' : Submodule K (CoordPolynomial S fun _ : σ ⊕ ν => m + 1) :=
    { carrier := {P | ∀ J, index p m Γ J ≤ T → ∑ i, slotDegree p J (Sum.inr i) + p ^ m ≤ t * p ^ m →
        P.coeff J ∈ 𝔐}
      add_mem' := fun ha hb J h1 h2 => by rw [AddMonoidAlgebra.coeff_add]; exact 𝔐.add_mem (ha J h1 h2) (hb J h1 h2)
      zero_mem' := fun J _ _ => by rw [AddMonoidAlgebra.coeff_zero]; exact 𝔐.zero_mem
      smul_mem' := fun a P hP J h1 h2 => by rw [MvPolynomial.coeff_smul]; exact 𝔐.smul_mem a (hP J h1 h2) }
  have hHigh : ∀ P ∈ highIndexIdeal2 p m Γ T (σ ⊕ ν) S, P ∈ W' := fun P hP J h1 _ => by
    rw [coeff_eq_zero_of_index_le hP h1]; exact 𝔐.zero_mem
  obtain ⟨-, -, hSLAux, -⟩ := hSL p K (m + 1) η S w
  have hJ3 : evalSpace p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ) *
      evalSpace p K (m + 1) w ((c + k + 2) ^ 5 : ℕ) ≤ evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ) := by
    have : (((c + k + 2) ^ 6 : ℕ) : ℝ) =
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) + (((c + k + 2) ^ 5 : ℕ) : ℝ) := by
      push_cast; ring
    rw [this]
    exact Submodule.mul_le.2 fun a ha b hb => hSLAux _ _ a b ha hb
  have hBase4 : positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)) ≤
      positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)) * ⊤ := by
    intro a ha; simpa using Submodule.mul_mem_mul ha (Submodule.mem_top (x := (1 : S)))
  have hPointwise : ∀ M ∈ weightAtLeast p (fun _ : ν => m + 1) K 1 (t : ℝ) ⊓ weightAtMost p (fun _ : ν => m + 1) K 1 k,
      ∀ B ∈ weightAtMost p (fun _ : σ ⊕ ν => m + 1) K 1 k,
      V * ev K _ z (ev K (fun _ : ν => m + 1)
        (fun i => evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) M * B) ∈ W' := by
    intro M hM B hB
    rw [map_mul, eval_universal_witt_jet_substitution]
    set A := ev K _ (fun i => WittVector.map C (evalWittPolynomial p K x (ρ i)) +
      wittVariables p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M
    have hH := hSelect hSub p m Γ c k T K S σ ν η ρ x g w M hΓ hg
    have hsplit : V * (ev K _ (fun i => evalWittPolynomial p K z (ρ i)) M * ev K _ z B) =
        A * (V * ev K _ z B) +
          (ev K _ (fun i => evalWittPolynomial p K z (ρ i)) M - A) * (V * ev K _ z B) := by ring
    rw [hsplit]
    refine W'.add_mem ?_ (hHigh _ (Ideal.mul_mem_right _ _ hH))
    intro J hIndexJ hJt
    have h1 := coeff_mul_mem_submodule_mul (m := m) A (V * ev K _ z B) J
      (positiveFilteredSpan p K (m + 1) k (fun i : ν => evalWittPolynomial p K x (ρ i)))
      (evalSpace p K (m + 1) w ((c + k + 2) ^ 6 : ℕ))
      (fun I' hI' => hSat2 p m t k K S σ ν _ M I' hM
        (le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => slot_degree_mono2 hI' _) _) hJt))
      (fun I' hI' => hJ3 (coeff_mul_mem_submodule_mul (m := m) V (ev K _ z B) I' _ _
        (fun I'' hSub22 => hV I'' ((witt_index_mono hSub22).trans ((witt_index_mono hI').trans hIndexJ)))
        (fun I'' hSub22 => hPD hSL hSub p m Γ c k T K S σ ν η ρ x g w B I'' hΓ hk hT hx hg hB
          ((witt_index_mono hSub22).trans ((witt_index_mono hI').trans hIndexJ)))))
    exact h1
  have imported_bound_spec : ∀ P ∈ squareThickening p K (m + 1) (t : ℝ) k
      (fun i => evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (ρ i)) * weightAtMost p _ K 1 k,
      V * ev K _ z P ∈ W' := by
    intro P hP
    refine Submodule.mul_induction_on hP (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨M, hM, rfl⟩ := ha
      exact hPointwise M hM b hb
    · rw [map_add, mul_add]; exact W'.add_mem ha hb
  have hJNonneg : ev K _ z ((evalWittPolynomial p K (wittVariables p (fun _ : σ ⊕ ν => m + 1) K) (jacobian5 ρ)).coeff 0) =
      (evalWittPolynomial p K z (jacobian5 ρ)).coeff 0 := ev_eval_witt_polynomial_coeff z _ (Nat.zero_le _)
  have hfin : V * U * shiftedWittJetSubstitution p m x g Q ∈ W' := by
    have := imported_bound_spec _ hmem
    rwa [map_mul, map_pow, hJNonneg, ← hU, ← hN, ← mul_assoc] at this
  have hRest : (V * U - 1) * shiftedWittJetSubstitution p m x g Q ∈ W' :=
    hHigh _ (Ideal.mul_mem_right _ _ hVU)
  have := W'.sub_mem hfin hRest
  rw [show V * U * shiftedWittJetSubstitution p m x g Q - (V * U - 1) * shiftedWittJetSubstitution p m x g Q =
    shiftedWittJetSubstitution p m x g Q by ring] at this
  exact this I hI hSlotDegreeEq

end ArithmeticCore.FixedDegree2
