/- Reading edition
Uses filtered bounds on evaluation differences and compatibility with ring maps and
Frobenius iteration to preserve translated weight thresholds under substitution.
-/

import P.NumberFields.W.WittPolynomialSubstitutionPropertiesPart2
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds

noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound.GridInterpolation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer MvPolynomial WittAuxiliary

namespace MainProof8

section Filtration9
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : Filtration2 S} {m : ℕ} {σ : Type}

theorem has_witt_degree_bound_zero_eval {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, HasWittDegreeBound Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    HasWittDegreeBound Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).of_eq2 (add_zero 0)

theorem has_witt_degree_bound_eval_sub_eval (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, HasWittDegreeBound Φ 0 m (c i)) (hu : ∀ i, HasWittDegreeBound Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    HasWittDegreeBound Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, HasWittDegreeBound Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using HasWittDegreeBound.topPath
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).of_eq2 (add_zero γ)).add (((has_witt_degree_bound_zero_eval hf hc P).mul (hu i)).of_eq2 (zero_add γ))
end Filtration9

theorem iterate_frobenius_map_comm {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p] [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : CoordinateFamily p ι S) : CoordinateFamily.iterateFrobenius2 k (CoordinateFamily.map f z) = CoordinateFamily.map f (CoordinateFamily.iterateFrobenius2 k z) := by
  funext l
  ext j
  simp only [coeff_iterateFrobenius, CoordinateFamily.map, WittVector.map_coeff, map_pow]

theorem eval_two_witt_map_eq_map_eval {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S] (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (CoordinateFamily.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl

end MainProof8

open MainProof8 in
theorem compose_vanishing_transfer_holds : ComposeVanishingTransfer := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := vanishingFiltration (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => weightFiltration_monotone _ hxy hQ
  have hK : ∀ c : K, algebraMap K (CoordPolynomial K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change translateWitt _ K y (algebraMap K _ c) ∈ (weightFiltration2 K _).F 0
    rw [AlgHom.commutes]
    exact C_mem_weightFiltration _ c
  have hC : ∀ c : K, (C c : CoordPolynomial K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : CoordinateFamily p ι (CoordPolynomial K fun _ : Fin d => n) := CoordinateFamily.iterateFrobenius2 (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (wittVariables p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (CoordinateFamily.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (CoordinateFamily.map C y) (Ξ l)) =
      CoordinateFamily.map (algebraMap K (CoordPolynomial K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [eval_two_witt_map_eq_map_eval]
    rfl
  have e : composedWittFamily p n K dep Ξ =
      CoordinateFamily.map (algebraMap K _) (CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, iterateFrobenius_sub, e1, iterate_frobenius_map_comm, add_sub_cancel]
    rfl
  have h : ev K dep η (translateWitt dep K (CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine ev_mem_filtration_of_slot_bound Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine iterateFrobenius_coeff_mem (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine has_witt_degree_bound_eval_sub_eval hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [CoordinateFamily.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := sub_const_vanishing_degree_bound (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, weighted_sum_eq_indexWeight hn]
      exact mul_lt_mul_of_pos_right (mem_weight_gt_iff.1 hR a ha) (by positivity)
  rw [ev_translate_witt, ← e] at h
  refine mem_weight_gt_iff.2 fun a ha => ?_
  have h1 := mem_weightFiltration_iff.1 h a ha
  have h2 : Finsupp.weight (fun v => -(scaledCoordWeight p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (scaledCoordWeight p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_nat_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, truncDegWeight_eq_indexWeight] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end ArithmeticCore.NumberFields.PrimeSelectionBound.GridInterpolation
