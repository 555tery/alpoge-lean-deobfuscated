/- Reading edition
Pulls truncated polynomials back along a polynomial map of Witt vectors, proving
evaluation compatibility, weight bounds scaled by degree, and vanishing transfer, then
assembles a grid interpolation bound from a zero test.
-/

import P.NumberFields.C.ConstraintSubspacesAndDimensionGain
import P.CoordinateModels.P.PolynomialSubstitutionWeightBounds
import P.Arithmetic.W.WeightedDegenerationAndGridVanishing
import P.Elimination.W.WittEliminationAndGridVanishing

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound.PolynomialPullback
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def composedWittFamily (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type}
    (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : CoordinateFamily p ι (CoordPolynomial K fun _ : Fin d => n) :=
  CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval₂ (WittVector.map C)
      (wittVariables p (fun _ : Fin d => n) K) (Ξ l)

def EvalComposeCompatible : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : CoordPolynomial K dep),
        (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (composedWittFamily p n K dep Ξ) R) =
      ev K dep (CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval z (Ξ l)) R

def ComposeWeightBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : CoordPolynomial K dep),
        (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ weightAtMost p dep K 1 N →
    ev K dep (composedWittFamily p n K dep Ξ) R ∈ weightAtMost p (fun _ : Fin d => n) K 1 (e₀ * N)

def ComposeVanishingTransfer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι]
      [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ)
    (R : CoordPolynomial K dep),
    (∀ l, dep l ≤ n) → R ∈ translatedWeightAbove dep K (CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (composedWittFamily p n K dep Ξ) R ∈ translatedWeightAbove (fun _ : Fin d => n) K y 1 θ

end ArithmeticCore.NumberFields.PrimeSelectionBound.PolynomialPullback

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound.PolynomialPullback
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace WittCompose

variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem witt_map_ev_eval_eq {d n : ℕ} (z : Fin d → WittVector p K)
    (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.map (ev K (fun _ : Fin d => n) z : CoordPolynomial K (fun _ : Fin d => n) →+* K)
        (eval₂ (WittVector.map C) (wittVariables p (fun _ : Fin d => n) K) P) =
      eval (fun i => WittVector.map (ev K (fun _ : Fin d => n) z : CoordPolynomial K (fun _ : Fin d => n) →+* K)
        (wittVariables p (fun _ : Fin d => n) K i)) P := by
  rw [MvPolynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

theorem truncate_eval_congr {d n : ℕ} {x y : Fin d → WittVector p K}
    (h : ∀ i, WittVector.truncate n (x i) =
    WittVector.truncate n (y i)) (P : MvPolynomial (Fin d) (WittVector p K)) :
    WittVector.truncate n (eval x P) = WittVector.truncate n (eval y P) := by
  rw [eval, eval, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
  congr 1
  funext i
  exact h i

end WittCompose

open WittCompose in
theorem eval_compose_compatible_holds : EvalComposeCompatible := by
  intro p _ K _ _ ι dep d n Ξ z R hn
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun j => ?_) R
  have key : WittVector.truncate n (WittVector.map (ev K (fun _ : Fin d => n) z : _ →+* K)
      (eval₂ (WittVector.map C) (wittVariables p (fun _ : Fin d => n) K) (Ξ l))) =
          WittVector.truncate n (eval z (Ξ l)) := by
    rw [witt_map_ev_eval_eq]
    exact truncate_eval_congr (fun i => truncate_map_ev_genericWitt (K := K) (dep := fun _ : Fin d => n) z i) _
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, CoordinateFamily.iterateFrobenius2,
      WittVector.iterate_frobenius_coeff, CoordinateFamily.map,
    WittVector.map_coeff, composedWittFamily, CoordinateFamily.iterateFrobenius2, WittVector.iterate_frobenius_coeff, map_pow, hj]

end ArithmeticCore.NumberFields.PrimeSelectionBound.PolynomialPullback

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound.PolynomialPullback
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace DegreeTheory
open AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ}
  {σ : Type}

theorem has_witt_degree_bound_eval (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0)
    {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, WittAuxiliary.HasWittDegreeBound Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : WittAuxiliary.HasWittDegreeBound Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
  have hProdMem : ∀ s : Finset σ, WittAuxiliary.HasWittDegreeBound Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittAuxiliary.HasWittDegreeBound.one2
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eq2 (by push_cast; ring)
  have hc : WittAuxiliary.HasWittDegreeBound Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (hProdMem a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem weight_intCast_eq_natCast {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι)
    (a : WittMultiIndex dep) :
    Finsupp.weight (fun v => (scaledCoordWeight p n T v : ℤ)) a = (Finsupp.weight (scaledCoordWeight p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end DegreeTheory

open DegreeTheory FiltrationTransfer in
theorem compose_weight_bound_holds : ComposeWeightBound := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn hFiltrationRelation hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (weightFiltration p (fun _ : Fin d => n) K n Finset.univ).F := WittAuxiliary.weightFiltration_monotone _
  have h : ev K dep (composedWittFamily p n K dep Ξ) R ∈
      (weightFiltration p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine ev_mem_filtration_of_slot_bound _ hm (fun c => WittAuxiliary.C_mem_weightFiltration _ c)
        (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine iterateFrobenius_coeff_mem (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (wittVariables p (fun _ : Fin d => n) K) (Ξ l)) l
        (has_witt_degree_bound_eval hm (fun c => WittAuxiliary.C_mem_weightFiltration _ c) zero_le_one (fun i => ?_) (hFiltrationRelation l)) (le_refl j)
      simpa using genericWitt_degreeBound (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, weighted_sum_eq_indexWeight hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_weightAtMost_iff.1 hR a ha)
          (by positivity))
        (Nat.cast_nonneg _)
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := WittAuxiliary.mem_weightFiltration_iff.1 h a ha
  rw [weight_intCast_eq_natCast, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, truncDegWeight_eq_indexWeight] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end ArithmeticCore.NumberFields.PrimeSelectionBound.PolynomialPullback

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound.PolynomialPullback
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AuxiliaryTheory.CoordinateModels.WittPolynomials.FiltrationTransfer MvPolynomial WittAuxiliary

namespace MainProof8

section Filtration9
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : Filtration2 S} {m : ℕ}
  {σ : Type}

theorem has_witt_degree_bound_eval {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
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

theorem has_witt_degree_bound_eval_sub_eval (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0)
    {u c : σ → WittVector p S}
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
    exact ((hP.mul (hu0 i)).of_eq2 (add_zero γ)).add
        (((has_witt_degree_bound_eval hf hc P).mul (hu i)).of_eq2 (zero_add γ))
end Filtration9

theorem iterate_frobenius_map_comm {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : CoordinateFamily p ι S) : CoordinateFamily.iterateFrobenius2 k (CoordinateFamily.map f z) =
        CoordinateFamily.map f (CoordinateFamily.iterateFrobenius2 k z) := by
  funext l
  ext j
  simp only [coeff_iterateFrobenius, CoordinateFamily.map, WittVector.map_coeff, map_pow]

theorem eval_two_witt_map_eq_map_eval {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S]
    (f : K →+* S) {d : ℕ}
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
      · have := sub_const_vanishing_degree_bound (p := p) (K := K) (dep := fun _ : Fin d => n)
            (n := n) Finset.univ y i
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
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast,
      truncDegWeight_eq_indexWeight] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end ArithmeticCore.NumberFields.PrimeSelectionBound.PolynomialPullback

end

section

open MvPolynomial
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ConstantTuple2

theorem grid_interpolation_of_zero_test (h₁ : PolynomialPullback.EvalComposeCompatible) (h₂ : PolynomialPullback.ComposeWeightBound) (h₃ : PolynomialPullback.ComposeVanishingTransfer)
    {B : ℕ → ℕ → ℕ → ℕ}
    (exists_bounded_coeffs_det_ne_zero : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p →
        ∀ (N θ : ℝ) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ weightAtMost p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ translatedWeightAbove _ _ (integerWittPoint p _ ω) 1 θ) → Q = 0) :
    GridInterpolationBound B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn hFiltrationRelation hθ hN hQ hω z
  refine mem_vanishing_iff_ev_diff_eq_zero.2 fun I _ => ?_
  have hMemLevel : D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈ weightAtMost p dep (PrimeCoordinates.PrimeFieldClosure p) 1 N := mem_weightAtMost_iff.2 fun a ha =>
    (mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hQ) a ha).trans (sub_le_self _ (indexWeight_nonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (PrimeCoordinates.PrimeFieldClosure p) I Q ∈ translatedWeightAbove dep (PrimeCoordinates.PrimeFieldClosure p)
        (CoordinateFamily.iterateFrobenius2 (fun l => n - dep l) fun l => eval (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) ω) (Ξ l)) 1 θ :=
    fun ω h => mem_weight_gt_iff.2 fun a ha => by
      have h1 := mem_weight_gt_iff.1 (diff_mem_vanishing_space I (hω ω h)) a ha
      have h2 : indexWeight p (indicatorWeight2 T) a ≤ indexWeight p 1 a :=
          indexWeight_mono (fun l => by unfold indicatorWeight2; split_ifs <;> simp) a
      linarith
  have h0 := exists_bounded_coeffs_det_ne_zero d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn hFiltrationRelation hMemLevel)
    fun ω h => h₃ p _ ι dep d n Ξ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end ArithmeticCore.NumberFields.PrimeSelectionBound

end

end

namespace ArithmeticCore.NumberFields.PrimeSelectionBound

open AuxiliaryTheory.CoordinateModels.WittPolynomials in
theorem grid_interpolation_min_bound : GridInterpolationBound fun d n M =>
    min (PolynomialElimination.gridBound d n M) (ConstantTuple2.dimensionDepthBound d n M) := by
  refine grid_interpolation_of_zero_test PolynomialPullback.eval_compose_compatible_holds PolynomialPullback.compose_weight_bound_holds PolynomialPullback.compose_vanishing_transfer_holds fun d n M p _ => ?_
  rcases le_total (PolynomialElimination.gridBound d n M) (ConstantTuple2.dimensionDepthBound d n M) with h | h
  · rw [min_eq_left h]
    exact fun hp N θ Q hθ hN hQ => PolynomialElimination.grid_vanishing d n M p hp _ θ Q hθ
      (mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans hN)
  · rw [min_eq_right h]
    exact fun hp => ConstantTuple2.eq_zero_of_vanishing_on_small_points d n M p hp _

end ArithmeticCore.NumberFields.PrimeSelectionBound
