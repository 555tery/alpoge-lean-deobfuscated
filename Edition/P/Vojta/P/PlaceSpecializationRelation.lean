/- Reading edition
Defines when a function field element specializes at a point to a given value, proves
compatibility with ring operations, inverses, determinants, polynomial evaluation and
logarithmic derivatives, then assembles frame bounds from log-Jacobian estimates.
-/

module
public import P.Vojta.B.BlockHeightBoundAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.CenteredGaussianCombinations
open HeightFunctions StatementData NumberField Height MvPolynomial Module

namespace Frames2

variable {K F : Type} [Field K] [Field F]

def HasComplexValue (z : RationalPoint2 K F) (y : K) (y' : F) : Prop := ∃ h : y ∈ z.A, z.φ ⟨y, h⟩ = y'

variable {z : RationalPoint2 K F}

theorem HasComplexValue.of_finite_step_set (a : z.A) : HasComplexValue z a (z.φ a) := ⟨a.2, rfl⟩

theorem HasComplexValue.val_eq_measure {y : K} {y' : F} (h : HasComplexValue z y y') : z.val y = y' := by
  obtain ⟨hy, rfl⟩ := h
  unfold RationalPoint2.val
  simp [hy]

theorem HasComplexValue.congr_value {y : K} {y' y'' : F} (h : HasComplexValue z y y') (e : y' = y'') : HasComplexValue z y y'' :=
  e ▸ h

theorem HasComplexValue.projector_eq_zero_of_radius_lt {y' : F} (h : HasComplexValue z 0 y') : y' = 0 := by
  obtain ⟨h0, rfl⟩ := h
  have e : (⟨0, h0⟩ : z.A) = 0 := rfl
  rw [e, map_zero]

theorem HasComplexValue.add {a b : K} {a' b' : F} (ha : HasComplexValue z a a') (hb : HasComplexValue z b b') :
    HasComplexValue z (a + b) (a' + b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.add_mem ha hb, map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem HasComplexValue.sub2 {a b : K} {a' b' : F} (ha : HasComplexValue z a a') (hb : HasComplexValue z b b') :
    HasComplexValue z (a - b) (a' - b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.sub_mem ha hb, map_sub z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem HasComplexValue.mul {a b : K} {a' b' : F} (ha : HasComplexValue z a a') (hb : HasComplexValue z b b') :
    HasComplexValue z (a * b) (a' * b') := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  exact ⟨z.A.mul_mem ha hb, map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩⟩

theorem HasComplexValue.intCast2 (n : ℤ) : HasComplexValue z (n : K) (n : F) := by
  simpa using HasComplexValue.of_finite_step_set (z := z) (n : z.A)

theorem HasComplexValue.natCast (n : ℕ) : HasComplexValue z (n : K) (n : F) := by
  simpa using HasComplexValue.of_finite_step_set (z := z) (n : z.A)

theorem HasComplexValue.inv2 {a : K} {a' : F} (ha : HasComplexValue z a a') (hi : a⁻¹ ∈ z.A) : HasComplexValue z a⁻¹ a'⁻¹ := by
  refine ⟨hi, ?_⟩
  obtain ⟨ha, rfl⟩ := ha
  by_cases h0 : a = 0
  · have e1 : (⟨a, ha⟩ : z.A) = 0 := Subtype.ext h0
    have e2 : (⟨a⁻¹, hi⟩ : z.A) = 0 := Subtype.ext (by simp [h0])
    rw [e1, e2, map_zero, inv_zero]
  · have e : (⟨a⁻¹, hi⟩ : z.A) * ⟨a, ha⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h0)
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, e, map_one])

theorem HasComplexValue.sum2 {ι : Type} (s : Finset ι) {a : ι → K} {a' : ι → F} (h : ∀ i, HasComplexValue z (a i) (a' i)) :
    HasComplexValue z (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasComplexValue.of_finite_step_set (z := z) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

theorem HasComplexValue.det {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n K} {M' : Matrix n n F}
    (h : ∀ i j, HasComplexValue z (M i j) (M' i j)) : HasComplexValue z M.det M'.det := by
  choose hm hWitness using h
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hm i j⟩
  have e1 : ((N.det : z.A) : K) = M.det := by
    rw [show ((N.det : z.A) : K) = z.A.subtype N.det from rfl, RingHom.map_det]
    congr 1
  have e2 : z.φ N.det = M'.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hWitness i j
  have h := HasComplexValue.of_finite_step_set (z := z) N.det
  rwa [e2, e1] at h

theorem HasComplexValue.aeval {ι : Type} {X : ι → K} {x : ι → F} (hX : ∀ l, HasComplexValue z (X l) (x l))
    (p : MvPolynomial ι ℤ) : HasComplexValue z (aeval X p) (aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using HasComplexValue.intCast2 (z := z) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (hX l)

theorem derivation_aeval_eq_sum_pderiv6 [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation ℚ K K) (Y : ι → K)
    (p : MvPolynomial ι ℤ) : D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) = aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) = Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_congr rfl fun l _ => by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

theorem log_deriv_quotient_add_nat [CharZero K] (D : Derivation ℚ K K) (c : ℕ) {p q : K} {p' q' dp dq : F} (hp : HasComplexValue z p p')
    (hq : HasComplexValue z q q') (hInvMem40 : q⁻¹ ∈ z.A) (hDiffP : HasComplexValue z (D p) dp) (hDiffQ : HasComplexValue z (D q) dq)
    (hu : (p / q + c)⁻¹ ∈ z.A) :
    HasComplexValue z (D (p / q + c) / (p / q + c)) ((dp * q' - p' * dq) / q' ^ 2 / (p' / q' + c)) := by
  have hu' : HasComplexValue z (p / q + c) (p' / q' + c) := by
    simp only [div_eq_mul_inv]
    exact (hp.mul (hq.inv2 hInvMem40)).add (HasComplexValue.natCast c)
  have e : D (p / q + c) / (p / q + c) = q⁻¹ * q⁻¹ * (q * D p - p * D q) * (p / q + c)⁻¹ := by
    rw [map_add, D.leibniz_div, D.map_natCast, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [e]
  exact ((((hq.inv2 hInvMem40).mul (hq.inv2 hInvMem40)).mul ((hq.mul hDiffP).sub2 (hp.mul hDiffQ))).mul (hu'.inv2 hu)).congr_value
    (by ring)

theorem tangent_vector_eq_of_pderiv_eq_zero (S : System) {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F} (hx : S.satisfiesStageHypotheses x v) (s : S.σ)
    (w : S.σ ⊕ S.ν → F) (h1 : ∀ t, w (.inl t) = if s = t then 1 else 0)
    (h2 : ∀ i, ∑ l, w l * aeval x (pderiv l (S.ρ i)) = 0) : w = v s := by
  obtain ⟨-, hDetAux4, hv1, hVSpec3⟩ := hx
  set δ : S.ν → F := fun j => w (.inr j) - v s (.inr j) with hδ
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).mulVec δ = 0 := by
    funext i
    have e1 := h2 i
    have e2 := hVSpec3 s i
    rw [Fintype.sum_sum_type] at e1 e2
    simp only [h1] at e1
    simp only [hv1] at e2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hδ]
    rw [Finset.sum_congr rfl fun j _ => (by ring : aeval x (pderiv (.inr j) (S.ρ i)) * (w (.inr j) - v s (.inr j)) =
      w (.inr j) * aeval x (pderiv (.inr j) (S.ρ i)) - v s (.inr j) * aeval x (pderiv (.inr j) (S.ρ i))),
      Finset.sum_sub_distrib]
    linear_combination e1 - e2
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hDetAux4 hmul
  funext l
  cases l with
  | inl t => rw [h1, hv1]
  | inr j => exact sub_eq_zero.1 (congrFun h0 j)

def coordinateTuple {S : System} {lead : S.B → S.σ} (M : S.ImportedModel lead) (k : S.Frame) (i : Fin M.P.n) : M.P.K :=
  S.frameRatio2 lead M.X k (M.free i)

end Frames2

open Frames2

theorem frame_bound_from_log_jacobian_holds : frameBoundFromLogJacobian := by
  intro hPartition4 S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := hPartition4 M.P
    {k : S.Frame // (∀ i, coordinateTuple M k i ≠ 0) ∧ M.P.logJacobian2 (coordinateTuple M k) ≠ 0} (fun k => coordinateTuple M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shiftDerivation p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (coordinateTuple M p.1 p.2)⁻¹), fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d (Set.mem_univ d)
  refine ⟨C, ?_⟩
  intro F _ _ hd x v z hx _ hG hq hX a b ha hb
  have hXSpec : ∀ l, HasComplexValue z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have hPMem : ∀ j l, M.P.shiftDerivation j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.shiftDerivation p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (coordinateTuple M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (coordinateTuple M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have hDerivative : ∀ j l, HasComplexValue z (M.P.shiftDerivation j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, hPMem j l⟩) = v (M.free j).1 := by
      refine tangent_vector_eq_of_pderiv_eq_zero S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, hPMem j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, hPMem j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have hWitness := HasComplexValue.sum2 Finset.univ fun l =>
          (HasComplexValue.aeval hXSpec (pderiv l (S.ρ i))).mul (HasComplexValue.of_finite_step_set (z := z) ⟨_, hPMem j l⟩)
        rw [← derivation_aeval_eq_sum_pderiv6, M.zero i, map_zero] at hWitness
        rw [← hWitness.projector_eq_zero_of_radius_lt]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨hPMem j l, congrFun hw l⟩
  have hU : ∀ k i, HasComplexValue z (coordinateTuple M k i) (S.frameRatio2 lead x k (M.free i)) := by
    intro k i
    simp only [coordinateTuple, System.frameRatio2, div_eq_mul_inv]
    exact ((hXSpec _).mul ((hXSpec _).inv2 (hinv _))).add (HasComplexValue.natCast _)
  have hLeadSpec : ∀ k, HasComplexValue z (M.P.logJacobian2 (coordinateTuple M k)) (S.frameLogJacobian lead x v k) := by
    intro k
    have h := HasComplexValue.det (z := z) (M := Matrix.of fun i j => M.P.shiftDerivation j (coordinateTuple M k i) / coordinateTuple M k i)
      fun i j => log_deriv_quotient_add_nat (M.P.shiftDerivation j) (k.2.2 (M.free i) : ℕ) (hXSpec _) (hXSpec _) (hinv _) (hDerivative j _)
        (hDerivative j _) (hUinv k i)
    refine h.congr_value ?_
    rw [System.frameLogJacobian, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have hNonzeroImp : ∀ k, (S.frameLogJacobian lead x v k ≠ 0 ∧ ∀ t, S.frameRatio2 lead x k t ≠ 0) →
      (∀ i, coordinateTuple M k i ≠ 0) ∧ M.P.logJacobian2 (coordinateTuple M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.projector_eq_zero_of_radius_lt
    · have h := hLeadSpec k
      rw [h0] at h
      exact h.projector_eq_zero_of_radius_lt
  have key := hC F hd z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, hNonzeroImp _ (ha w)⟩) (fun w => ⟨b w, hNonzeroImp _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold placeLogSum
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(hLeadSpec (a w)).val_eq_measure]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.frameRatio2 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (coordinateTuple M (b w) i)) ≠ 1 := by
      have hWitness : ∀ i, z.val (coordinateTuple M (b w) i) = S.frameRatio2 lead x (b w) (M.free i) := fun i => (hU (b w) i).val_eq_measure
      simp only [hWitness]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(hLeadSpec (b w)).val_eq_measure]
    by_cases h : ∃ t, w (S.frameRatio2 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end ArithmeticCore.V.CenteredGaussianCombinations
