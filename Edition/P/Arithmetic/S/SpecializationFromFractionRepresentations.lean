/- Reading edition
Homogenizes polynomials at the first coordinate and constructs a specialization on the
subring of fractions of polynomials with nonvanishing specialized denominator, proving
well-definedness when relations are respected.
-/

import P.Arithmetic.H.HeightBoundReductionChain

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.SpecializationConstruction

section Homogeneous

variable {σ k F : Type} [Field k] [Field F] [Algebra k F]

theorem aeval_mul_of_homogeneous10 {φ : MvPolynomial σ k} {n : ℕ} (hφ : φ.IsHomogeneous n) (c : F)
    (v : σ → F) : aeval (fun i => c * v i) φ = c ^ n * aeval v φ := by
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    have := hφ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [← hdeg, ← Finset.prod_pow_eq_pow_sum]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {M : ℕ}

def homogenizeAtZero4 (P : MvPolynomial (Fin (M + 1)) k) : MvPolynomial (Fin (M + 1)) k :=
  ∑ e ∈ Finset.range (P.totalDegree + 1), X 0 ^ (P.totalDegree - e) * homogeneousComponent e P

theorem homogenizeAtZero_isHomogeneous (P : MvPolynomial (Fin (M + 1)) k) :
    (homogenizeAtZero4 P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have h := (isHomogeneous_X_pow (R := k) (0 : Fin (M + 1)) (P.totalDegree - e)).mul
    (homogeneousComponent_isHomogeneous e P)
  rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp he))] at h

theorem aeval_homogenizeAtZero_of_first_one {v : Fin (M + 1) → F} (hWitness : v 0 = 1) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval v (homogenizeAtZero4 P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp [homogenizeAtZero4, hWitness, map_sum]

theorem aeval_normalized_eq_homogenize (y : Fin (M + 1) → F) (h0 : y 0 ≠ 0) (P : MvPolynomial (Fin (M + 1)) k) :
    aeval (fun i => (y 0)⁻¹ * y i) P = (y 0)⁻¹ ^ P.totalDegree * aeval y (homogenizeAtZero4 P) := by
  rw [← aeval_homogenizeAtZero_of_first_one (v := fun i => (y 0)⁻¹ * y i) (inv_mul_cancel₀ h0),
    aeval_mul_of_homogeneous10 (homogenizeAtZero_isHomogeneous P)]

end Homogeneous

section Fractions

variable {σ k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
  {x : σ → K} {v : σ → F}

variable (x v) in
def RepresentsFraction (a : K) (PQ : MvPolynomial σ k × MvPolynomial σ k) : Prop :=
  aeval v PQ.2 ≠ 0 ∧ aeval x PQ.2 * a = aeval x PQ.1

theorem fraction_rep_add {a b : K} {PQ RS : MvPolynomial σ k × MvPolynomial σ k} (ha : RepresentsFraction x v a PQ)
    (hb : RepresentsFraction x v b RS) :
    RepresentsFraction x v (a + b) (PQ.1 * RS.2 + RS.1 * PQ.2, PQ.2 * RS.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul, map_add]
  linear_combination aeval x RS.2 * ha.2 + aeval x PQ.2 * hb.2

theorem represents_fraction_mul {a b : K} {PQ RS : MvPolynomial σ k × MvPolynomial σ k} (ha : RepresentsFraction x v a PQ)
    (hb : RepresentsFraction x v b RS) : RepresentsFraction x v (a * b) (PQ.1 * RS.1, PQ.2 * RS.2) := by
  refine ⟨by simpa using mul_ne_zero ha.1 hb.1, ?_⟩
  simp only [map_mul]
  linear_combination (aeval x RS.2 * b) * ha.2 + aeval x PQ.1 * hb.2

theorem fraction_rep_neg {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k} (ha : RepresentsFraction x v a PQ) :
    RepresentsFraction x v (-a) (-PQ.1, PQ.2) := by
  refine ⟨ha.1, ?_⟩
  simp only [map_neg]
  linear_combination -ha.2

theorem fraction_rep_algebraMap (c : k) : RepresentsFraction x v (algebraMap k K c) (C c, 1) := by
  simp [RepresentsFraction]

theorem fraction_rep_X (i : σ) : RepresentsFraction x v (x i) ((X i : MvPolynomial σ k), 1) := by
  simp [RepresentsFraction]

variable (k x v) in
def RespectsLevels : Prop := ∀ P : MvPolynomial σ k, aeval x P = 0 → aeval v P = 0

theorem fraction_rep_eval_eq (hWitness : RespectsLevels k x v) {a : K} {PQ RS : MvPolynomial σ k × MvPolynomial σ k}
    (h : RepresentsFraction x v a PQ) (h' : RepresentsFraction x v a RS) :
    aeval v PQ.1 / aeval v PQ.2 = aeval v RS.1 / aeval v RS.2 := by
  rw [div_eq_div_iff h.1 h'.1]
  have := hWitness (PQ.1 * RS.2 - RS.1 * PQ.2) (by simp only [map_sub, map_mul, ← h.2, ← h'.2]; ring)
  simpa [map_sub, map_mul, sub_eq_zero] using this

variable (k x v) in
def representableSubring : Subring K where
  carrier := {a | ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, RepresentsFraction x v a PQ}
  mul_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, represents_fraction_mul ha hb⟩
  one_mem' := ⟨(1, 1), by simp [RepresentsFraction]⟩
  add_mem' := fun ⟨_, ha⟩ ⟨_, hb⟩ => ⟨_, fraction_rep_add ha hb⟩
  zero_mem' := ⟨(0, 1), by simp [RepresentsFraction]⟩
  neg_mem' := fun ⟨_, ha⟩ => ⟨_, fraction_rep_neg ha⟩

theorem mem_representableSubring_iff {a : K} :
    a ∈ representableSubring k x v ↔ ∃ PQ : MvPolynomial σ k × MvPolynomial σ k, RepresentsFraction x v a PQ :=
  Iff.rfl

variable (k x v) in
def representativePair (a : representableSubring k x v) : MvPolynomial σ k × MvPolynomial σ k :=
  (mem_representableSubring_iff.mp a.2).choose

theorem chosenRep_spec (a : representableSubring k x v) : RepresentsFraction x v a (representativePair k x v a) :=
  (mem_representableSubring_iff.mp a.2).choose_spec

variable (k x v) in
def specializeValue (a : representableSubring k x v) : F := aeval v (representativePair k x v a).1 / aeval v (representativePair k x v a).2

theorem specializeValue_eq (hWitness : RespectsLevels k x v) {a : representableSubring k x v}
    {PQ : MvPolynomial σ k × MvPolynomial σ k} (h : RepresentsFraction x v a PQ) :
    specializeValue k x v a = aeval v PQ.1 / aeval v PQ.2 :=
  fraction_rep_eval_eq hWitness (chosenRep_spec a) h

def specializationPoint2 (hWitness : RespectsLevels k x v) : RationalPoint2 K F where
  A := representableSubring k x v
  φ :=
    { toFun := specializeValue k x v
      map_one' := by
        rw [specializeValue_eq hWitness (a := 1) (PQ := (1, 1)) (by simp [RepresentsFraction])]
        simp
      map_mul' := fun a b => by
        rw [specializeValue_eq hWitness (represents_fraction_mul (chosenRep_spec a) (chosenRep_spec b)), specializeValue,
          specializeValue, map_mul, map_mul, mul_div_mul_comm]
      map_zero' := by
        rw [specializeValue_eq hWitness (a := 0) (PQ := (0, 1)) (by simp [RepresentsFraction])]
        simp
      map_add' := fun a b => by
        rw [specializeValue_eq hWitness (fraction_rep_add (chosenRep_spec a) (chosenRep_spec b)), specializeValue,
          specializeValue, div_add_div _ _ (chosenRep_spec a).1 (chosenRep_spec b).1]
        simp only [map_mul, map_add]
        ring }

theorem specializationPoint_val (hWitness : RespectsLevels k x v) {a : K} {PQ : MvPolynomial σ k × MvPolynomial σ k}
    (h : RepresentsFraction x v a PQ) : (specializationPoint2 hWitness).val a = aeval v PQ.1 / aeval v PQ.2 := by
  have ha : a ∈ (specializationPoint2 hWitness).A := ⟨PQ, h⟩
  simp only [RationalPoint2.val, ha, ↓reduceDIte]
  exact specializeValue_eq hWitness (a := ⟨a, ha⟩) h

end Fractions

end ArithmeticCore.ImportedLogarithmicSpecialAck.SpecializationConstruction

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open SpecializationConstruction

theorem exists_specialization_points : ModelPointSpecializationLift := by
  intro k K _ _ _ Y T
  classical
  have hT : ∀ t : K, ∃ PQ : MvPolynomial (Fin (Y.M + 1)) k × MvPolynomial (Fin (Y.M + 1)) k,
      aeval Y.x PQ.2 ≠ 0 ∧ aeval Y.x PQ.2 * t = aeval Y.x PQ.1 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin k (Set.range Y.x) := Y.auxProof ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k Y.x t).mp ht
    by_cases hs : aeval Y.x s = 0
    · exact ⟨(0, 1), by simp, by simp [hrs, hs]⟩
    · exact ⟨(r, s), hs, by rw [hrs]; field_simp⟩
  choose PQ hPQ using hT
  refine ⟨X 0 * ∏ t ∈ T, homogenizeAtZero4 (PQ t).2, 1 + ∑ t ∈ T, (PQ t).2.totalDegree,
    (isHomogeneous_X _ _).mul (IsHomogeneous.prod _ _ _ fun t _ => homogenizeAtZero_isHomogeneous _), ?_, ?_⟩
  · simp only [map_mul, map_prod, aeval_X, Y.x_zero, one_mul, aeval_homogenizeAtZero_of_first_one Y.x_zero]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => (hPQ t).1
  · intro F _ _ y hy hG
    simp only [map_mul, map_prod, aeval_X] at hG
    have h0 : y 0 ≠ 0 := left_ne_zero_of_mul hG
    have hT0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hG)
    have hWitness : RespectsLevels k Y.x fun i => (y 0)⁻¹ * y i := by
      intro P hP
      rw [aeval_normalized_eq_homogenize y h0, hy.2 _ _ (homogenizeAtZero_isHomogeneous P)
        (by rw [aeval_homogenizeAtZero_of_first_one Y.x_zero]; exact hP), mul_zero]
    refine ⟨specializationPoint2 hWitness, fun t ht => mem_representableSubring_iff.mpr ⟨PQ t, And.intro ?_ (hPQ t).2⟩, fun c => ?_,
      fun i => ⟨mem_representableSubring_iff.mpr ⟨_, fraction_rep_X i⟩, ?_⟩⟩
    · rw [aeval_normalized_eq_homogenize y h0]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) (hT0 t ht)
    · rw [specializationPoint_val hWitness (fraction_rep_algebraMap c)]
      simp
    · rw [specializationPoint_val hWitness (fraction_rep_X i)]
      simp [h0]

end ArithmeticCore.ImportedLogarithmicSpecialAck
