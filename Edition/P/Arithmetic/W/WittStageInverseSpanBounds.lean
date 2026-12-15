/- Reading edition
Derives weighted span bounds for determinants and adjugate entries of Witt vector matrices
and uses them to establish the stage inverse reduction.
-/

import P.Arithmetic.F.FixedDegreeStageInterpolationFramework

noncomputable section
namespace ArithmeticCore.FixedDegree2
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem weightedSpanBound_mono4 (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) {c c' : ℝ} (hc : c ≤ c') {a : WittVector p S}
    (ha : WittWeightBound p K n w c a) : WittWeightBound p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)

private theorem weightedSpanBound_intCast (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) (c : ℕ) (k : ℤ) :
    WittWeightBound p K n w (c : ℝ) (k : WittVector p S) :=
  weightedSpanBound_mono4 h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)

private theorem weightedSpanBound_sum3 (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) {ι : Type} (u : Finset ι) (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, WittWeightBound p K n w (c : ℝ) (f i)) : WittWeightBound p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using weightedSpanBound_intCast (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp)) (ih fun k hk => hf k (by simp [hk]))).1

private theorem weightedSpanBound_prod (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) {ι : Type} (u : Finset ι) (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, WittWeightBound p K n w (c : ℝ) (f i)) :
    WittWeightBound p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using weightedSpanBound_intCast (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c = c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp)) (ih fun k hk => hf k (by simp [hk]))

private theorem witt_span_bound_det (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, WittWeightBound p K n w (c : ℝ) (A a b)) :
    WittWeightBound p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine weightedSpanBound_sum3 h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (weightedSpanBound_intCast h 0 (Equiv.Perm.sign σ : ℤ))
    (weightedSpanBound_prod h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this

private theorem witt_span_bound_adjugate_entry (h : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, WittWeightBound p K n w (c : ℝ) (A a b)) (i l : ι) :
    WittWeightBound p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine witt_span_bound_det h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using weightedSpanBound_intCast (K := K) (w := w) h c 1
    · simpa using weightedSpanBound_intCast (K := K) (w := w) h c 0
  · exact hA a b
end

theorem stage_inverse_reduction : StageInverseReduction := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, hUnitSpec⟩ := hc.units
  obtain ⟨hElements, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.eventual_base_mem z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, hDeltaSpec⟩ := (hUnitSpec j).1
  choose x' hx' hFamilyAt using fun l => (hx l).2
  have hC : P.auxiliary z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [Wiring.auxiliary, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have hFormBound : ∀ a b, WittWeightBound p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, Wiring.eventual_base_mem]
    split_ifs
    · exact (hElements _).2 _
    · simpa using weightedSpanBound_intCast (K := K) (w := w) (n := m + 1) h g 1
    · simpa using weightedSpanBound_intCast (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'), Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := witt_span_bound_adjugate_entry (n := m + 1) h F g hFormBound i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ hDeltaSpec hadj) (hFamilyAt l)
    refine weightedSpanBound_mono4 h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)

end ArithmeticCore.FixedDegree2
