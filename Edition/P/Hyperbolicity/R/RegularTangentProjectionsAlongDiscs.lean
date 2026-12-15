/- Reading edition
Constructs regular matrix projections onto cone tangent spaces along discs and combines
them with dual coordinate identities to obtain linearly independent tangent vectors.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.F.FiniteEnergyDiscMaps
import P.Hyperbolicity.P.PolynomialTangentMapsFromMinors

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace ArithmeticCore.Hyperbolic2

open FiniteEnergyDisc PolynomialTangentMaps

variable {N n : ℕ}

private lemma tangent_add (C : Cone N n) {y V W : ComplexVec N} (hV : C.IsTangent2 y V) (hW : C.IsTangent2 y W) :
    C.IsTangent2 y (V + W) := fun j => by rw [dotProduct_add, hV j, hW j, add_zero]

private lemma tangent_smul (C : Cone N n) {y V : ComplexVec N} (c : ℂ) (hV : C.IsTangent2 y V) :
    C.IsTangent2 y (c • V) := fun j => by rw [dotProduct_smul, hV j, smul_zero]

private lemma tangent_sub (C : Cone N n) {y V W : ComplexVec N} (hV : C.IsTangent2 y V) (hW : C.IsTangent2 y W) :
    C.IsTangent2 y (V - W) := fun j => by rw [dotProduct_sub, hV j, hW j, sub_zero]

private lemma tangent_finset_sum_smul (C : Cone N n) {y : ComplexVec N} {ι : Type} (s : Finset ι) (c : ι → ℂ)
    (V : ι → ComplexVec N) (hV : ∀ i, C.IsTangent2 y (V i)) : C.IsTangent2 y (∑ i ∈ s, c i • V i) :=
  Finset.sum_induction _ (C.IsTangent2 y) (fun _ _ => tangent_add C) (fun j => by simp)
    fun i _ => tangent_smul C (c i) (hV i)

private lemma matrix_eq_of_mul_vec_eq3 {A B : Matrix (Fin N) (Fin N) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma linear_independent_of_dual_pairing2 {m : ℕ} {F L : Fin m → ComplexVec N}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma disk_regular_mul_vec {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → ComplexVec N} (hM : IsAdmissibleFunction M) (hWitness : IsAdmissibleFunction v) :
    IsAdmissibleFunction (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine disk_regular_pi fun k => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact finset_sum9 _ fun l _ => disk_regular_mul (disk_regular_apply (disk_regular_apply hM k) l) (disk_regular_apply hWitness l)

private lemma disk_regular_vec_mul {M : ℂ → Fin N → Fin N → ℂ} {v : ℂ → ComplexVec N} (hM : IsAdmissibleFunction M) (hWitness : IsAdmissibleFunction v) :
    IsAdmissibleFunction (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine disk_regular_pi fun k => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact finset_sum9 _ fun l _ => disk_regular_mul (disk_regular_apply hWitness l) (disk_regular_apply (disk_regular_apply hM l) k)

private lemma disk_regular_matrix_mul {M M' : ℂ → Fin N → Fin N → ℂ} (hM : IsAdmissibleFunction M) (hM' : IsAdmissibleFunction M') :
    IsAdmissibleFunction (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine disk_regular_pi fun k => disk_regular_pi fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact finset_sum9 _ fun j _ => disk_regular_mul (disk_regular_apply (disk_regular_apply hM k) j) (disk_regular_apply (disk_regular_apply hM' j) l)

private lemma exists_disc_regular_tangent_projection (hMaxPrinciple2 : DiscBezoutIdentity) (C : Cone N n) {X : ℂ → ComplexVec N}
    (hX : IsAdmissibleFunction X) (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2) :
    ∃ R : ℂ → Fin N → Fin N → ℂ, IsAdmissibleFunction R ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      (∀ V, C.IsTangent2 (X z) (Matrix.of (R z) *ᵥ V)) ∧
      ∀ V, C.IsTangent2 (X z) V → Matrix.of (R z) *ᵥ V = V := by
  obtain ⟨ι, _, m, Q, hQ⟩ := exists_polynomial_tangent_maps C
  obtain ⟨g, hg, hg1⟩ := hMaxPrinciple2 ι (fun z i => MvPolynomial.eval (X z) (m i))
    (disk_regular_pi fun i => disk_regular_mv_polynomial_eval hX (m i)) (by
      intro z hz h
      obtain ⟨i, hi⟩ := (hQ _ (hXC z hz)).1
      exact hi (congrFun h i))
  refine ⟨fun z k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l), ?_, ?_⟩
  · exact disk_regular_pi fun k => disk_regular_pi fun l =>
      finset_sum9 _ fun i _ => disk_regular_mul (disk_regular_apply hg i) (disk_regular_mv_polynomial_eval hX _)
  intro z hz
  have key : ∀ V, Matrix.of (fun k l => ∑ i, g z i * MvPolynomial.eval (X z) (Q i k l)) *ᵥ V =
      ∑ i, g z i • (Matrix.of (fun k l => MvPolynomial.eval (X z) (Q i k l)) *ᵥ V) := by
    intro V
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨-, hT, hF⟩ := hQ _ (hXC z hz)
  refine ⟨fun V => ?_, fun V hV => ?_⟩
  · rw [key]
    exact tangent_finset_sum_smul C _ _ _ fun i => hT i V
  · rw [key]
    simp_rw [hF _ V hV, smul_smul, ← Finset.sum_smul]
    have h1 := hg1 z hz
    simp only [dotProduct] at h1
    rw [h1, one_smul]

theorem disc_tangent_frame_step : DiscFrameExistenceStep := by
  intro hReg hMaxPrinciple2 hExt N n C X hX hXC
  obtain ⟨R, hR, hRT⟩ := exists_disc_regular_tangent_projection hMaxPrinciple2 C hX hXC
  obtain ⟨a, ha, haProp⟩ := hMaxPrinciple2 (Fin N) X hX fun z hz => (hXC z hz).1
  have hXCone : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsTangent2 (X z) (X z) := by
    intro z hz
    obtain ⟨V, hV⟩ := ((hReg N n C).2.2 (X z) (hXC z hz)).2.1
    simpa using hV.2.1 0
  set P : ℂ → Fin N → Fin N → ℂ := fun z k l => R z k l - X z k * ∑ j, a z j * R z j l with hPEq
  have hPFormula : ∀ z V, Matrix.of (P z) *ᵥ V = Matrix.of (R z) *ᵥ V - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ V)) • X z := by
    intro z V
    ext k
    simp only [hPEq, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hPCone : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, C.IsTangent2 (X z) (Matrix.of (P z) *ᵥ V) := fun z hz V => by
    rw [hPFormula]; exact tangent_sub C ((hRT z hz).1 V) (tangent_smul C _ (hXCone z hz))
  have hAPZero : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V, a z ⬝ᵥ (Matrix.of (P z) *ᵥ V) = 0 := fun z hz V => by
    rw [hPFormula, dotProduct_sub, dotProduct_smul, haProp z hz, smul_eq_mul, mul_one, sub_self]
  have hPXZero : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ X z = 0 := fun z hz => by
    rw [hPFormula, (hRT z hz).2 _ (hXCone z hz), haProp z hz, one_smul, sub_self]
  have hPIdem : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ V,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ V) = Matrix.of (P z) *ᵥ V := fun z hz V => by
    rw [hPFormula (z := z) (V := Matrix.of (P z) *ᵥ V), (hRT z hz).2 _ (hPCone z hz V), hAPZero z hz V, zero_smul, sub_zero]
  have hPCont : IsAdmissibleFunction P := disk_regular_pi fun k => disk_regular_pi fun l => sub5 (disk_regular_apply (disk_regular_apply hR k) l)
    (disk_regular_mul (disk_regular_apply hX k) (finset_sum9 _ fun j _ => disk_regular_mul (disk_regular_apply ha j)
      (disk_regular_apply (disk_regular_apply hR j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := hExt N P hPCont fun z hz =>
    matrix_eq_of_mul_vec_eq3 fun V => by rw [← Matrix.mulVec_mulVec, hPIdem z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨V, hV⟩ := ((hReg N n C).2.2 (X 0) (hXC 0 h0)).2.1
  obtain ⟨ℓ, hℓ⟩ := exists_dual_dot_family _ hV.2.2
  set f : Fin n → ComplexVec N := fun j => Matrix.of (P 0) *ᵥ V j with hF4
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => hPIdem 0 h0 (V j)
  have hDual2 : ∀ j k, ℓ j.succ ⬝ᵥ f k = if j = k then 1 else 0 := by
    intro j k
    have hXV : C.IsTangent2 (X 0) (V k) := by simpa using hV.2.1 k.succ
    have e1 := hℓ j.succ k.succ
    have e0 := hℓ j.succ 0
    simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_inj, Fin.succ_ne_zero, ite_false] at e1 e0
    rw [hF4]
    simp only
    rw [hPFormula, (hRT 0 h0).2 _ hXV, dotProduct_sub, dotProduct_smul, e0, e1, smul_zero, sub_zero]
  set B : ℂ → Fin n → ComplexVec N := fun z j => Matrix.of (U z) *ᵥ f j with hBDef
  set L : ℂ → Fin (n + 1) → ComplexVec N := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j.succ ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with hLDef
  have hBTau : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [hBDef]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have hBasis : ∀ z ∈ closedBall (0 : ℂ) 1, C.IsFrame2 (X z) (Fin.cons (X z) (B z)) ∧
      ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → ComplexVec N) b = if a = b then 1 else 0 := by
    intro z hz
    have hBCone : ∀ j, C.IsTangent2 (X z) (B z j) := fun j => by rw [hBTau z hz j]; exact hPCone z hz _
    have hLDual : ∀ a b, L z a ⬝ᵥ (Fin.cons (X z) (B z) : Fin (n + 1) → ComplexVec N) b = if a = b then 1 else 0 := by
      intro b c
      refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) c
      · simp only [hLDef, Fin.cons_zero, ite_true]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (hXCone z hz), haProp z hz]
      · simp only [hLDef, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
        rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (hBCone k), hBTau z hz k, hAPZero z hz]
      · simp only [hLDef, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hPXZero z hz, Matrix.mulVec_zero, dotProduct_zero]
      · simp only [hLDef, Fin.cons_succ, Fin.succ_inj]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← hBTau z hz k, hBDef]
        simp only
        rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, hDual2]
    refine ⟨⟨hXC z hz, fun b => ?_, linear_independent_of_dual_pairing2 hLDual⟩, hLDual⟩
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa using hXCone z hz
    · simpa using hBCone j
  have hBNonvanishing : IsAdmissibleFunction B := disk_regular_pi fun j => disk_regular_mul_vec hU (disk_regular_const2 (f j))
  have hSumNonvanishing : IsAdmissibleFunction L := by
    refine disk_regular_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [hLDef] using disk_regular_vec_mul hR ha
    · have h := disk_regular_vec_mul (disk_regular_matrix_mul hW hPCont) (disk_regular_const2 (E := ComplexVec N) (ℓ j.succ))
      simp only [hLDef, Fin.cons_succ]
      exact h
  obtain ⟨T1, hT1⟩ := exists_uniform_bound_rescaled hX
  obtain ⟨t2Bound, hT2⟩ := exists_uniform_bound_rescaled hBNonvanishing
  obtain ⟨t3Bound, hT3Cube⟩ := exists_uniform_bound_rescaled hSumNonvanishing
  refine ⟨max (max T1 t2Bound) t3Bound, fun r hr => ⟨fun z => B (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have hZEstimate : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact hBasis _ hZEstimate
  · exact disk_bound_mono2 (hT1 r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact disk_bound_mono2 (hT2 r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact disk_bound_mono2 (hT3Cube r hr) (le_max_right _ _)

end ArithmeticCore.Hyperbolic2
