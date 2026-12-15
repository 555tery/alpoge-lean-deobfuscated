/- Reading edition
Shows that evaluated values span a space of dimension n + 1 containing the nonzero Euler
vector and constructs right inverses along discs.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.F.FiniteEnergyDiscMaps
import P.Hyperbolicity.P.PolynomialTangentMapsFromMinors
import P.Hyperbolicity.A.AugmentedMinorCofactorIdentity
import P.Hyperbolicity.F.FiniteSpanMinorsAndKernelFrames

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex Matrix

namespace ArithmeticCore.Hyperbolic2.Log2

open ArithmeticCore.Hyperbolic2 ArithmeticCore.Hyperbolic2.FiniteEnergyDisc ArithmeticCore.Hyperbolic2.PolynomialTangentMaps AugmentedMinorCofactorIdentity FiniteSpanMinorsAndKernelFrames

variable {N n : ℕ}

private lemma eval_combination_mem_value_span (C : Pair N n) (y : ComplexVec N) (c : ComplexVec C.R) :
    evalFieldCombination C.value y c ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) :=
  (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨c, by ext l; simp [evalFieldCombination]⟩

private lemma euler_mem_value_span (C : Pair N n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    (fun a => MvPolynomial.eval y (C.euler a)) ∈
      Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l)) := by
  obtain ⟨c, -, hc⟩ := (C.fibre y hy).2.2.2.1
  rw [← hc]
  exact eval_combination_mem_value_span C y c

private lemma euler_ne_zero (C : Pair N n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    (fun a => MvPolynomial.eval y (C.euler a)) ≠ 0 := by
  intro h0
  obtain ⟨c, hf, hc⟩ := (C.fibre y hy).2.2.2.1
  have := (C.fibre y hy).2.2.1 c (hc.trans h0)
  exact hy.1 (hf.symm.trans this)

private lemma disc_regular_finset_prod {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, IsAdmissibleFunction (f i)) :
    IsAdmissibleFunction (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using disk_regular_const2 (1 : ℂ)
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact disk_regular_mul (hf i (Finset.mem_insert_self i s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma disc_regular_det {m : ℕ} {M : ℂ → Matrix (Fin m) (Fin m) ℂ} (hM : ∀ i j, IsAdmissibleFunction fun z => M z i j) :
    IsAdmissibleFunction fun z => (M z).det := by
  simp only [Matrix.det_apply']
  exact finset_sum9 _ fun σ _ => disk_regular_mul (disk_regular_const2 _) (disc_regular_finset_prod _ fun i _ => hM _ _)

private lemma finrank_value_span (C : Pair N n) {y : ComplexVec N} (hy : y ∈ C.periodPoints2) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (C.value i l))) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma eval_value_combination_eq_sum_smul (C : Pair N n) (y : ComplexVec N) (c : ComplexVec C.R) :
    evalFieldCombination C.value y c = ∑ i, c i • fun l => MvPolynomial.eval y (C.value i l) := by
  ext l; simp [evalFieldCombination]

private lemma exists_disc_value_right_inverse (hTransversal2 : DiscBezoutIdentity) (C : Pair N n) {X : ℂ → ComplexVec N} (hX : IsAdmissibleFunction X)
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2) :
    ∃ S : ℂ → Fin C.R → Fin C.P → ℂ, IsAdmissibleFunction S ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      ∀ w ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)),
        evalFieldCombination C.value (X z) (Matrix.of (S z) *ᵥ w) = w := by
  classical
  set V : ℂ → Fin C.R → ComplexVec C.P := fun z i l => MvPolynomial.eval (X z) (C.value i l) with hVDef
  have hV6 : ∀ i l, IsAdmissibleFunction fun z => V z i l := fun i l => disk_regular_mv_polynomial_eval hX _
  set rowSchedule : (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ → Fin (n + 1) → ComplexVec C.P → ℂ :=
    fun p z a w => (augmentedMinorMatrix3 (fun a' => V z (p.1 (a.succAbove a'))) p.2 w).det with hBounded3
  have hRowNonvanishing : ∀ p a w, IsAdmissibleFunction fun z => rowSchedule p z a w := by
    intro p a w
    refine disc_regular_det fun i j => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [augmentedMinorMatrix3] using disk_regular_const2 (w (p.2 j))
    · simpa [augmentedMinorMatrix3] using hV6 (p.1 (a.succAbove i)) (p.2 j)
  set m : ℂ → (Fin (n + 1) → Fin C.R) × (Fin (n + 1) → Fin C.P) → ℂ :=
    fun z p => (Matrix.of fun a b => V z (p.1 a) (p.2 b)).det with hm
  have hmt : IsAdmissibleFunction m := disk_regular_pi fun p => disc_regular_det fun a b => hV6 _ _
  obtain ⟨g, hg, hg1⟩ := hTransversal2 _ m hmt fun z hz h => by
    obtain ⟨p, hp⟩ := exists_nonzero_minor_of_span_finrank (V z) (finrank_value_span C (hXC z hz))
    exact hp (congrFun h p)
  refine ⟨fun z i k => ∑ p, g z p * ∑ a : Fin (n + 1), (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) *
    rowSchedule p z a (Pi.single k 1), ?_, ?_⟩
  · exact disk_regular_pi fun i => disk_regular_pi fun k => finset_sum9 _ fun p _ => disk_regular_mul (disk_regular_apply hg p)
      (finset_sum9 _ fun a _ => disk_regular_mul (disk_regular_const2 _) (hRowNonvanishing p a _))
  intro z hz w hw
  obtain ⟨s, hs⟩ := exists_spanning_family_of_finrank _ (finrank_value_span C (hXC z hz))
  have key : ∀ p, m z p • w = ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * rowSchedule p z a w) • V z (p.1 a) := fun p =>
    minor_smul_eq_sum_cofactors (fun a => V z (p.1 a)) p.2 s w
      (fun a => hs ▸ Submodule.subset_span ⟨p.1 a, rfl⟩) (hs ▸ hw)
  have hLin2 : ∀ p a, rowSchedule p z a w = ∑ k, w k * rowSchedule p z a (Pi.single k 1) := fun p a => by
    simp only [hBounded3]
    rw [augmented_det_eq_dot_cofactors]
    rfl
  have hS : evalFieldCombination C.value (X z) (Matrix.of (fun i k => ∑ p, g z p * ∑ a : Fin (n + 1),
      (if p.1 a = i then (-1 : ℂ) ^ (a : ℕ) else 0) * rowSchedule p z a (Pi.single k 1)) *ᵥ w) =
      ∑ p, g z p • ∑ a : Fin (n + 1), ((-1) ^ (a : ℕ) * rowSchedule p z a w) • V z (p.1 a) := by
    rw [eval_value_combination_eq_sum_smul]
    ext l
    simp only [hLin2, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
    conv_lhs => rw [Finset.sum_comm]; arg 2; ext k; rw [Finset.sum_comm]; arg 2; ext p; rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [hVDef]
    ring
  rw [hS]
  simp_rw [← key, smul_smul, ← Finset.sum_smul]
  have := hg1 z hz
  simp only [dotProduct] at this
  rw [this, one_smul]

private lemma linear_independent_of_dual_pairing3 {m P : ℕ} {F L : Fin m → ComplexVec P}
    (h : ∀ a b, L a ⬝ᵥ F b = if a = b then 1 else 0) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have := congrArg (fun v => L i ⬝ᵥ v) hg
  simpa [dotProduct_sum, dotProduct_smul, h] using this

private lemma matrix_eq_of_mulVec_eq {P : ℕ} {A B : Matrix (Fin P) (Fin P) ℂ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

private lemma disc_regular_mulVec {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → ComplexVec k} (hM : IsAdmissibleFunction M)
    (hWitness : IsAdmissibleFunction v) : IsAdmissibleFunction (fun z => Matrix.of (M z) *ᵥ v z) := by
  refine disk_regular_pi fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact finset_sum9 _ fun l _ => disk_regular_mul (disk_regular_apply (disk_regular_apply hM i) l) (disk_regular_apply hWitness l)

private lemma disc_regular_vecMul {m k : ℕ} {M : ℂ → Fin m → Fin k → ℂ} {v : ℂ → ComplexVec m} (hM : IsAdmissibleFunction M)
    (hWitness : IsAdmissibleFunction v) : IsAdmissibleFunction (fun z => v z ᵥ* Matrix.of (M z)) := by
  refine disk_regular_pi fun i => ?_
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  exact finset_sum9 _ fun l _ => disk_regular_mul (disk_regular_apply hWitness l) (disk_regular_apply (disk_regular_apply hM l) i)

private lemma disc_regular_matrix_mul {P : ℕ} {M M' : ℂ → Fin P → Fin P → ℂ} (hM : IsAdmissibleFunction M) (hM' : IsAdmissibleFunction M') :
    IsAdmissibleFunction (fun z k l => (Matrix.of (M z) * Matrix.of (M' z)) k l) := by
  refine disk_regular_pi fun k => disk_regular_pi fun l => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact finset_sum9 _ fun j _ => disk_regular_mul (disk_regular_apply (disk_regular_apply hM k) j) (disk_regular_apply (disk_regular_apply hM' j) l)

theorem disc_value_frame_step : DiscValueFrameStep := by
  intro hTransversal2 hBase33 N n C X hX hXC
  set liftedPartial : ℂ → Submodule ℂ (ComplexVec C.P) := fun z =>
    Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (X z) (C.value i l)) with hCast2
  obtain ⟨S, hS, hSLe7⟩ := exists_disc_value_right_inverse hTransversal2 C hX hXC
  set e : ℂ → ComplexVec C.P := fun z l => MvPolynomial.eval (X z) (C.euler l) with heDef
  have he : IsAdmissibleFunction e := disk_regular_pi fun l => disk_regular_mv_polynomial_eval hX _
  have heAux5 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ liftedPartial z := fun z hz => euler_mem_value_span C (hXC z hz)
  obtain ⟨a, ha, hA7⟩ := hTransversal2 (Fin C.P) e he fun z hz => euler_ne_zero C (hXC z hz)
  set R : ℂ → Fin C.P → Fin C.P → ℂ := fun z l k => ∑ i, MvPolynomial.eval (X z) (C.value i l) * S z i k
    with hRDef
  have hR2 : ∀ z w, Matrix.of (R z) *ᵥ w = evalFieldCombination C.value (X z) (Matrix.of (S z) *ᵥ w) := by
    intro z w
    ext l
    simp only [hRDef, evalFieldCombination, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hRNonvanishing : IsAdmissibleFunction R := disk_regular_pi fun l => disk_regular_pi fun k =>
    finset_sum9 _ fun i _ => disk_regular_mul (disk_regular_mv_polynomial_eval hX _) (disk_regular_apply (disk_regular_apply hS i) k)
  have hRT : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ w, Matrix.of (R z) *ᵥ w ∈ liftedPartial z) ∧
      ∀ w ∈ liftedPartial z, Matrix.of (R z) *ᵥ w = w := fun z hz =>
    ⟨fun w => by rw [hR2]; exact eval_combination_mem_value_span C _ _, fun w hw => by rw [hR2]; exact hSLe7 z hz w hw⟩
  set P : ℂ → Fin C.P → Fin C.P → ℂ := fun z k l => R z k l - e z k * ∑ j, a z j * R z j l with hPEq
  have hPApply : ∀ z w, Matrix.of (P z) *ᵥ w = Matrix.of (R z) *ᵥ w - (a z ⬝ᵥ (Matrix.of (R z) *ᵥ w)) • e z := by
    intro z w
    ext k
    simp only [hPEq, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun x y => _)]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hPLe : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, Matrix.of (P z) *ᵥ w ∈ liftedPartial z := fun z hz w => by
    rw [hPApply]; exact Submodule.sub_mem _ ((hRT z hz).1 w) (Submodule.smul_mem _ _ (heAux5 z hz))
  have haAux4 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w, a z ⬝ᵥ (Matrix.of (P z) *ᵥ w) = 0 := fun z hz w => by
    rw [hPApply, dotProduct_sub, dotProduct_smul, hA7 z hz, smul_eq_mul, mul_one, sub_self]
  have hPe : ∀ z ∈ closedBall (0 : ℂ) 1, Matrix.of (P z) *ᵥ e z = 0 := fun z hz => by
    rw [hPApply, (hRT z hz).2 _ (heAux5 z hz), hA7 z hz, one_smul, sub_self]
  have hP4 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w,
      Matrix.of (P z) *ᵥ (Matrix.of (P z) *ᵥ w) = Matrix.of (P z) *ᵥ w := fun z hz w => by
    rw [hPApply (z := z) (w := Matrix.of (P z) *ᵥ w), (hRT z hz).2 _ (hPLe z hz w), haAux4 z hz w, zero_smul, sub_zero]
  have hPNonvanishing : IsAdmissibleFunction P := disk_regular_pi fun k => disk_regular_pi fun l => sub5 (disk_regular_apply (disk_regular_apply hRNonvanishing k) l)
    (disk_regular_mul (disk_regular_apply he k) (finset_sum9 _ fun j _ => disk_regular_mul (disk_regular_apply ha j)
      (disk_regular_apply (disk_regular_apply hRNonvanishing j) l)))
  obtain ⟨U, W, hU, hW, hUW⟩ := hBase33 C.P P hPNonvanishing fun z hz =>
    matrix_eq_of_mulVec_eq fun w => by rw [← Matrix.mulVec_mulVec, hP4 z hz]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  obtain ⟨f, hfIndependent, hResult3⟩ := exists_independent_kernel_family (liftedPartial 0) (finrank_value_span C (hXC 0 h0)) (a 0) (e 0)
    (heAux5 0 h0) (hA7 0 h0)
  obtain ⟨ℓ, hℓ⟩ := exists_dual_dot_family f hfIndependent
  have hPf : ∀ j, Matrix.of (P 0) *ᵥ f j = f j := fun j => by
    rw [hPApply, (hRT 0 h0).2 _ (hResult3 j).1, (hResult3 j).2, zero_smul, sub_zero]
  set B : ℂ → Fin n → ComplexVec C.P := fun z j => Matrix.of (U z) *ᵥ f j with hBDef
  set L : ℂ → Fin (n + 1) → ComplexVec C.P := fun z =>
    Fin.cons (a z ᵥ* Matrix.of (R z)) fun j => ℓ j ᵥ* (Matrix.of (W z) * Matrix.of (P z)) with hLDef
  set c : ℂ → Fin n → ComplexVec C.R := fun z j => Matrix.of (S z) *ᵥ B z j with hcEq
  have hBTau : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j = Matrix.of (P z) *ᵥ B z j := fun z hz j => by
    simp only [hBDef]
    calc Matrix.of (U z) *ᵥ f j = Matrix.of (U z) *ᵥ (Matrix.of (P 0) *ᵥ f j) := by rw [hPf]
      _ = (Matrix.of (P z) * Matrix.of (U z)) *ᵥ f j := by rw [Matrix.mulVec_mulVec, (hUW z hz).2]
      _ = Matrix.of (P z) *ᵥ (Matrix.of (U z) *ᵥ f j) := by rw [← Matrix.mulVec_mulVec]
  have hWMem : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, B z j ∈ liftedPartial z := fun z hz j => by
    rw [hBTau z hz j]; exact hPLe z hz _
  have hSetEq5 : ∀ z ∈ closedBall (0 : ℂ) 1, C.valueFrame (X z) (c z) = Fin.cons (e z) (B z) := by
    intro z hz
    refine funext fun b => Fin.cases ?_ (fun j => ?_) b
    · rfl
    · simp only [Pair.valueFrame, Fin.cons_succ, hcEq]
      rw [hSLe7 z hz _ (hWMem z hz j)]
  have hDual : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ b d,
      L z b ⬝ᵥ C.valueFrame (X z) (c z) d = if b = d then 1 else 0 := by
    intro z hz b d
    rw [hSetEq5 z hz]
    refine Fin.cases ?_ (fun j => ?_) b <;> refine Fin.cases ?_ (fun k => ?_) d
    · simp only [hLDef, Fin.cons_zero, ite_true]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (heAux5 z hz), hA7 z hz]
    · simp only [hLDef, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero k).symm, ite_false]
      rw [← Matrix.dotProduct_mulVec, (hRT z hz).2 _ (hWMem z hz k), hBTau z hz k, haAux4 z hz]
    · simp only [hLDef, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero j, ite_false]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hPe z hz, Matrix.mulVec_zero, dotProduct_zero]
    · simp only [hLDef, Fin.cons_succ, Fin.succ_inj]
      rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← hBTau z hz k, hBDef]
      simp only
      rw [Matrix.mulVec_mulVec, (hUW z hz).1, Matrix.one_mulVec, hℓ]
  have hBNonvanishing : IsAdmissibleFunction B := disk_regular_pi fun j => disc_regular_mulVec hU (disk_regular_const2 (f j))
  have hcNonvanishing : IsAdmissibleFunction c := disk_regular_pi fun j => disc_regular_mulVec hS (disk_regular_apply hBNonvanishing j)
  have hSumNonvanishing : IsAdmissibleFunction L := by
    refine disk_regular_pi fun b => ?_
    refine Fin.cases ?_ (fun j => ?_) b
    · simpa [hLDef] using disc_regular_vecMul hRNonvanishing ha
    · have h := disc_regular_vecMul (disc_regular_matrix_mul hW hPNonvanishing) (disk_regular_const2 (E := ComplexVec C.P) (ℓ j))
      simp only [hLDef, Fin.cons_succ]
      exact h
  obtain ⟨T1, hT1⟩ := exists_uniform_bound_rescaled hX
  obtain ⟨hMulLe17, hUpperBound⟩ := exists_uniform_bound_rescaled hcNonvanishing
  obtain ⟨hBetaLe5, hTCube⟩ := exists_uniform_bound_rescaled hSumNonvanishing
  refine ⟨max (max T1 hMulLe17) hBetaLe5, fun r hr => ⟨fun z => c (r * z), fun z => L (r * z), ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    have hZEstimate : ((r : ℂ) * z) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      have h1 := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z, hr.1, hr.2]
    exact ⟨hXC _ hZEstimate, hDual _ hZEstimate⟩
  · exact disk_bound_mono2 (hT1 r hr) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact disk_bound_mono2 (hUpperBound r hr) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact disk_bound_mono2 (hTCube r hr) (le_max_right _ _)

end ArithmeticCore.Hyperbolic2.Log2
