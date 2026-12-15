/- Reading edition
Proves that a nonzero polynomial relation makes an element integral with minimal
polynomial degree at most b+1, then descends an invertible matrix with algebraic entries
to a finite extension of controlled degree.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module
namespace SmoothHypersurfaces2.Vojta

theorem isIntegral_and_minpoly_degree_le {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {b : ℕ} {t : Ω} {a : Fin b → K} (a0 : a ≠ 0) (z : ∑ k, algebraMap K Ω (a k) * t ^ (k : ℕ) = 0) :
    IsIntegral K t ∧ (minpoly K t).natDegree ≤ b + 1 := by
  have n : ∑ k : Fin b, Polynomial.monomial k (a k) ≠ 0 := fun e => a0 (_root_.funext fun k => by
    simpa [Polynomial.coeff_monomial, Fin.val_inj] using congrArg (Polynomial.coeff · k) e)
  have e : Polynomial.aeval t (∑ k : Fin b, Polynomial.monomial k (a k)) = 0 := by simpa [Polynomial.aeval_monomial] using z
  exact ⟨IsAlgebraic.isIntegral ⟨_, n, e⟩, (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K t n e)).trans
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => (Polynomial.natDegree_monomial_le _).trans (by omega))⟩

theorem exists_finite_ext_of_algebraic_entries {K Ω : Type} [Field K] [Field Ω] (φ : K →+* Ω) {b n : ℕ} {g g' : Matrix (Fin n) (Fin n) Ω} (gg : g * g' = 1)
    (h : ∀ i j, ∃ a : Fin b → K, a ≠ 0 ∧ ∑ k, φ (a k) * g i j ^ (k : ℕ) = 0) : ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (ψ : L →+* Ω) (u : GL (Fin n) L),
      FiniteDimensional K L ∧ Module.finrank K L ≤ (b + 1) ^ (n * n) ∧ ψ.comp (algebraMap K L) = φ ∧ u.val.map ψ = g := by
  classical
  let _ := φ.toAlgebra
  have a : ∀ s : Finset (Fin n × Fin n), ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ Module.finrank K L ≤ (b + 1) ^ s.card ∧ ∀ q ∈ s, g q.1 q.2 ∈ L := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
    | insert q s m ih =>
      obtain ⟨L, f, l, hL⟩ := ih
      obtain ⟨a, a0, z⟩ := h q.1 q.2
      obtain ⟨i, d⟩ := isIntegral_and_minpoly_degree_le (Ω := Ω) a0 z
      have := IntermediateField.adjoin.finiteDimensional i
      refine ⟨L ⊔ IntermediateField.adjoin K {g q.1 q.2}, inferInstance, (IntermediateField.finrank_sup_le _ _).trans ?_, fun q' m' => ?_⟩
      · rw [Finset.card_insert_of_notMem m, pow_succ, IntermediateField.adjoin.finrank i]
        exact Nat.mul_le_mul l d
      · rcases Finset.mem_insert.1 m' with rfl | m'
        exacts [le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self K _), le_sup_left (a := L) (hL _ m')]
  obtain ⟨L, f, l, hL⟩ := a Finset.univ
  let v : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => ⟨g i j, hL (i, j) (Finset.mem_univ _)⟩
  have d : v.det ≠ 0 := fun z => by
    have e : algebraMap L Ω v.det = g.det := (algebraMap L Ω).map_det v
    have := congrArg Matrix.det gg
    rw [Matrix.det_mul, ← e, z, map_zero, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  exact ⟨L, inferInstance, inferInstance, algebraMap L Ω, Matrix.GeneralLinearGroup.mkOfDetNeZero v d, f, by simpa using l, rfl, rfl⟩

theorem exists_extension_with_small_height_form : ArithmeticComputability2 → HeightScaleEstimates → SubstitutionLaws → SizeHeightComparison → HeightTransfer2 → JacobianEncodingProperties → ComputableFormRepresentationBound → JacobianParameterHeightBound → EffectiveEliminationBounds → IntegralJacobianEncoding → AnnihilatedElementSizeBound → FormSizeBoundOverExtension := by
  rintro replaceActivityBit shiftedVertexProduct hbStep sh atomEval coordGrading isFormula_set_eq ⟨E, pE, finiteness_branch_of_auxiliary_results, h3, hFinalCond⟩ ⟨c1, h1, H1⟩ hMem01 ⟨slotLabels, h4, KernelTestPolynomials⟩
  obtain ⟨c2, h2, H2⟩ := isFormula_set_eq E pE
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((replaceActivityBit _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((replaceActivityBit _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have modelInst : Computable fun σ => c2 (σ + c1 σ) := h2.comp (ad i0 h1)
  have totalWidth : Computable fun σ => (c2 (σ + c1 σ) + 1) ^ (σ * σ) := ((replaceActivityBit _ _).2 (ad modelInst (cs 1)) (mu i0 i0)).2.2.1
  have mono : ∀ {L : Type} [Field L] {x : L} {H H' : ℝ}, H ≤ H' → Size2 H x → Size2 H' x := fun l h =>
    ⟨h.1.imp fun _ q => ⟨q.1, q.2.1.trans l, q.2.2⟩, fun i => (h.2 i).trans l⟩
  refine ⟨fun σ => slotLabels (c2 (σ + c1 σ)) * ((c2 (σ + c1 σ) + 1) ^ (σ * σ) + 1) + ((finiteness_branch_of_auxiliary_results (c2 (σ + c1 σ)) + 1) * (1 + 1) + (σ + 0 + 1) + 1) + 1 + (c2 (σ + c1 σ) + 1) ^ (σ * σ),
    ad (ad (ad (mu (h4.comp modelInst) (ad totalWidth (cs 1))) (ad (ad (mu (ad (h3.comp modelInst) (cs 1)) (cs (1 + 1))) (ad (ad i0 (cs 0)) (cs 1))) (cs 1))) (cs 1)) totalWidth, ?_⟩
  intro σ n hn d hd d3 K _ _ N F hPos13 hF good
  beta_reduce
  obtain ⟨e, hCancel3, -, hEq8, -⟩ := H1 σ n hn d hd (by omega)
  obtain ⟨y, rfl, ny, hYAux5⟩ := hMem01 n d N e K F (by omega) hPos13 (fun l i j => (hEq8 l i j).totalDegree_le.trans (Nat.sub_le _ _)) hF good
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨f1, f2, -⟩ := ((coordGrading n d e.N K).1 y).2.2 ℂ φ
  obtain ⟨b, hBoundA, p, pb, τ', toPoint2, g, g', gg, algebraic_coord, ac⟩ := H2 (σ + c1 σ) n (by omega) d (by omega) e.N (by omega) (φ ∘ y) d3 (f2 ny)
  generalize c2 (σ + c1 σ) = B at hBoundA ⊢
  obtain ⟨τ, rfl, hTauSpec⟩ := ((atomEval _ K ℂ φ (E b) b p y).2 τ').1 toPoint2
  have ht := hFinalCond B b p (N * d) _ K y τ hBoundA pb (Nat.mul_pos hPos13 (by omega)) hTauSpec hYAux5
  obtain ⟨L, _, _, ψ, u, fd, dl, rfl, rfl⟩ := exists_finite_ext_of_algebraic_entries φ gg fun i j => by
    obtain ⟨a, a0, v, z⟩ := algebraic_coord i j
    choose P _ hP using v
    have q : ∀ k, φ (aeval y (P k)) = a k := fun k => (comp_aeval_apply y φ.toIntAlgHom (P k)).trans (hP k)
    exact ⟨fun k => aeval y (P k), fun o => a0 (_root_.funext fun k => (q k).symm.trans ((congrArg φ (congrFun o k)).trans (map_zero φ))), by simpa only [q] using z⟩
  have := NumberField.of_module_finite K L
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hNPos4 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hPos13
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (by omega)
  have H0 : (1 : ℝ) ≤ N * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le hNPos4 D1
  have el : 1 + Real.log (N * d : ℕ) + Real.log |(discr K : ℝ)| = 1 + Real.log (d * (N * |(discr K : ℝ)|)) := by
    rw [Nat.cast_mul, add_assoc, ← Real.log_mul (by positivity) (by positivity), mul_right_comm, mul_comm]
  rw [el] at ht
  have rhoLinear : finrank ℚ L ≤ (B + 1) ^ (σ * σ) * finrank ℚ K := by
    rw [← finrank_mul_finrank ℚ K L, mul_comm]
    exact Nat.mul_le_mul_right _ (dl.trans ((Nat.pow_le_pow_left (Nat.succ_le_succ hBoundA) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul hn hn))))
  generalize (B + 1) ^ (σ * σ) = k at rhoLinear ⊢
  generalize (N : ℝ) * |(discr K : ℝ)| = H at H0 ht ⊢
  have s1 : d * H ≤ rowSchedule (σ + 0 + 1) (finrank ℚ K) H := by
    have a := (shiftedVertexProduct 0 0 _ 0 σ H H r1 H0).2.1
    exact (mul_le_mul ((Nat.cast_le.2 hd).trans a) (shiftedVertexProduct 0 0 _ 0 0 H H r1 H0).1 (by linarith) ((Nat.cast_nonneg σ).trans a)).trans (shiftedVertexProduct σ 0 _ 0 0 H H r1 H0).2.2.2.1
  have hHAux7 := one_le_mul_of_one_le_of_one_le d1 H0
  have s2 : ∀ a, Size2 (rowSchedule ((finiteness_branch_of_auxiliary_results B + 1) * (1 + 1) + (σ + 0 + 1) + 1) (finrank ℚ K) H) ((algebraMap K L ∘ τ) a) := fun a => ((sh K (τ a)).2.2 L _).1.2
    (mono ((Real.exp_le_exp.2 (ht a)).trans ((shiftedVertexProduct (finiteness_branch_of_auxiliary_results B) 0 _ 0 0 _ H r1 hHAux7).2.2.2.2.2.2.2.1.trans (((shiftedVertexProduct (finiteness_branch_of_auxiliary_results B + 1) _ _ _ 0 _ _ r1 hHAux7).2.2.1 le_rfl le_rfl s1).trans
      ((shiftedVertexProduct (finiteness_branch_of_auxiliary_results B + 1) (σ + 0 + 1) _ _ 1 H H r1 H0).2.2.2.2.2.2.1 (one_mul _).ge).1))) (sh K (τ a)).1)
  refine ⟨L, inferInstance, inferInstance, inferInstance, u, rhoLinear.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), fun α => ?_⟩
  refine mono (((shiftedVertexProduct (slotLabels B) _ _ _ k H H r1 H0).2.2.2.2.2.2.1 rhoLinear).1.trans ((shiftedVertexProduct _ _ _ _ 0 H H r1 H0).2.2.1 (Nat.le_add_right _ _) le_rfl le_rfl))
    (KernelTestPolynomials B b hBoundA p (pb.trans hBoundA) L _ _ _ (H0.trans (shiftedVertexProduct _ 0 _ 0 0 H H r1 H0).1) s2 (((atomEval _ L ℂ ψ 0 b 0 (algebraMap K L ∘ τ)).1 _).1 ?_))
  have q := ac α
  rw [f1, ← map_map, ← ((hbStep n L _).2.2.2.2.2.1 ℂ ψ).1, coeff_map] at q
  exact q

end SmoothHypersurfaces2.Vojta
