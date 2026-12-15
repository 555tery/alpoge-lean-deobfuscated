/- Reading edition
Combines local basis coordinates, separation by arithmetic forms and valuation estimates
away from the boundary to establish the required condition on form evaluations.
-/

import P.Hyperbolicity.A.ArithmeticChartData
import P.Hyperbolicity.L.LocalLogarithmicDerivationBasis
import P.Hyperbolicity.E.EvaluationMinorsAndValuationCharts

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n s d : ℕ} {Y₀ Y : ImportedModel k K}
  {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {b₀ : Fin (Y.M + 1) → Fin (Y₀.M + 1)}

theorem coe_ne_zero_of_not_mem_prime {A : Subalgebra k K} {q : PrimeSpectrum A} {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 :=
  fun h => ht (by
    rw [show t = 0 from Subtype.ext h]
    exact q.asIdeal.zero_mem)

theorem log_pairs_zero_eq_span (D : DualLatticeSpanData Y₀ Y g d b₀) :
    fieldsOn Y₀ Y g d b₀ 0 = Submodule.span (Y.chart2 0) (Set.range D.ν) := by
  rw [D.hSpanNu 0]
  simp [Y.x_zero]

theorem forms_zero_eq_span (D : DualLatticeSpanData Y₀ Y g d b₀) :
    dualLatticeAt Y₀ Y g d b₀ 0 = Submodule.span (Y.chart2 0) (Set.range D.ω) := by
  rw [D.hSpanOmega 0]
  simp [Y.x_zero]

theorem exists_local_basis_on_zero_chart [CharZero k] (hS : ProductCompatibility Y₀ Y g d n b₀) :
    ∃ (q : PrimeSpectrum (Y.chart2 0)) (v : Module.Basis (Fin (n + 1)) K (TwistedDerivation k K)),
      (∀ m, ∃ t : Y.chart2 0, t ∉ q.asIdeal ∧ (t : K) • v m ∈ fieldsOn Y₀ Y g d b₀ 0) ∧
      ∀ w ∈ fieldsOn Y₀ Y g d b₀ 0, ∀ m, v.repr w m ∈ Y.localRing2 0 q := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Y.chart2 0)
  obtain ⟨z, a, l, hloc⟩ := hS.nonempty_local_of_prime 0 ⟨M, hM.isPrime⟩ hM
  obtain ⟨-, v, -, -, -, -, hgen, hreg⟩ :=
    exists_local_log_basis hS.trdeg hloc
  exact ⟨_, v, hgen, hreg⟩

theorem exists_derivation_linear_combination [CharZero k] (hS : ProductCompatibility Y₀ Y g d n b₀)
    (D : DualLatticeSpanData Y₀ Y g d b₀) (E : Derivation k K K) :
    ∃ c : Fin D.R → K, ∑ i, c i • D.ν i = (E, 0) := by
  obtain ⟨q, v, hgen, -⟩ := exists_local_basis_on_zero_chart hS
  have htop : Submodule.span K (Set.range D.ν) = ⊤ := by
    rw [eq_top_iff, ← v.span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    obtain ⟨t, ht, htv⟩ := hgen m
    rw [log_pairs_zero_eq_span D] at htv
    have h1 : (t : K) • v m ∈ Submodule.span K (Set.range D.ν) :=
      Submodule.span_le_restrictScalars (Y.chart2 0) K _ htv
    have h2 := Submodule.smul_mem _ (t : K)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (coe_ne_zero_of_not_mem_prime ht), one_smul] at h2
  have hE : ((E, 0) : TwistedDerivation k K) ∈ Submodule.span K (Set.range D.ν) := htop ▸ Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun K).1 hE

theorem eq_zero_of_forms_vanish [CharZero k] (hS : ProductCompatibility Y₀ Y g d n b₀) (D : DualLatticeSpanData Y₀ Y g d b₀)
    (w : TwistedDerivation k K) (hw : ∀ a, D.ω a w = 0) : w = 0 := by
  classical
  obtain ⟨q, v, -, hreg⟩ := exists_local_basis_on_zero_chart hS
  have hden : ∀ i m, ∃ s : Y.chart2 0, s ∉ q.asIdeal ∧ (s : K) * v.repr (D.ν i) m ∈ Y.chart2 0 :=
    fun i m => hreg _ (by rw [log_pairs_zero_eq_span D]; exact Submodule.subset_span ⟨i, rfl⟩) m
  choose σ hσ hMemSpan8 using hden
  have hKer : Submodule.span K (Set.range D.ω) ≤
      LinearMap.ker (Module.Dual.eval K (TwistedDerivation k K) w) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [hw a]
  refine v.ext_elem_iff.2 fun m => ?_
  let S : Y.chart2 0 := ∏ i, σ i m
  have hSBound2 : S ∉ q.asIdeal := by
    intro h
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hσ i m hi
  have hSK : (S : K) = ∏ i, (σ i m : K) := map_prod (Y.chart2 0).val _ _
  have hφ : (S : K) • v.coord m ∈ dualLatticeAt Y₀ Y g d b₀ 0 := by
    change ∀ w' ∈ fieldsOn Y₀ Y g d b₀ 0, ((S : K) • v.coord m) w' ∈ Y.chart2 0
    intro w' hw'
    rw [log_pairs_zero_eq_span D] at hw'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.chart2 0)).1 hw'
    simp only [Subalgebra.smul_def, map_sum, map_smul, LinearMap.smul_apply,
      Module.Basis.coord_apply, smul_eq_mul]
    refine sum_mem fun i _ => ?_
    have hsplit : (S : K) = (σ i m : K) * ∏ i' ∈ Finset.univ.erase i, (σ i' m : K) := by
      rw [hSK]
      exact (Finset.mul_prod_erase _ (fun i' => (σ i' m : K)) (Finset.mem_univ i)).symm
    have : (c i : K) * ((S : K) * v.repr (D.ν i) m) =
        (c i : K) * (∏ i' ∈ Finset.univ.erase i, (σ i' m : K)) *
          ((σ i m : K) * v.repr (D.ν i) m) := by
      rw [hsplit]
      ring
    rw [this]
    exact mul_mem (mul_mem (c i).2 (prod_mem fun i' _ => (σ i' m).2)) (hMemSpan8 i m)
  have hPhi2 : (S : K) • v.coord m ∈ Submodule.span K (Set.range D.ω) :=
    Submodule.span_le_restrictScalars (Y.chart2 0) K _ (by rw [← forms_zero_eq_span D]; exact hφ)
  have h0 := hKer hPhi2
  rw [LinearMap.mem_ker, Module.Dual.eval_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
    smul_eq_mul] at h0
  simpa using (mul_eq_zero.1 h0).resolve_left (coe_ne_zero_of_not_mem_prime hSBound2)

theorem exists_nonzero_form_eval_minor [CharZero k] (hS : ProductCompatibility Y₀ Y g d n b₀) (D : DualLatticeSpanData Y₀ Y g d b₀)
    (E : Fin n → Derivation k K K) (hE : LinearIndependent K E) :
    ∃ α, columnMinor (derivationValueFrame (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E)
      α ≠ 0 := by
  let L : TwistedDerivation k K →ₗ[K] (Fin D.P → K) := LinearMap.pi fun a => D.ω a
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact eq_zero_of_forms_vanish hS D w fun a => congrFun hw a
  have hrows : LinearIndependent K (augmentedDerivations E) := by
    have hFun :
        (fun j => ((E j, 0) : TwistedDerivation k K)) = LinearMap.inl K (Derivation k K K) K ∘ E := by
      funext j
      simp
    unfold augmentedDerivations
    rw [linearIndependent_finCons]
    refine ⟨hFun ▸ hE.map' (LinearMap.inl K (Derivation k K K) K) Submodule.ker_inl, ?_⟩
    intro h
    have hle : Submodule.span K (Set.range fun j => ((E j, 0) : TwistedDerivation k K)) ≤
        LinearMap.range (LinearMap.inl K (Derivation k K K) K) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨E j, rfl⟩
    obtain ⟨y, hy⟩ := hle h
    simpa using congrArg Prod.snd hy
  have hB : derivationValueFrame (fun a => (D.ω a).comp (LinearMap.inl K _ _)) (fun a => D.ω a (0, 1)) E =
      L ∘ augmentedDerivations E := by
    funext i a
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [derivationValueFrame, augmentedDerivations, L]
  rw [hB]
  exact exists_nonzero_minor_of_independent _ (hrows.map' L hL)

theorem parameter_valuation_one_off_boundary {b₁ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)}
    {q : PrimeSpectrum (Y.chart2 b)} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin s}
    {O : ValuationSubring K} (hb : Y₀.chart2 b₁ ≤ Y.chart2 b)
    (hch : ∀ w ∈ Y.chart2 b, w ∈ O) (hLocalMem : ∀ w ∈ Y.localRing2 b q, w ∈ O)
    (hloc : IsLocalParameterSystem Y₀ Y g d b₁ b q z a l) (hoff : OffBoundary2 g d Y₀.x O) (m : Fin n)
    (hm : 0 < a m) : O.valuation (z m) = 1 := by
  have hYNonneg : ∀ i, Y₀.x i / Y₀.x b₁ ∈ O := fun i => hch _ (hb (coord_ratio_mem_chart2 Y₀ b₁ i))
  obtain ⟨l', hl'⟩ := hoff b₁ (Y₀.x_ne b₁) hYNonneg
  have hz : ∀ i, z i ∈ O := fun i => hLocalMem _ (hloc.1 i).1
  have hPiNeZero : ∏ i, z i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hloc.1 i).2.1
  have hquot : aeval Y₀.x (g l') / Y₀.x b₁ ^ d / ∏ i, z i ^ a i ∈ O := hLocalMem _ (hloc.2.2.2.2 l')
  have hsplit : ∏ i, z i ^ a i =
      z m * (z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
    exact (Finset.mul_prod_erase _ (fun i => z i ^ a i) (Finset.mem_univ m)).symm
  have hRest : z m ^ (a m - 1) * ∏ i ∈ Finset.univ.erase m, z i ^ a i ∈ O :=
    mul_mem (pow_mem (hz m) _) (prod_mem fun i _ => pow_mem (hz i) _)
  have h1 : O.valuation (∏ i, z i ^ a i) ≤ O.valuation (z m) := by
    rw [hsplit, map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hRest)
  have h2 : O.valuation (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) ≤ O.valuation (∏ i, z i ^ a i) := by
    rw [← div_mul_cancel₀ (aeval Y₀.x (g l') / Y₀.x b₁ ^ d) hPiNeZero, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hquot)
  exact le_antisymm ((O.valuation_le_one_iff _).2 (hz m)) (hl'.trans (h2.trans h1))

theorem scaled_form_eval_mem_valuation (D : DualLatticeSpanData Y₀ Y g d b₀) {b : Fin (Y.M + 1)} {O : ValuationSubring K}
    (hch : ∀ w ∈ Y.chart2 b, w ∈ O) {w : TwistedDerivation k K} {t : Y.chart2 b}
    (ht : O.valuation (t : K) = 1) (hSmulMem13 : (t : K) • w ∈ fieldsOn Y₀ Y g d b₀ b) (a' : Fin D.P) :
    ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w ∈ O := by
  have hω : (Y.x b ^ (D.kf + 1))⁻¹ • D.ω a' ∈ dualLatticeAt Y₀ Y g d b₀ b := by
    rw [D.hSpanOmega b]
    exact Submodule.subset_span ⟨a', rfl⟩
  have h1 : ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') ((t : K) • w) ∈ Y.chart2 b :=
    (show ∀ w' ∈ fieldsOn Y₀ Y g d b₀ b, ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w' ∈ Y.chart2 b from hω)
      _ hSmulMem13
  rw [map_smul, smul_eq_mul] at h1
  have hPos12 : (t : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at ht
    exact zero_ne_one ht
  have hti : (t : K)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, ht, inv_one]
  rw [← inv_mul_cancel_left₀ hPos12 (((Y.x b ^ (D.kf + 1))⁻¹ • D.ω a') w)]
  exact mul_mem hti (hch _ h1)

theorem arithmetic_forms_valuation_condition [CharZero k] (hS : ProductCompatibility Y₀ Y g d n b₀) (D : DualLatticeSpanData Y₀ Y g d b₀) :
    hasIntegralDerivationMinors Y₀ Y g d n ((n + 1) * (D.kf + 1)) (fun a => (D.ω a).comp (LinearMap.inl K _ _))
      (fun a => D.ω a (0, 1)) := by
  classical
  refine ⟨fun E hE => exists_nonzero_form_eval_minor hS D E hE, ?_⟩
  intro O hO b hb
  have hch : ∀ w ∈ Y.chart2 b, w ∈ O := fun w hw => chart_le_valuation_of_ratios hO hb hw
  obtain ⟨q, hMBound3, hq⟩ := exists_maximal_ideal_unit_outside hch
  have hLocalMem : ∀ w ∈ Y.localRing2 b q, w ∈ O := fun w hw => localRing_mem_valuation_of_chart hch hq hw
  obtain ⟨z, a, l, hloc⟩ := hS.nonempty_local_of_prime b q hMBound3
  obtain ⟨F, v, -, -, hWitness, hDecomp2, hgen, -⟩ :=
    exists_local_log_basis hS.trdeg hloc
  have hu0 : ∀ m, ∃ u : K, (u = z m ∨ u = z m + 1) ∧ u ≠ 0 ∧ u ∈ Y.localRing2 b q ∧
      u⁻¹ ∈ Y.localRing2 b q := fun m => exists_local_unit_self_or_add_one (hloc.1 m).1
  choose u hu using hu0
  refine ⟨fun m => if 0 < a m then z m else u m, fun i => ?_, fun α => ?_⟩
  · by_cases hi : 0 < a i
    · simp only [hi, ite_true]
      exact ⟨(hloc.1 i).2.1, fun hoff =>
        parameter_valuation_one_off_boundary (hS.hChartLe2 b) hch hLocalMem hloc hoff i hi⟩
    · simp only [hi, ite_false]
      exact ⟨(hu i).2.1, fun _ =>
        valuation_eq_one_of_inv_mem (hLocalMem _ (hu i).2.2.1) (hLocalMem _ (hu i).2.2.2) (hu i).2.1⟩
  · let W : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      Matrix.of fun m c => ((Y.x b ^ (D.kf + 1))⁻¹ • D.ω (α c)) (v m)
    have hWIntegral2 : W.det ∈ O := by
      have hmem : ∀ m c, W m c ∈ O := by
        intro m c
        obtain ⟨t, ht, htv⟩ := hgen m
        exact scaled_form_eval_mem_valuation D hch (hq t ht) htv (α c)
      let W' : Matrix (Fin (n + 1)) (Fin (n + 1)) O := Matrix.of fun m c => ⟨W m c, hmem m c⟩
      have hDetAux4 : W.det = O.subtype W'.det := by
        rw [RingHom.map_det]
        rfl
      rw [hDetAux4]
      exact (W'.det).2
    refine ⟨(∏ m, if 0 < a m then 1 else u m) * W.det, mul_mem (prod_mem fun m _ => ?_) hWIntegral2,
      fun E => ?_⟩
    · split_ifs
      · exact one_mem O
      · exact hLocalMem _ (hu m).2.2.1
    · have h0 : v 0 = (0, 1) := by
        rw [hWitness]
        rfl
      rw [eval_minor_eq_coord_det_mul v D.ω E α, augmented_coord_det_eq_tail_det v h0 E]
      have hAction4 : (Matrix.of fun j m => v.repr (E j, 0) m.succ) =
          Matrix.of fun j m => E j (z m) / baseOrOne z a m := by
        ext j m
        simp [(hDecomp2 (E j) 0).2 m]
      rw [hAction4, det_eq_log_jacobian_mul_prod E z (baseOrOne z a) (fun m => if 0 < a m then z m else u m)
        (fun m => if 0 < a m then 1 else u m) ?_]
      · have hW : (Matrix.of fun m c => D.ω (α c) (v m)) = (Y.x b ^ (D.kf + 1)) • W := by
          ext m c
          simp [W, mul_inv_cancel_left₀ (pow_ne_zero _ (Y.x_ne b))]
        rw [hW, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm (D.kf + 1)]
        ring
      · intro j m
        by_cases hm : 0 < a m
        · simp [baseOrOne, hm]
        · have hum := (hu m).2.1
          have hE : E j (u m) = E j (z m) := by
            rcases (hu m).1 with h | h <;> simp [h]
          simp only [baseOrOne, hm, ite_false, div_one]
          rw [div_mul_cancel₀ _ hum, hE]

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
