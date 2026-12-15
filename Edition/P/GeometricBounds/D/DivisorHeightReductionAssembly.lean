/- Reading edition
Combines Galois splitting, integral model extension, point separation, ramification
control and disk restriction to derive the divisor height bound with additive cost 2r·n!.
-/

import P.GeometricBounds.D.DivisorHeightReductionFramework

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Divisor2
open ArithmeticModel

private theorem eval_le_one_of_mem_integral_span {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    {A : Subalgebra F F⸨X⸩} {A' : Subalgebra L L⸨X⸩} (j : A →+* A') (v : FinitePlace L) (O' : Subring L)
    (hOAux : ∀ a, a ∈ O' ↔ v a ≤ 1) (φ : A' →ₐ[L] L) (B : Set A) (hB : ∀ f ∈ B, v (φ (j f)) ≤ 1) {f : A'}
    (hf : f ∈ Submodule.span O' (j '' B)) : v (φ f) ≤ 1 := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    exact hB b hb
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (FinitePlace.add_le v _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [Subring.smul_def, map_smul, smul_eq_mul, map_mul]
    simpa using mul_le_mul ((hOAux a).1 a.2) hx (by positivity) zero_le_one

theorem assemble_divisor_height_reduction : DivisorHeightReductionAssembly := by
  intro sums2 not_dvd_different_of_not_mem extension saturated_of_lift_base model valuationQuotientDimension splitting pairwise_first_rows_independent exists_bad_primes additional_joint_input_proof g n r ε B hg hε0 hLeOne hB hM F _ _ hF A I S hA hI hMemRadical hn hReductionBound
  subst hn
  have := valuationQuotientDimension F g A I hA hI
  obtain ⟨L, _, _, _, χ, hGalois2, hdeg, hinj, hEvalZero, hσ⟩ := splitting F A I hMemRadical inferInstance
  have := hGalois2
  obtain ⟨⟨A', j, hj⟩, hLimit4⟩ := extension F L A
  have hlift := (hLimit4 A' j hj).2 L
  have hχ' : ∀ i, ∃ φ : A' →ₐ[L] L, ∀ f, φ (j f) = χ i f := fun i =>
    hlift (χ i : A →+* L) fun c => by simp
  choose χ' hχ' using hχ'
  have hA' : IsPointedCurve2 g A' := saturated_of_lift_base F L g A A' j hj hA
  have hInjective : Function.Injective χ' := fun a b hab =>
    hinj (AlgHom.ext fun f => by rw [← hχ' a f, ← hχ' b f, hab])
  obtain ⟨hLiesOver, hfin, hKey2⟩ := sums2.2.2.1 F L
  set S' := (hfin (S : Set (FinitePlace F)) S.finite_toSet).toFinset with hS'
  have hPlacesEq : (S' : Set (FinitePlace L)) = four_point_height_bound L (S : Set (FinitePlace F)) := by simp [S']
  have hbelow : ∀ v : FinitePlace L, ∃ w : FinitePlace F, v ∈ four_point_height_bound L {w} := by
    intro v
    have hWitness : v ∈ four_point_height_bound L (Set.univ : Set (FinitePlace F)) := hLiesOver ▸ Set.mem_univ v
    obtain ⟨w, -, hw⟩ := hWitness
    exact ⟨w, w, rfl, hw⟩
  have hLocalBound5 : ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ four_point_height_bound L {w} → ∀ (ι : A →ₐ[F] F⸨X⸩) (μ : F)
      (O : Subring F) (B₀ : Subalgebra O A), (∀ a, a ∈ O ↔ w a ≤ 1) → Submodule.span F (B₀ : Set A) = ⊤ →
      Module.Finite O (B₀ ⧸ I.comap B₀.val) → Algebra.FormallyUnramified O (B₀ ⧸ I.comap B₀.val) →
        IsBoundedAndSeparated χ B₀ v := by
    intro w v hWitness ι μ O B₀ hO hSpan hfinite hunr
    refine pairwise_first_rows_independent F L A _ I χ v O B₀ (fun a ha => ?_) hSpan hfinite hunr hinj hEvalZero
    exact ((hKey2 w v hWitness a).1).2 ((hO a).1 ha)
  have hReduction26 : ∀ v ∉ S', MarkedReduction2 g χ' v.1 := by
    intro v hWitness
    obtain ⟨w, hw⟩ := hbelow v
    have hwAux4 : w ∉ S := fun hwAux4 => hWitness (by
      rw [← Finset.mem_coe, hPlacesEq]
      obtain ⟨w', hw', hww'⟩ := hw
      exact ⟨w, hwAux4, (Set.mem_singleton_iff.1 hw') ▸ hww'⟩)
    obtain ⟨ι, μ, O, B₀, hdisc, hO, hB₀, hSpan, hsmooth, hfinite, hunr⟩ := hReductionBound w hwAux4
    obtain ⟨ι', O', B', ⟨hDiscStep, hOAux, hB', hSpanEq, hBasisEstimate⟩, hFactor10⟩ :=
      model F L g A A' j w v ι μ O B₀ hg hj hA hw ⟨hdisc, hO, hB₀, hSpan, hsmooth⟩
    have hst := hLocalBound5 w v hw ι μ O B₀ hO hSpan hfinite hunr
    refine ⟨ι', algebraMap F L μ, O', B', hDiscStep, hOAux, hB', hSpanEq, hBasisEstimate, fun i => ⟨fun f hf => ?_, ?_⟩⟩
    · have hf' : f ∈ Submodule.span O' (j '' (B₀ : Set A)) := by
        rw [← SetLike.mem_coe, ← hFactor10]; exact hf
      exact eval_le_one_of_mem_integral_span j v O' hOAux (χ' i) B₀
        (fun b hb => by rw [hχ' i b]; exact (hst i).1 b hb) hf'
    · intro k hk
      obtain ⟨b, hb, hb1⟩ := (hst i).2 k hk
      refine ⟨j b, ?_, ?_⟩
      · rw [← SetLike.mem_coe, hFactor10]
        exact Submodule.subset_span ⟨b, hb, rfl⟩
      · change v (χ' i (j b) - χ' k (j b)) = 1
        rw [hχ' i b, hχ' k b]; exact hb1
  have hFinrank2 : finrank ℚ F * finrank F L = finrank ℚ L := Module.finrank_mul_finrank ℚ F L
  have hLower2 : 0 < finrank F L := by
    rcases Nat.eq_zero_or_pos (finrank F L) with h | h
    · have := (finrank_pos : 0 < finrank ℚ L); rw [← hFinrank2, h, mul_zero] at this; omega
    · exact h
  have hLr : finrank ℚ L ≤ r * (finrank F (A ⧸ I)).factorial := by
    rw [← hFinrank2]; exact Nat.mul_le_mul hF hdeg
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hFinSupp3, hsum⟩ := hM L hLr A' χ' S' hA' hInjective hReduction26
  have hUnramified4 : ∀ w ∉ (S : Set (FinitePlace F)), Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal := by
    intro w hw
    obtain ⟨ι, μ₀, O, B₀, -, hO, -, hSpan, -, hfinite, hunr⟩ := hReductionBound w hw
    exact exists_bad_primes F L A _ χ B₀ w hσ fun v hWitness => hLocalBound5 w v hWitness ι μ₀ O B₀ hO hSpan hfinite hunr
  have hAdditionEstimate := not_dvd_different_of_not_mem F L S S.finite_toSet hUnramified4
  let _ : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let liftedChar : Fin (finrank F (A ⧸ I)) → A →ₐ[F] E := fun i => (IsScalarTower.toAlgHom F L E).comp (χ i)
  have hChar5 : ∀ i f, liftedChar i f = algebraMap L E (χ' i (j f)) := fun i f => by
    simp [liftedChar, hχ' i f]
  refine ⟨E, inferInstance, inferInstance, inferInstance, liftedChar, μ, ν, ?_, ?_, ?_, ?_, hFinSupp3, ?_⟩
  · intro a b hab
    exact hinj (AlgHom.ext fun f => (algebraMap L E).injective (congrArg (fun φ => φ f) hab))
  · intro i f hf
    simp [liftedChar, hEvalZero i f hf]
  · intro v
    obtain ⟨ι', hι'⟩ := hμ v
    exact additional_joint_input_proof F L E g _ A A' j liftedChar χ' v.1 ι' (μ v) hj hChar5 hι'
  · intro v
    obtain ⟨ι', hι'⟩ := hν v
    exact additional_joint_input_proof F L E g _ A A' j liftedChar χ' v.1 ι' (ν v) hj hChar5 hι'
  ·
    refine hsum.trans ?_
    rw [← Module.finrank_mul_finrank F L E, Nat.cast_mul, mul_comm (finrank F L : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hPlacesEq]
    set d := finrank F L with hd
    set m := (finrank F (A ⧸ I)).factorial
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hLower2
    have hdm : (d : ℝ) ≤ m := by exact_mod_cast hdeg
    have hlog : Real.log d ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hLogNonneg : 0 ≤ Real.log d := Real.log_nonneg hdR
    have hQEq : (finrank ℚ L : ℝ) ≤ r * d := by
      rw [← hFinrank2]; push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF) (Nat.cast_nonneg _)
    have h1 : (finrank ℚ L : ℝ) * Real.log d ≤ r * d * m :=
      (mul_le_mul hQEq hlog hLogNonneg (by positivity)).trans (by rw [mul_assoc])
    have h2 := mul_le_mul_of_nonneg_left hAdditionEstimate (by linarith : (0 : ℝ) ≤ 1 + ε)
    have h3 : (1 + ε) * ((finrank ℚ L : ℝ) * Real.log d) ≤ 2 * (r * d * m) :=
      mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
    have h4 : B ≤ d * B := le_mul_of_one_le_left hB hdR
    nlinarith [h2, h3, h4]

end ArithmeticCore.MilnorWood2.StepBounds.Divisor2
