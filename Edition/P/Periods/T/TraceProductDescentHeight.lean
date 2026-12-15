/- Reading edition
Uses products of conjugate ideals and infinite-place estimates to bound the logarithmic
height of rational traces of products of conjugate coordinates.
-/

import P.Periods.T.TraceDescentAndThetaJetData

namespace PeriodLatticeRealization

open Height Module

variable {L κ β σ : Type} [Field L] [NumberField L] [Fintype κ] {c : ℕ} {δ ω : κ → L}

open NumberField
open scoped Pointwise

private theorem prod_galois_ideal_eq_span_absNorm [IsGalois ℚ L] {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) :
    ∏ s : L ≃ₐ[ℚ] L, s • I = Ideal.span {(Ideal.absNorm I : 𝓞 L)} := by
  have hle : Ideal.span {(Ideal.absNorm I : 𝓞 L)} ≤ ∏ s : L ≃ₐ[ℚ] L, s • I := by
    have e := Ideal.map_relNorm ℤ I (algebraMap ℤ (𝓞 L))
    rw [Ideal.relNorm_int, Ideal.map_span, Set.image_singleton, map_natCast] at e
    rw [e, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have e' : algebraMap ℤ (𝓞 L) (Algebra.intNorm ℤ (𝓞 L) x) = ∏ s : L ≃ₐ[ℚ] L, s • x := by
      apply RingOfIntegers.coe_injective
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply ℤ ℚ L,
        Algebra.algebraMap_intNorm (L := L), Algebra.norm_eq_prod_automorphisms, map_prod]
      rfl
    rw [Function.comp_apply, e']
    exact Ideal.prod_mem_prod fun s _ => Ideal.smul_mem_pointwise_smul s x I hx
  have hN : Ideal.absNorm (∏ s : L ≃ₐ[ℚ] L, s • I) = Ideal.absNorm (Ideal.span {(Ideal.absNorm I : 𝓞 L)}) := by
    have e : ∀ s : L ≃ₐ[ℚ] L, Ideal.absNorm (s • I) = Ideal.absNorm I := fun s => by
      rw [← Ideal.absNorm_relNorm ℤ, Ideal.relNorm_smul, Ideal.absNorm_relNorm]
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank, ← IsGalois.card_aut_eq_finrank,
      Nat.card_eq_fintype_card]
    simp only [e, Finset.prod_const, Finset.card_univ]
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.2 hle
  have h0 : Ideal.absNorm (∏ s : L ≃ₐ[ℚ] L, s • I) ≠ 0 := by
    rw [hN, Ideal.absNorm_span_natCast]
    exact pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.2 hI)
  rw [hC, map_mul, eq_comm, mul_eq_left₀ h0, Ideal.absNorm_eq_one_iff] at hN
  rw [hC, hN, Ideal.mul_top]

private theorem mulHeight_le_of_abs_le {ι : Type} [Fintype ι] {z : ι → ℤ} (hz : z ≠ 0) {B : ℝ}
    (hB : ∀ i, |(z i : ℝ)| ≤ B) : mulHeight (((↑) : ℤ → ℚ) ∘ z) ≤ B := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hz
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨y, hy, h1⟩ := Finset.extract_gcd z Finset.univ_nonempty
  set m := Finset.univ.gcd z
  have hm : m ≠ 0 := fun h => hi₀ (by rw [hy i₀ (Finset.mem_univ _), h, zero_mul]; rfl)
  have e : ((↑) : ℤ → ℚ) ∘ z = (m : ℚ) • (((↑) : ℤ → ℚ) ∘ y) := funext fun i => by simp [hy i (Finset.mem_univ _)]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => |y i|)
  rw [e, mulHeight_smul_eq_mulHeight _ (Int.cast_ne_zero.2 hm), Rat.mulHeight_eq_max_abs_of_gcd_eq_one h1, ← hi]
  refine le_trans ?_ (hB i)
  rw [hy i (Finset.mem_univ _), ← Int.cast_abs, Int.cast_le, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hm)

private theorem prod_galois_eq_prod_infinitePlaces [IsGalois ℚ L] (φ : L →+* ℂ) (f : InfinitePlace L → ℝ) :
    ∏ s : L ≃ₐ[ℚ] L, f (.mk (φ.comp s)) = ∏ w, f w ^ w.mult := by
  classical
  have hb : Function.Bijective fun s : L ≃ₐ[ℚ] L => φ.comp (s : L →+* L) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun s t e => ?_, ?_⟩
    · exact AlgEquiv.ext fun x => φ.injective (DFunLike.congr_fun e x)
    · rw [Embeddings.card, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  rw [hb.prod_comp fun ψ => f (.mk ψ), ← Finset.prod_fiberwise' Finset.univ InfinitePlace.mk]
  simp only [Finset.prod_const, InfinitePlace.card_filter_mk_eq]

omit [Fintype κ] in
private theorem abs_trace_product_le [IsGalois ℚ L] [Fintype β] (h : ∀ (φ : L →+* ℂ) j, ‖φ (δ j)‖ ≤ c) (p : β → L) (v) :
    |(log_form_combination_descent δ p v : ℝ)| ≤ finrank ℚ L * c * ∏ w : InfinitePlace L, (⨆ b, w (p b)) ^ w.mult := by
  have e : |(log_form_combination_descent δ p v : ℝ)| = ‖algebraMap ℚ ℂ (log_form_combination_descent δ p v)‖ := by
    rw [eq_ratCast, Complex.norm_ratCast]
  rw [e, log_form_combination_descent, trace_eq_sum_embeddings, ← AlgHom.card ℚ L ℂ, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun φ _ => ?_)
  rw [map_mul, map_prod, norm_mul, norm_prod, ← prod_galois_eq_prod_infinitePlaces (φ : L →+* ℂ) fun w => ⨆ b, w (p b)]
  refine mul_le_mul (h φ _) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun s _ => ?_)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) c.cast_nonneg
  exact Finite.le_ciSup_of_le (v.2 s) (le_of_eq rfl)

private theorem BoundedTraceDualFamily.logHeight_trace_product_le_integral [IsGalois ℚ L] [Fintype β] (h : BoundedTraceDualFamily c δ ω)
    (x : β → 𝓞 L) : logHeight (log_form_combination_descent δ fun b => x b) ≤ logHeight (fun b => (x b : L)) + (finrank ℚ L * c : ℕ) := by
  classical
  by_cases hq : (log_form_combination_descent δ fun b => (x b : L)) = 0
  · rw [hq, logHeight_zero]
    exact add_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hx : x ≠ 0 := by
    rintro rfl
    exact hq (funext fun v => by simp [log_form_combination_descent])
  have hx' : (fun b => (x b : L)) ≠ 0 := fun e => hx (funext fun b => RingOfIntegers.coe_injective (congrFun e b))
  have hI : Ideal.span (Set.range x) ≠ ⊥ := fun e =>
    hx (funext fun b => Ideal.span_eq_bot.1 e _ (Set.mem_range_self b))
  have hfin := absNorm_mul_finprod_finitePlace_eq_one hx
  have hBound := prod_galois_ideal_eq_span_absNorm hI
  set N := Ideal.absNorm (Ideal.span (Set.range x))
  have hN : 0 < N := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI)
  have hz : ∀ v, ∃ z : ℤ, log_form_combination_descent δ (fun b => (x b : L)) v = N * z := fun v => by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (hBound ▸ Ideal.prod_mem_prod fun s _ =>
      Ideal.smul_mem_pointwise_smul s _ _ (Ideal.subset_span (Set.mem_range_self (v.2 s))))
    obtain ⟨z, hz⟩ := h.dual v.1 y y.isIntegral_coe
    have e : ∏ s : L ≃ₐ[ℚ] L, s (x (v.2 s) : L) = N * y := by
      have := congrArg (algebraMap (𝓞 L) L) hy
      rwa [map_prod, map_mul, map_natCast] at this
    exact ⟨z, by rw [log_form_combination_descent, e, mul_left_comm, ← nsmul_eq_mul, map_nsmul, hz, nsmul_eq_mul]⟩
  choose z hz using hz
  have e : (log_form_combination_descent δ fun b => (x b : L)) = (N : ℚ) • (((↑) : ℤ → ℚ) ∘ z) := funext hz
  have hle : mulHeight (((↑) : ℤ → ℚ) ∘ z) ≤ (finrank ℚ L * c : ℕ) * mulHeight fun b => (x b : L) := by
    refine mulHeight_le_of_abs_le (fun e' => hq (by rw [e, e']; ext; simp)) fun v => ?_
    have := abs_trace_product_le h.norm_le (fun b => (x b : L)) v
    rw [hz, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, abs_mul, Nat.abs_cast] at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (Nat.cast_pos.2 hN)
    rw [NumberField.mulHeight_eq hx', Nat.cast_mul]
    linear_combination (-finrank ℚ L * c * ∏ w : InfinitePlace L, (⨆ b, w (x b)) ^ w.mult) * hfin
  have h0 : ((finrank ℚ L * c : ℕ) : ℝ) ≠ 0 := fun e' => by
    rw [e', zero_mul] at hle
    exact hle.not_gt (mulHeight_pos _)
  rw [e, logHeight_smul_eq_logHeight _ (Nat.cast_ne_zero.2 hN.ne'), add_comm]
  refine (Real.log_le_log (mulHeight_pos _) hle).trans ?_
  rw [Real.log_mul h0 (mulHeight_ne_zero _)]
  exact add_le_add (Real.log_le_self (Nat.cast_nonneg _)) le_rfl

theorem BoundedTraceDualFamily.logHeight_trace_product_le [IsGalois ℚ L] [Fintype β] (h : BoundedTraceDualFamily c δ ω) (p : β → L) :
    logHeight (log_form_combination_descent δ p) ≤ logHeight p + (finrank ℚ L * c : ℕ) := by
  classical
  obtain ⟨n, hn, hp⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image p)
  have key := h.logHeight_trace_product_le_integral fun b => ⟨n • p b, hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))⟩
  have e1 : (fun b => n • p b) = (n : L) • p := funext fun b => zsmul_eq_mul _ _
  have e2 : log_form_combination_descent δ ((n : L) • p) = ((n : ℚ) ^ Fintype.card (L ≃ₐ[ℚ] L)) • log_form_combination_descent δ p := funext fun v => by
    rw [Pi.smul_apply, log_form_combination_descent, log_form_combination_descent, ← map_smul]
    congr 1
    simp [Finset.prod_mul_distrib, mul_left_comm, Rat.smul_def]
  change logHeight (log_form_combination_descent δ fun b => n • p b) ≤ logHeight (fun b => n • p b) + _ at key
  rwa [e1, e2, logHeight_smul_eq_logHeight _ (pow_ne_zero _ (Int.cast_ne_zero.2 hn)),
    logHeight_smul_eq_logHeight _ (Int.cast_ne_zero.2 hn)] at key

end PeriodLatticeRealization
