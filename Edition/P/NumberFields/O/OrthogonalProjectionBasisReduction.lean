/- Reading edition
Constructs a projection-reduced basis by induction using orthogonal projection away from a
vector while preserving the original integer span.
-/

import P.NumberFields.G.GramSchmidtOnProjectedTail
import P.NumberFields.S.ShortestNonzeroLatticeVector
import P.NumberFields.P.PrimitiveLatticeVectorBasisExtension

namespace ArithmeticCore.NumberFields
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def projectOff (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v
  map_add' x y := by simp only [inner_add_right, add_div, add_smul]; abel
  map_smul' r x := by simp only [inner_smul_right, mul_div_assoc, mul_smul, smul_sub, RingHom.id_apply]

private theorem projectOff_apply (v x : E) : projectOff v x = x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v := rfl

private theorem inner_projectOff_eq_zero {v : E} (hWitness : v ≠ 0) (x : E) : ⟪v, projectOff v x⟫_ℝ = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [projectOff_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ this, sub_self]

private theorem projectOff_self {v : E} (hWitness : v ≠ 0) : projectOff v v = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [projectOff_apply, real_inner_self_eq_norm_sq, div_self this, one_smul, sub_self]

private theorem sub_projectOff_mem_span (v x : E) : x - projectOff v x ∈ ℝ ∙ v := by
  rw [projectOff_apply, sub_sub_cancel]
  exact mem_span_singleton.2 ⟨_, rfl⟩

private theorem norm_projectOff_le {v : E} (hWitness : v ≠ 0) (x : E) : ‖projectOff v x‖ ≤ ‖x‖ := by
  have h0 : ⟪projectOff v x, (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm v (projectOff v x), inner_projectOff_eq_zero hWitness, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [projectOff_apply, sub_add_cancel, ← projectOff_apply] at h2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, pow_two, pow_two]
  nlinarith [mul_self_nonneg ‖(⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v‖]

theorem exists_projection_reduced_basis : projectionReducedBasisExistence := by
  intro E _ _ d
  induction d with
  | zero => intro b hb; exact ⟨b, hb, rfl, fun i => i.elim0⟩
  | succ d ih =>
    intro b hb
    obtain ⟨v, hFactorEq, hvNorm, hvSpec⟩ := exists_shortest_lattice_vector b hb d.succ_pos
    have hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ, t = m := by
      intro t ht
      refine ⟨round t, ?_⟩
      have hw : (t - round t) • v ∈ span ℤ (Set.range b) := by
        rw [sub_smul, Int.cast_smul_eq_zsmul]
        exact sub_mem ht (smul_mem _ _ hFactorEq)
      by_contra hNonzero
      have h1 := hvSpec _ hw (smul_ne_zero (sub_ne_zero.2 hNonzero) hvNorm)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 := abs_sub_round t
      have h3 : 0 < ‖v‖ := norm_pos_iff.2 hvNorm
      nlinarith
    obtain ⟨b', hb', hbSpan, hbPrim⟩ := extend_primitive_lattice_vector b hb v hFactorEq hprim
    rw [← hbSpan] at hFactorEq hvSpec hprim
    have hProjLinIndep : LinearIndependent ℝ fun j : Fin d => projectOff v (b' j.succ) := by
      rw [Fintype.linearIndependent_iff] at hb' ⊢
      intro g hg
      have key := hb' (Fin.cons (-∑ j, g j * (⟪v, b' j.succ⟫_ℝ / ‖v‖ ^ 2)) g : Fin (d + 1) → ℝ) ?_
      · intro j; simpa using key j.succ
      rw [Fin.sum_univ_succ, ← hg]
      simp only [Fin.cons_zero, Fin.cons_succ, hbPrim, projectOff_apply, smul_sub, Finset.sum_sub_distrib,
        Finset.sum_smul, mul_smul, neg_smul]
      abel
    obtain ⟨c', hcLinIndep, hcSpan, hcGram⟩ := ih _ hProjLinIndep
    have hProjMemSpan : ∀ x ∈ span ℤ (Set.range b'), projectOff v x ∈ span ℤ (Set.range c') := by
      intro x hx
      rw [hcSpan]
      induction hx using span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        cases k using Fin.cases with
        | zero => rw [hbPrim, projectOff_self hvNorm]; exact zero_mem _
        | succ j => exact subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul n y _ hy => rw [map_zsmul]; exact smul_mem _ n hy
    have hlift : ∀ y ∈ span ℤ (Set.range fun j : Fin d => projectOff v (b' j.succ)),
        ∃ l ∈ span ℤ (Set.range b'), projectOff v l = y := by
      intro y hy
      induction hy using span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨b' k.succ, subset_span ⟨k.succ, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨l, hl, rfl⟩ := hy
        obtain ⟨m, hm, rfl⟩ := hz
        exact ⟨l + m, add_mem hl hm, map_add _ _ _⟩
      | smul n y _ hy =>
        obtain ⟨l, hl, rfl⟩ := hy
        exact ⟨n • l, smul_mem _ n hl, map_zsmul _ _ _⟩
    choose l hBasisMem8 hIH3 using fun j => hlift (c' j) (hcSpan ▸ subset_span ⟨j, rfl⟩)
    obtain ⟨B, hB0, hBs⟩ : ∃ B : Fin (d + 1) → E, B 0 = v ∧ ∀ j, B j.succ = l j :=
      ⟨Fin.cons v l, rfl, fun j => rfl⟩
    have hSpanEq : span ℤ (Set.range B) = span ℤ (Set.range b') := by
      apply le_antisymm
      · rw [span_le]
        rintro _ ⟨k, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0]; exact hFactorEq
        | succ j => rw [hBs]; exact hBasisMem8 j
      · intro x hx
        obtain ⟨n, hn⟩ := (mem_span_range_iff_exists_fun ℤ).1 (hProjMemSpan x hx)
        have hy : x - ∑ j, n j • l j ∈ span ℤ (Set.range b') :=
          sub_mem hx (sum_mem fun j _ => smul_mem _ _ (hBasisMem8 j))
        have hy0 : projectOff v (x - ∑ j, n j • l j) = 0 := by
          simp only [map_sub, map_sum, map_zsmul, hIH3, hn, sub_self]
        have hyv : x - ∑ j, n j • l j = (⟪v, x - ∑ j, n j • l j⟫_ℝ / ‖v‖ ^ 2) • v :=
          sub_eq_zero.1 (by rw [← projectOff_apply]; exact hy0)
        obtain ⟨m, hm⟩ := hprim _ (hyv ▸ hy)
        have hx' : x = (m : ℝ) • B 0 + ∑ j, n j • B j.succ := by
          simp only [hBs]
          rw [hB0, ← hm, ← hyv, sub_add_cancel]
        rw [hx', Int.cast_smul_eq_zsmul]
        exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
          (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j.succ, rfl⟩))
    have hBLinIndep : LinearIndependent ℝ B := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hProjEq := congrArg (projectOff v) hg
      rw [map_sum, Fin.sum_univ_succ, map_zero] at hProjEq
      simp only [map_smul, hB0, hBs, projectOff_self hvNorm, hIH3, smul_zero, zero_add] at hProjEq
      have hs := Fintype.linearIndependent_iff.1 hcLinIndep _ hProjEq
      rw [Fin.sum_univ_succ] at hg
      simp only [hB0, hs, zero_smul, Finset.sum_const_zero, add_zero] at hg
      intro k
      cases k using Fin.cases with
      | zero => exact (smul_eq_zero.1 hg).resolve_right hvNorm
      | succ j => exact hs j
    have hGramZero : gramSchmidt ℝ B 0 = v := by rw [← hB0]; exact gramSchmidt_bot ℝ B
    have hGramSucc : ∀ j, gramSchmidt ℝ B j.succ = gramSchmidt ℝ c' j := by
      intro j
      rw [gramSchmidt_succ_eq_projected_tail]
      congr 1
      funext k
      rw [hB0, hBs, ← projectOff_apply, hIH3]
    refine ⟨B, hBLinIndep, hSpanEq.trans hbSpan, fun i x hx hxS y hy => ?_⟩
    rw [hSpanEq] at hx
    cases i using Fin.cases with
    | zero =>
      have hS : B '' Set.Iio 0 = ∅ := by
        ext z
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, _⟩
        exact absurd hk (by simp)
      rw [hS, span_empty, mem_bot] at hxS hy
      rw [hGramZero, hy, sub_zero]
      exact hvSpec x hx hxS
    | succ j =>
      rw [hGramSucc]
      have hvLeSpan : ℝ ∙ v ≤ span ℝ (B '' Set.Iio j.succ) :=
        (span_singleton_le_iff_mem _ _).2 (subset_span ⟨0, Fin.succ_pos j, hB0⟩)
      have hProjSpanMem : ∀ z ∈ span ℝ (B '' Set.Iio j.succ), projectOff v z ∈ span ℝ (c' '' Set.Iio j) := by
        intro z hz
        have hz' := mem_map_of_mem (f := projectOff v) hz
        rw [map_span] at hz'
        refine (span_le.2 ?_) hz'
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0, projectOff_self hvNorm]; exact zero_mem _
        | succ k => rw [hBs, hIH3]; exact subset_span ⟨k, Fin.succ_lt_succ_iff.1 hk, rfl⟩
      have hpre : ∀ z, projectOff v z ∈ span ℝ (c' '' Set.Iio j) → z ∈ span ℝ (B '' Set.Iio j.succ) := by
        intro z hz
        have hT : span ℝ (c' '' Set.Iio j) ≤ (span ℝ (B '' Set.Iio j.succ)).map (projectOff v) := by
          rw [span_le]
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨B k.succ, subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩, by rw [hBs, hIH3]⟩
        obtain ⟨s, hs, hsProj⟩ := hT hz
        have hz' : z = s - (s - projectOff v s) + (z - projectOff v z) := by rw [hsProj]; abel
        rw [hz']
        exact add_mem (sub_mem hs (hvLeSpan (sub_projectOff_mem_span v s))) (hvLeSpan (sub_projectOff_mem_span v z))
      calc ‖gramSchmidt ℝ c' j‖ ≤ ‖projectOff v x - projectOff v y‖ :=
            hcGram j _ (hProjMemSpan x hx) (fun h => hxS (hpre x h)) _ (hProjSpanMem y hy)
        _ = ‖projectOff v (x - y)‖ := by rw [map_sub]
        _ ≤ ‖x - y‖ := norm_projectOff_le hvNorm _

end ArithmeticCore.NumberFields
