/- Reading edition
Constructs a submodule of derivations with prescribed restrictions along a field embedding
and proves Lie closure under an involutivity hypothesis.
-/

module
public import P.Vojta.R.RationalPlacesVolumeExcessReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.stages2.DerivationFrameExtension
open Polynomial

section UsesStepsOf
variable {K L : Type} [Field K] [Field L] (j : K →+* L) {d : K →+ L}

theorem map_one_eq_zero_of_leibniz (hd : ∀ x y, d (x * y) = j x * d y + j y * d x) : d 1 = 0 := by
  have h := hd 1 1
  simp only [mul_one, map_one, one_mul] at h
  linear_combination -h

theorem map_pow_succ_of_leibniz (hd : ∀ x y, d (x * y) = j x * d y + j y * d x) (x : K) (n : ℕ) :
    d (x ^ (n + 1)) = (n + 1) * j x ^ n * d x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hd, ih, map_pow]
    push_cast
    ring

theorem map_aeval_of_leibniz {F : Type} [Field F] [Algebra F K] (hd : ∀ x y, d (x * y) = j x * d y + j y * d x)
    (hc : ∀ c : F, d (algebraMap F K c) = 0) (x : K) (p : F[X]) :
    d (aeval x p) = j (aeval x (derivative p)) * d x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add, map_add, add_mul]
  | monomial n c =>
    rcases n with _ | n
    · simp [hc]
    · rw [aeval_monomial, hd, hc, map_pow_succ_of_leibniz j hd, derivative_monomial, aeval_monomial]
      simp only [map_mul, map_pow, map_natCast, Nat.add_sub_cancel]
      push_cast
      ring

theorem eq_zero_of_vanishes_on_transcendence_basis [CharZero K] (κ : IntermediateField ℚ K) {ι : Type} (T : ι → K) (hT : IsTranscendenceBasis κ T)
    (hd : ∀ x y, d (x * y) = j x * d y + j y * d x) (hκ : ∀ x ∈ κ, d x = 0) (hStepAux3 : ∀ i, d (T i) = 0) (x : K) :
    d x = 0 := by
  let C : IntermediateField κ K :=
    { carrier := {y | d y = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [hd, ha, hb, mul_zero, mul_zero, add_zero]
      one_mem' := map_one_eq_zero_of_leibniz j hd
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero d
      algebraMap_mem' := fun c => hκ _ c.2
      inv_mem' := fun a ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        by_cases h0 : a = 0
        · rw [h0, inv_zero, map_zero]
        · have h := hd a a⁻¹
          rw [mul_inv_cancel₀ h0, map_one_eq_zero_of_leibniz j hd, ha, mul_zero, add_zero] at h
          exact (mul_eq_zero.mp h.symm).resolve_left ((map_ne_zero j).mpr h0) }
  have hle : IntermediateField.adjoin κ (Set.range T) ≤ C := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hStepAux3 i
  haveI := hT.isAlgebraic_field
  set F := IntermediateField.adjoin κ (Set.range T)
  have hx : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hsep : (minpoly F x).Separable := (minpoly.irreducible hx).separable
  have key := map_aeval_of_leibniz j hd (fun c : F => hle c.2) x (minpoly F x)
  rw [minpoly.aeval, map_zero] at key
  exact (mul_eq_zero.mp key.symm).resolve_left
    ((map_ne_zero j).mpr (hsep.aeval_derivative_ne_zero (minpoly.aeval F x)))

end UsesStepsOf

section RootMonodromy
variable {𝒮 : ProductCompatibility} (X X' : ScaledEmbedding 𝒮) (j : X.K →+* X'.K)

theorem map_mem_constants_iff (hj : ∀ x, X'.ι (j x) = X.ι x) (x : X.K) : j x ∈ X'.κ ↔ x ∈ X.κ := by
  rw [X'.mem_iff, X.mem_iff, hj]

theorem exists_preimage_exactWeight (hj : ∀ x, X'.ι (j x) = X.ι x) (y : X'.K) (hy : y ∈ X'.κ) : ∃ x ∈ X.κ, j x = y := by
  obtain ⟨x, hx⟩ := X.jet_block_map_eq_top _ ((X'.mem_iff y).mp hy)
  have hxy : j x = y := X'.ι.injective (by rw [hj, hx])
  exact ⟨x, (map_mem_constants_iff X X' j hj x).mp (hxy ▸ hy), hxy⟩

theorem mapped_coordinates_alg_independent (hj : ∀ x, X'.ι (j x) = X.ι x) : AlgebraicIndependent X'.κ (j ∘ X.T) := by
  let f : X.κ →+* X'.κ := (j.comp (algebraMap X.κ X.K)).codRestrict X'.κ
    fun c => (map_mem_constants_iff X X' j hj c).mpr c.2
  have hf : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := exists_preimage_exactWeight X X' j hj y hy
    exact ⟨⟨x, hx⟩, rfl⟩
  exact X.basis.1.ringHom_of_comp_eq f j hf j.injective (RingHom.ext fun _ => rfl)

theorem exists_dual_on_mapped_coordinates (dual : DualDerivationsExist) (hj : ∀ x, X'.ι (j x) = X.ι x) :
    ∃ E : Fin X.s → Derivation ℚ X'.K X'.K, (∀ i, ∀ y ∈ X'.κ, E i y = 0) ∧
      ∀ i k, E i (j (X.T k)) = if i = k then 1 else 0 := by
  have hind := mapped_coordinates_alg_independent X X' j hj
  set s₀ := Set.range (j ∘ X.T)
  set t := s₀ ∪ Set.range X'.T
  have hle : Algebra.adjoin X'.κ (Set.range X'.T) ≤ Algebra.adjoin X'.κ t :=
    Algebra.adjoin_mono Set.subset_union_right
  haveI := X'.basis.isAlgebraic
  haveI : Algebra.IsAlgebraic (Algebra.adjoin X'.κ t) X'.K :=
    ⟨fun y => (Algebra.IsAlgebraic.isAlgebraic y).tower_top_of_subalgebra_le hle⟩
  obtain ⟨u, hsu, hut, hu⟩ :=
    exists_isTranscendenceBasis_between s₀ t Set.subset_union_left hind.to_subtype_range
  have htFin : t.Finite := (Set.finite_range _).union (Set.finite_range _)
  haveI : Fintype ↥(u \ s₀) := ((htFin.subset hut).diff).fintype
  let e := (Fintype.equivFin ↥(u \ s₀)).symm
  let g : Fin X.s ⊕ Fin (Fintype.card ↥(u \ s₀)) → X'.K := Sum.elim (j ∘ X.T) fun k => (e k : X'.K)
  have ginj : Function.Injective g := by
    refine Function.Injective.sumElim hind.injective (Subtype.val_injective.comp e.injective) ?_
    intro a b hab
    exact (e b).2.2 ⟨a, hab⟩
  have hRange13 : Set.range g = u := by
    have hS : Set.range (fun k => (e k : X'.K)) = u \ s₀ := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact (e k).2
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, by simp⟩
    rw [Set.Sum.elim_range, hS]
    exact Set.union_diff_cancel hsu
  have hg : IsTranscendenceBasis X'.κ g := by
    rw [← isTranscendenceBasis_subtype_range ginj, hRange13]
    exact hu
  have hg' : IsTranscendenceBasis X'.κ (g ∘ finSumFinEquiv.symm) :=
    (isTranscendenceBasis_equiv finSumFinEquiv.symm).mpr hg
  obtain ⟨D, hDBaseZero, hDT⟩ := dual X'.K X'.κ _ _ hg'
  refine ⟨fun i => D (finSumFinEquiv (Sum.inl i)), fun i => hDBaseZero _, fun i k => ?_⟩
  have hk : j (X.T k) = (g ∘ finSumFinEquiv.symm) (finSumFinEquiv (Sum.inl k)) := by simp [g]
  rw [hk, hDT]
  simp [finSumFinEquiv.injective.eq_iff]

def liftedDerivations2 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Submodule X'.K (Derivation ℚ X'.K X'.K) where
  carrier := {u | (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (j x) = ∑ a, c a * j (v a x)}
  add_mem' := by
    rintro u h ⟨hu, c, hc⟩ ⟨hh, c', hc'⟩
    refine ⟨fun x hx => by simp [hu x hx, hh x hx], c + c', fun x => ?_⟩
    simp only [Derivation.add_apply, hc, hc', Pi.add_apply, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨fun _ _ => rfl, 0, fun x => by simp⟩
  smul_mem' := by
    rintro k u ⟨hu, c, hc⟩
    refine ⟨fun x hx => by simp [hu x hx], fun a => k * c a, fun x => ?_⟩
    simp only [Derivation.smul_apply, smul_eq_mul, hc, Finset.mul_sum, mul_assoc]

theorem exists_lifted_derivation_of_combination (dual : DualDerivationsExist) (hj : ∀ x, X'.ι (j x) = X.ι x) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (hWitness : X.IndependentVerticalDerivations v) (c : Fin r → X'.K) :
    ∃ u ∈ liftedDerivations2 X X' j v, ∀ x, u (j x) = ∑ a, c a * j (v a x) := by
  obtain ⟨E, hEVanish, hMulTZeroEqHalf⟩ := exists_dual_on_mapped_coordinates X X' j dual hj
  set u : Derivation ℚ X'.K X'.K := ∑ i, (∑ a, c a * j (v a (X.T i))) • E i
  have happ : ∀ y, u y = ∑ i, (∑ a, c a * j (v a (X.T i))) * E i y := by
    intro y
    simp [u]
  let d : X.K →+ X'.K :=
    { toFun := fun x => u (j x) - ∑ a, c a * j (v a x)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring }
  have hδ : ∀ x y, ∑ a, c a * j (v a (x * y)) =
      j x * ∑ a, c a * j (v a y) + j y * ∑ a, c a * j (v a x) := by
    intro x y
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have hd : ∀ x y, d (x * y) = j x * d y + j y * d x := by
    intro x y
    show u (j (x * y)) - ∑ a, c a * j (v a (x * y)) =
      j x * (u (j y) - ∑ a, c a * j (v a y)) + j y * (u (j x) - ∑ a, c a * j (v a x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ]
    ring
  have hDerivZero : ∀ x ∈ X.κ, d x = 0 := by
    intro x hx
    simp only [d, AddMonoidHom.coe_mk, ZeroHom.coe_mk, happ, hEVanish _ _ ((map_mem_constants_iff X X' j hj x).mpr hx), hWitness.1 _ x hx]
    simp
  have hCardLe : ∀ k, d (X.T k) = 0 := by
    intro k
    simp only [d, AddMonoidHom.coe_mk, ZeroHom.coe_mk, happ, hMulTZeroEqHalf]
    simp
  refine ⟨u, ⟨fun y hy => by simp [happ, hEVanish _ y hy], c, fun x => ?_⟩, fun x => ?_⟩ <;>
  · have h := eq_zero_of_vanishes_on_transcendence_basis j X.κ X.T X.basis hd hDerivZero hCardLe x
    exact sub_eq_zero.mp h

theorem lifted_derivations_lie_closed {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (hWitness : X.InvolutiveVerticalDerivations v) :
    IsLieClosed (liftedDerivations2 X X' j v) := by
  have hK : ∀ a b, ∃ k : Fin r → X.K, ∀ x, ⁅v a, v b⁆ x = ∑ e, k e * v e x := by
    intro a b
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).mp (hWitness.2 a b)
    refine ⟨k, fun x => ?_⟩
    rw [← hk]
    simp
  choose K hK using hK
  rintro u ⟨hu, hAdmissible4, hcu⟩ h ⟨hh, ch, hch⟩
  refine ⟨fun x hx => by simp [Derivation.commutator_apply, hu x hx, hh x hx],
    fun e => u (ch e) - h (hAdmissible4 e) + ∑ a, ∑ b, ch a * hAdmissible4 b * j (K b a e), fun x => ?_⟩
  have hQ : ∀ a b, j (v b (v a x)) - j (v a (v b x)) = ∑ e, j (K b a e) * j (v e x) := by
    intro a b
    rw [← map_sub, ← Derivation.commutator_apply, hK b a x, map_sum]
    simp only [map_mul]
  have hU : u (h (j x)) = ∑ a, ch a * ∑ b, hAdmissible4 b * j (v b (v a x)) + ∑ a, j (v a x) * u (ch a) := by
    rw [hch x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcu]
  have hH : h (u (j x)) = ∑ a, hAdmissible4 a * ∑ b, ch b * j (v b (v a x)) + ∑ a, j (v a x) * h (hAdmissible4 a) := by
    rw [hcu x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hch]
  have hAbsBound : ∑ e, (u (ch e) - h (hAdmissible4 e)) * j (v e x) =
      ∑ a, j (v a x) * u (ch a) - ∑ a, j (v a x) * h (hAdmissible4 a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hLogLe : ∑ e, (∑ a, ∑ b, ch a * hAdmissible4 b * j (K b a e)) * j (v e x) =
      ∑ a, ∑ b, ch a * hAdmissible4 b * (j (v b (v a x)) - j (v a (v b x))) := by
    simp_rw [hQ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  have hsplit : ∑ a, ∑ b, ch a * hAdmissible4 b * (j (v b (v a x)) - j (v a (v b x))) =
      ∑ a, ch a * ∑ b, hAdmissible4 b * j (v b (v a x)) - ∑ a, hAdmissible4 a * ∑ b, ch b * j (v b (v a x)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Derivation.commutator_apply, hU, hH]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [hAbsBound, hLogLe, hsplit]
  ring

end RootMonodromy

end ArithmeticCore.V.AbcCriteria.stages2.DerivationFrameExtension

namespace ArithmeticCore.V.AbcCriteria.stages2
open DerivationFrameExtension

theorem derivation_frame_extension_reduction_holds : DerivationFrameExtensionReduction := by
  intro dual _ 𝒮 X X' j r v hj hWitness
  exact ⟨liftedDerivations2 X X' j v, ⟨hj, fun _ => Iff.rfl⟩, exists_lifted_derivation_of_combination X X' j dual hj v hWitness,
    lifted_derivations_lie_closed X X' j v⟩

end ArithmeticCore.V.AbcCriteria.stages2
