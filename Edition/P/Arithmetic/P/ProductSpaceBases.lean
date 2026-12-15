/- Reading edition
Concatenates bases of two spaces into a basis of their product. It preserves independence,
span and orthonormality for the max norm, so volumes add and section independence bounds
combine for product degrees.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.ProductBases

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {r s : ℕ}

def prodBasis (e : Fin r → V) (e' : Fin s → V') : Fin (r + s) → V × V' :=
  Fin.append (fun i => (e i, 0)) (fun j => (0, e' j))

theorem sum_smul_prodBasis (e : Fin r → V) (e' : Fin s → V') (a : Fin (r + s) → Ω) :
    ∑ k, a k • prodBasis e e' k =
      (∑ i, a (Fin.castAdd s i) • e i, ∑ j, a (Fin.natAdd r j) • e' j) := by
  rw [Fin.sum_univ_add]
  simp [prodBasis, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

theorem sup_fin_add (f : Fin (r + s) → ℝ≥0) :
    Finset.univ.sup f = (Finset.univ.sup fun i => f (Fin.castAdd s i)) ⊔
      Finset.univ.sup fun j => f (Fin.natAdd r j) := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    induction k using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := fun i => f (Fin.castAdd s i)) (Finset.mem_univ i))
    | right j => exact le_sup_of_le_right (Finset.le_sup (f := fun j => f (Fin.natAdd r j)) (Finset.mem_univ j))
  · exact sup_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _))

theorem orthonormal_prodBasis {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {e : Fin r → V}
    {e' : Fin s → V'} (he : IsOrthonormal2 b ν e) (heBound2 : IsOrthonormal2 b ν' e') :
    IsOrthonormal2 b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (prodBasis e e') := by
  intro a
  rw [sum_smul_prodBasis, sup_fin_add]
  exact congrArg₂ (· ⊔ ·) (he _) (heBound2 _)

theorem linearIndependent_prodBasis {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e)
    (heBound2 : LinearIndependent Ω e') : LinearIndependent Ω (prodBasis e e') := by
  rw [Fintype.linearIndependent_iff] at he heBound2 ⊢
  intro g hg k
  rw [sum_smul_prodBasis, Prod.mk_eq_zero] at hg
  induction k using Fin.addCases with
  | left i => exact he _ hg.1 i
  | right j => exact heBound2 _ hg.2 j

theorem span_prodBasis {e : Fin r → V} {e' : Fin s → V'} {W : Submodule Ω V} {W' : Submodule Ω V'}
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    Submodule.span Ω (Set.range (prodBasis e e')) = W.prod W' := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_prod]
    induction k using Fin.addCases with
    | left i =>
      rw [prodBasis, Fin.append_left, ← hs]
      exact ⟨Submodule.subset_span (Set.mem_range_self i), Submodule.zero_mem _⟩
    | right j =>
      rw [prodBasis, Fin.append_right, ← hs']
      exact ⟨Submodule.zero_mem _, Submodule.subset_span (Set.mem_range_self j)⟩
  · rintro ⟨x, y⟩ hp
    rw [Submodule.mem_prod, ← hs, ← hs'] at hp
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.1
    obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.2
    have h := sum_smul_prodBasis e e' (Fin.append a a')
    simp only [Fin.append_left, Fin.append_right, ha, ha'] at h
    rw [← h]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem exists_orthonormal_basis_change {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (hW : HasOrthogonalBasis b ν W)
    {n : ℕ} {e : Fin n → V} (he : LinearIndependent Ω e) (hs : Submodule.span Ω (Set.range e) = W) :
    ∃ (f : Fin n → V) (g : Matrix (Fin n) (Fin n) Ω), IsOrthonormal2 b ν f ∧ g.det ≠ 0 ∧
      e = fun i => ∑ j, g i j • f j := by
  obtain ⟨m, f, hf, hNear⟩ := hW
  have hm : m = n := by
    rw [← HasOrthogonalBasis.finrank_eq_of_span_eq hNear hf, ← hs, finrank_span_eq_card he, Fintype.card_fin]
  subst hm
  have hmem : ∀ i, ∃ c : Fin m → Ω, e i = ∑ j, c j • f j := fun i => by
    have hi : e i ∈ Submodule.span Ω (Set.range f) := by
      rw [hf, ← hs]; exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hi
    exact ⟨c, hc.symm⟩
  choose g hg using hmem
  refine ⟨f, Matrix.of g, hNear, fun h0 => ?_, funext hg⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hc0
  have hsum : ∑ i, c i • e i = ∑ j, (Matrix.vecMul c (Matrix.of g)) j • f j := by
    simp only [hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply,
      Finset.sum_smul]
    exact Finset.sum_comm
  rw [hc] at hsum
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hsum
  exact funext (Fintype.linearIndependent_iff.mp he c hsum)

theorem volume_prodBasis_add (hN : NormScalingInvarianceAll) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0}
    {W : Submodule Ω V} {W' : Submodule Ω V'} (hW : HasOrthogonalBasis b ν W) (hW' : HasOrthogonalBasis b ν' W')
    {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e) (heBound2 : LinearIndependent Ω e')
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    size2 (determinantNorm Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) (prodBasis e e')) =
      size2 (determinantNorm Ω ν e) + size2 (determinantNorm Ω ν' e') := by
  obtain ⟨f, g, hf, hg, rfl⟩ := exists_orthonormal_basis_change hW he hs
  obtain ⟨f', g', hf', hg', rfl⟩ := exists_orthonormal_basis_change hW' heBound2 hs'
  set G : Matrix (Fin (r + s)) (Fin (r + s)) Ω :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 0 g') with hGEq2
  have hG : prodBasis (fun i => ∑ j, g i j • f j) (fun i => ∑ j, g' i j • f' j) =
      fun k => ∑ l, G k l • prodBasis f f' l := by
    funext k
    rw [sum_smul_prodBasis]
    induction k using Fin.addCases with
    | left i => simp [hGEq2, prodBasis]
    | right j => simp [hGEq2, prodBasis]
  rw [hG, (hN Ω (V × V') V b).change2 _ _ _ G (orthonormal_prodBasis hf hf'),
    (hN Ω V V b).change2 _ _ _ g hf, (hN Ω V' V' b).change2 _ _ _ g' hf', hGEq2,
    Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, map_mul,
    neg_log_mul ((Valuation.ne_zero_iff b).mpr hg) ((Valuation.ne_zero_iff b).mpr hg')]

end Local

section UniformGrowthWitnessExistence

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {r s : ℕ}

theorem independent_sections_mono {N N' : FiniteIntermediateField L t} (h : N.1 ≤ N'.1) {ν : NormalizedPlace L t → V → ℝ≥0} {e : Fin r → V}
    (hr : IsGaloisEquivariantNormFamily N ν e) : IsGaloisEquivariantNormFamily N' ν e := by
  intro γ b b' hm a
  exact hr (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, h x.2⟩) b b' hm a

theorem independentSections_prod {N : FiniteIntermediateField L t} {ν : NormalizedPlace L t → V → ℝ≥0} {ν' : NormalizedPlace L t → V' → ℝ≥0}
    {e : Fin r → V} {e' : Fin s → V'} (h : IsGaloisEquivariantNormFamily N ν e) (h' : IsGaloisEquivariantNormFamily N ν' e') :
    IsGaloisEquivariantNormFamily N (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (prodBasis e e') := by
  intro γ b b' hm a
  rw [sum_smul_prodBasis, sum_smul_prodBasis]
  exact congrArg₂ (· ⊔ ·) (h γ b b' hm _) (h' γ b b' hm _)

end UniformGrowthWitnessExistence

end ProductBases

open ProductBases in
theorem product_degree : ProductDegreeStep := by
  intro hN hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W W' hν hν'
  have hML := hM L Ω t hb
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have : FiniteDimensional Ω W' := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, homogeneous_eq_span_variable_pow⟩ := linearIndependent_and_span_base W
  obtain ⟨hi', hSpanEq3⟩ := linearIndependent_and_span_base W'
  obtain ⟨hs1, hBasicBound, ⟨N₁, hr1⟩, hoLeOne⟩ :=
    hB L Ω t hb V V' V'' ν _ (base_proof W) (by rw [homogeneous_eq_span_variable_pow]; exact hν) hi
  obtain ⟨hSqrtLe4, hDistLe5, ⟨N₂, hR5⟩, hScaledBound3⟩ :=
    hB L Ω t hb V' V' V'' ν' _ (base_proof W') (by rw [hSpanEq3]; exact hν') hi'
  rw [homogeneous_eq_span_variable_pow] at hBasicBound
  rw [hSpanEq3] at hDistLe5
  have hSpan := span_prodBasis homogeneous_eq_span_variable_pow hSpanEq3
  have hA : HasGaloisOrthonormalBasis (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') := by
    refine ⟨fun b => ?_, ?_⟩
    · obtain ⟨r, e, hs, he⟩ := hν.1 b
      obtain ⟨r', e', hs', heBound2⟩ := hν'.1 b
      exact ⟨r + r', prodBasis e e', span_prodBasis hs hs', orthonormal_prodBasis he heBound2⟩
    · have := N₁.2
      have := N₂.2
      let N : FiniteIntermediateField L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      refine ⟨N, _, prodBasis (base_proof W) (base_proof W'), hSpan,
        independentSections_prod (independent_sections_mono (N' := N) le_sup_left hr1)
          (independent_sections_mono (N' := N) le_sup_right hR5), ?_⟩
      obtain ⟨a, ha, hp⟩ := hML.both _ _ hoLeOne hScaledBound3
      exact ⟨a, ha, fun b hb => orthonormal_prodBasis (hp b hb).1 (hp b hb).2⟩
  refine ⟨hA, ?_⟩
  obtain ⟨-, hCubeLe2, -, -⟩ := hB L Ω t hb (V × V') V' V'' _ _ (prodBasis (base_proof W) (base_proof W'))
    (by rw [hSpan]; exact hA) (linearIndependent_prodBasis hi hi')
  rw [hSpan] at hCubeLe2
  rw [hCubeLe2, hBasicBound, hDistLe5, ← hML.linear2.add _ _ hs1 hSqrtLe4]
  congr 1
  funext b
  exact volume_prodBasis_add hN (hν.1 b) (hν'.1 b) hi hi' homogeneous_eq_span_variable_pow hSpanEq3

end ArithmeticCore.ValuedFunctionFields
