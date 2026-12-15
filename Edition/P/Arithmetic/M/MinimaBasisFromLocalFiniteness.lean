/- Reading edition
Clears denominators to find locally integral vectors outside every proper subspace, then
uses finiteness of bounded sets to construct a successive minima basis.
-/

import P.Arithmetic.S.SuccessiveMinimaOverNumberFields
import P.Roth.S.SuccessiveArchimedeanHeightMinima

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open ArithmeticCore.Roth2.Subspace2 (successiveSpan finrank_chain_ge initial_span_eq_successive_span)

namespace finitenessImpliesMinimaBasis
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

theorem finite_place_le_one_of_is_integral11 (w : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have h := FinitePlace.norm_le_one (K := F) (FinitePlace.maximalIdeal w) (⟨x, hx⟩ : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

theorem exists_nonzero_int_mul_entries_le_one (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ (w : FinitePlace F) l j, w ((c : F) * (Φ w * V) l j) ≤ 1 := by
  classical
  let M : Option S → Matrix ι (Fin s) F := fun o => o.elim V fun w => Φ w * V
  obtain ⟨c, hc, hint⟩ := exists_integral_multiples ℤ ℚ
    (Finset.univ.image fun p : Option S × ι × Fin s => M p.1 p.2.1 p.2.2)
  refine ⟨c, hc, fun w l j => ?_⟩
  obtain ⟨o, ho⟩ : ∃ o, Φ w * V = M o := by
    by_cases hw : w ∈ S
    · exact ⟨some ⟨w, hw⟩, rfl⟩
    · exact ⟨none, by simp [M, hΦ w hw]⟩
  rw [ho, ← zsmul_eq_mul]
  exact finite_place_le_one_of_is_integral11 w (hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ (o, l, j))))

theorem exists_admissible_outside_submodule (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1) {W : Submodule F (Fin s → F)}
    (hW : W ≠ ⊤) : ∃ z ∈ integralLattice2 V Φ, z ∉ W := by
  obtain ⟨c, hc, hCSpec⟩ := exists_nonzero_int_mul_entries_le_one V Φ S hΦ
  have hc' : (c : F) ≠ 0 := Int.cast_ne_zero.mpr hc
  obtain ⟨j, hj⟩ : ∃ j : Fin s, (Pi.single j (1 : F) : Fin s → F) ∉ W := by
    by_contra h
    push Not at h
    apply hW
    rw [eq_top_iff, ← (Pi.basisFun F (Fin s)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simpa using h j
  refine ⟨Pi.single j (c : F), fun w l => ?_, fun h => hj ?_⟩
  · have h1 : ((Φ w * V) *ᵥ Pi.single j (c : F)) l = (c : F) * (Φ w * V) l j := by
      simp [Matrix.mulVec, dotProduct_single, mul_comm]
    rw [h1]
    exact hCSpec w l j
  · have h' : (c : F) • (Pi.single j (1 : F) : Fin s → F) ∈ W := by
      rwa [← Pi.single_smul, smul_eq_mul, mul_one]
    exact (Submodule.smul_mem_iff W hc').mp h'

theorem exists_minimal_admissible_outside (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) (hΦ : ∀ w ∉ S, Φ w = 1)
    (hfin : ∀ R : ℝ, {a | a ∈ integralLattice2 V Φ ∧ archimedeanSize V a ≤ R}.Finite)
    {W : Submodule F (Fin s → F)} (hW : W ≠ ⊤) :
    ∃ y ∈ integralLattice2 V Φ, y ∉ W ∧
      ∀ z ∈ integralLattice2 V Φ, z ∉ W → archimedeanSize V y ≤ archimedeanSize V z := by
  obtain ⟨z₀, hz₀, hZ0Spec⟩ := exists_admissible_outside_submodule V Φ S hΦ hW
  have hf : {z | (z ∈ integralLattice2 V Φ ∧ z ∉ W) ∧ archimedeanSize V z ≤ archimedeanSize V z₀}.Finite :=
    (hfin (archimedeanSize V z₀)).subset fun z hz => ⟨hz.1.1, hz.2⟩
  obtain ⟨y, ⟨⟨hy, hyNotMemW⟩, hySizeLe⟩, hyMin⟩ :=
    Set.exists_min_image _ (archimedeanSize V) hf ⟨z₀, ⟨hz₀, hZ0Spec⟩, le_rfl⟩
  refine ⟨y, hy, hyNotMemW, fun z hz hzNotMemW => ?_⟩
  by_cases h : archimedeanSize V z ≤ archimedeanSize V z₀
  · exact hyMin z ⟨⟨hz, hzNotMemW⟩, h⟩
  · exact hySizeLe.trans (not_le.mp h).le

end finitenessImpliesMinimaBasis

open finitenessImpliesMinimaBasis in
theorem exists_minima_basis_of_finiteness : finitenessImpliesMinimaBasis := by
  intro hfin F ι _ _ _ _ s V Φ S hst
  have hΦ : ∀ w ∉ S, Φ w = 1 := fun w hw => (hst.2 w).2.2 hw
  have hex : ∀ U : Submodule F (Fin s → F), U ≠ ⊤ → ∃ y ∈ integralLattice2 V Φ, y ∉ U ∧
      ∀ z ∈ integralLattice2 V Φ, z ∉ U → archimedeanSize V y ≤ archimedeanSize V z :=
    fun U hU => exists_minimal_admissible_outside V Φ S hΦ (hfin F ι s V Φ S hst) hU
  choose! g hgl hgU hgSpec13 using hex
  set x : Fin s → Fin s → F := fun i => g (successiveSpan g i.val)
  have hrank := finrank_chain_ge g hgU
  have hGAux := initial_span_eq_successive_span g
  have hFinite : ∀ k < s, successiveSpan g k ≠ ⊤ := by
    intro k hk h
    have := hrank k hk.le
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    omega
  have hli : LinearIndependent F x := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · have htop : successiveSpan g s = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hrank s le_rfl, Module.finrank_fin_fun])
      have hr : Set.range x = x '' {j : Fin s | j.val < s} := by
        rw [← Set.image_univ]
        congr 1
        ext j
        simp
      rw [hr, ← htop, ← hGAux s le_rfl]
      rfl
    · simp
  refine ⟨(Matrix.of x)ᵀ, ?_, fun k => ?_⟩
  · rw [det_transpose]
    exact ((Matrix.linearIndependent_rows_iff_isUnit.mp hli).map detMonoidHom).ne_zero
  · have hk := hFinite k.val k.isLt
    refine ⟨hgl _ hk, fun z hz hzf => hgSpec13 _ hk z hz ?_⟩
    rw [← hGAux k.val k.isLt.le]
    exact hzf

end ArithmeticCore.FixedDegree2
