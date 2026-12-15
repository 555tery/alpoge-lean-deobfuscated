/- Reading edition
Proves base change of Laurent series commutes with polynomial evaluation and that, for a
standard curve, the kernel of a point evaluation is locally principal modulo its square.
-/

import P.GeometricBounds.F.FunctionFieldReductionChain

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations

def seriesMapHom2 {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) : R⸨X⸩ →+* S⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : R →ₙ+* S)
  map_zero' := HahnSeries.map_zero (ρ : ZeroHom R S)
  map_add' _ _ := HahnSeries.map_add (ρ : R →+ S)

open MvPolynomial in
private theorem not_dvd_pderiv_of_monic_pair_relation {k : Type} [Field k] {a b : ℕ} {y z : k⸨X⸩} {F : MvPolynomial (Fin 2) k}
    (ha : ((a + 1 : ℕ) : k) ≠ 0) (hF : IsMonicPairRelation (a + 1) b y z F) : ¬ F ∣ pderiv 1 F := by
  have hc : ∀ m : Fin 2 →₀ ℕ, a + 1 ≤ m 1 → F.coeff m = if Finsupp.single 1 (a + 1) = m then 1 else 0 := fun m hm => by
    have h0 := notMem_support_iff.1 fun h => absurd (hF.2 m h) (by nlinarith [Nat.mul_le_mul_right b hm])
    have e : Finsupp.single 0 b ≠ m := by rintro rfl; simp at hm
    simpa [coeff_X_pow, e, sub_eq_zero] using h0
  have h1 : F.coeff (Finsupp.single 1 (a + 1)) = 1 := by rw [hc _ (by simp), ite_eq_left rfl]
  have hG : pderiv 1 F ≠ 0 := fun h => ha (by
    simpa [← Finsupp.single_add, h1] using
      (coeff_pderiv (i := 1) F (Finsupp.single 1 a)).symm.trans (by simp [h] : _ = (0 : k)))
  have hlt : degreeOf 1 (pderiv 1 F) < a + 1 := (degreeOf_lt_iff a.succ_pos).2 fun m hm => by
    by_contra! h
    refine mem_support_iff.1 hm ?_
    rw [coeff_pderiv, hc _ (by simp; omega), ite_eq_right, zero_mul]
    exact fun e => by have := DFunLike.congr_fun e 1; simp at this; omega
  rintro ⟨Q, hQ⟩
  have := monomial_le_degreeOf 1 (mem_support_iff.2 (h1.trans_ne one_ne_zero))
  rw [hQ, mul_ne_zero_iff] at hG
  rw [hQ, degreeOf_mul_eq hG.1 hG.2] at hlt
  simp at this
  omega

private theorem laurent_map_aeval {k L : Type} [Field k] [Field L] (ρ : k →+* L) (y z : k⸨X⸩)
    (F : MvPolynomial (Fin 2) k) : seriesMapHom2 ρ (MvPolynomial.aeval ![y, z] F) =
      MvPolynomial.aeval ![seriesMapHom2 ρ y, seriesMapHom2 ρ z] (F.map ρ) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    ext n
    rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C, algebraMap_eq_single_zero, algebraMap_eq_single_zero]
    exact (congrArg ρ (HahnSeries.coeff_single ..)).trans (by simp [HahnSeries.coeff_single, apply_ite ρ])
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

private theorem coe_aeval_pair {K : Type} [Field K] {A : Subalgebra K K⸨X⸩} (y z : A) (G : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![y, z] G).1 = MvPolynomial.aeval ![y.1, z.1] G :=
  (MvPolynomial.comp_aeval_apply _ A.val G).trans (by congr 2; ext1 i; fin_cases i <;> rfl)

theorem exists_local_generator_of_kernel (c : CellDecomposition) {k L : Type} [Field k] [Field L] [IsAlgClosed L] {g : ℕ}
    {C : SaturatedFiltration k g} (hC : C.IsStandard) (ρ : k →+* L) (χ : (C.map ρ).ring →ₐ[L] L)
    (h : ∀ u ∈ C.ring, ∀ v : (C.map ρ).ring, v.1 = seriesMapHom2 ρ u → χ v = 0 → u = 0) :
    ∃ y ∈ RingHom.ker χ, RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2 := by
  obtain ⟨a, haAux, ha⟩ : ∃ a, 2 * g ≤ a ∧ ((a + 1 : ℕ) : k) ≠ 0 := by
    by_cases e : ((2 * g + 1 : ℕ) : k) = 0
    · exact ⟨2 * g + 1, by omega, by rw [Nat.cast_succ, e]; simp⟩
    · exact ⟨_, le_rfl, e⟩
  obtain ⟨-, hm, -, -, -, hρ, -⟩ := c.polynomial_action.hReduce k g C hC
  obtain ⟨hWitness, -, -, hρ, -⟩ := hρ L ρ
  have hm' := (c.polynomial_action.hReduce L g _ hWitness).2.1
  have mem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have co : (a + 1).Coprime (a + 1 + 1) := by simp
  obtain ⟨-, -, hd, hF⟩ := c.polynomial_action.relation k _ _ _ _ a.succ_pos (a + 1).succ_pos co (hm _ (by omega)) (hm _ (by omega))
  obtain ⟨F, hF⟩ := hF g C inferInstance hC (mem _) (mem _)
  obtain ⟨y, hy⟩ : ∃ y : (C.map ρ).ring, y.1 = seriesMapHom2 ρ (C.f (a + 1)) := ⟨⟨_, hρ _ (mem _)⟩, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : (C.map ρ).ring, z.1 = seriesMapHom2 ρ (C.f (a + 1 + 1)) := ⟨⟨_, hρ _ (mem _)⟩, rfl⟩
  have hF' : IsMonicPairRelation (a + 1) (a + 1 + 1) y.1 z.1 (F.map ρ) :=
    ⟨by rw [hy, hz, ← laurent_map_aeval, hF.1, map_zero], fun m hm =>
      hF.2 m (MvPolynomial.support_map_subset ρ _ (by simpa using hm))⟩
  refine ⟨y - algebraMap L _ (χ y), by simp, (((c.reduction_step4 L g _ _ _ y z _ hWitness a.succ_pos (a + 1).succ_pos co
    (hy ▸ hm' (a + 1) (by omega)) (hz ▸ hm' (a + 1 + 1) (by omega)) hF').2 χ).1
      fun e => not_dvd_pderiv_of_monic_pair_relation ha hF (hd _ _ hF ?_)).2⟩
  refine h _ ?_ (MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 (F.map ρ))) ?_ ?_
  · exact (coe_aeval_pair (⟨_, mem _⟩ : C.ring) ⟨_, mem _⟩ _).subst (motive := (· ∈ C.ring)) (Subtype.property _)
  · rw [coe_aeval_pair, laurent_map_aeval, MvPolynomial.pderiv_map, hy, hz]
  · rw [← e, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    ext1 i; fin_cases i <;> rfl

end ArithmeticCore.MilnorWood2.Field
