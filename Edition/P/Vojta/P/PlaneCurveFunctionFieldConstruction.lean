/- Reading edition
Constructs the fraction field of an irreducible complex plane curve and proves that its
defining polynomial generates all relations between the coordinate functions.
-/

import P.Vojta.T.TranscendentalCurveRelations
import P.Vojta.B.BivariateWindowPolynomials
noncomputable section
namespace ArithmeticCore.Vojta.PlaneCurve
open MvPolynomial ValuedFunctionFields IntermediateField

abbrev swapCoords4 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

theorem aeval_rename_swap {K : Type} [CommRing K] [Algebra ℂ K] (a b : K) (f : MvPolynomial (Fin 2) ℂ) :
    aeval ![a, b] (rename swapCoords4 f) = aeval ![b, a] f := by
  rw [aeval_rename, show (![a, b] ∘ swapCoords4 : Fin 2 → K) = ![b, a] from by funext j; fin_cases j <;> rfl]

theorem irreducible_rename_swap {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) : Irreducible (rename swapCoords4 G) :=
  (MulEquiv.irreducible_iff (renameEquiv ℂ swapCoords4).toMulEquiv).2 hG

theorem rename_swap_swap2 (f : MvPolynomial (Fin 2) ℂ) : rename swapCoords4 (rename swapCoords4 f) = f := by
  rw [rename_rename]
  have : (swapCoords4 ∘ swapCoords4 : Fin 2 → Fin 2) = id := by funext j; fin_cases j <;> rfl
  rw [this, rename_id_apply]

theorem dvd_of_rename_swap_dvd {G H : MvPolynomial (Fin 2) ℂ} (h : rename swapCoords4 G ∣ rename swapCoords4 H) : G ∣ H := by
  have := map_dvd (rename swapCoords4 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ) h
  rwa [rename_swap_swap2, rename_swap_swap2] at this

theorem pair_coords_eq_self {K : Type} (z : Fin 2 → K) : ![z 0, z 1] = z := by
  funext j; fin_cases j <;> rfl

theorem exists_nonconstant_coordinate (C : PlaneCurveField) : ∃ j, ∀ c : ℂ, C.z j ≠ algebraMap ℂ C.K c := by
  by_contra h
  push Not at h
  obtain ⟨x, hx, -⟩ := C.saturated_of_lift_base.exists_transcendental5
  have hle : adjoin ℂ (Set.range C.z) ≤ ⊥ := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨c, hc⟩ := h j
    rw [hc]; exact IntermediateField.algebraMap_mem _ c
  rw [C.top] at hle
  have hxb : x ∈ (⊥ : IntermediateField ℂ C.K) := hle (mem_top (x := x))
  obtain ⟨c, rfl⟩ := mem_bot.1 hxb
  exact hx (isAlgebraic_algebraMap c)

theorem irreducible_relation_dvd (C : PlaneCurveField) {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (h0 : aeval C.z G = 0) {H : MvPolynomial (Fin 2) ℂ} (hH : aeval C.z H = 0) : G ∣ H := by
  rw [← pair_coords_eq_self C.z] at h0 hH
  by_cases h1 : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c
  · exact dvd_of_aeval_eq_zero_of_transcendental_snd _ _ (transcendental_of_forall_ne_algebra_map h1) hG h0 hH
  · obtain ⟨j, hj⟩ := exists_nonconstant_coordinate C
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj h1
    subst hj0
    apply dvd_of_rename_swap_dvd
    refine dvd_of_aeval_eq_zero_of_transcendental_snd (C.z 1) (C.z 0) (transcendental_of_forall_ne_algebra_map hj) (irreducible_rename_swap hG) ?_ ?_
    · rw [aeval_rename_swap]; exact h0
    · rw [aeval_rename_swap]; exact hH

theorem second_var_sub_const_ne_zero (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![0, c + 1]) h
  simp at this

theorem degree_first_second_var_sub_const (c : ℂ) : (X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem degree_of_le_of_dvd3 {G H : MvPolynomial (Fin 2) ℂ} (h : G ∣ H) (hH : H ≠ 0) (j : Fin 2) :
    G.degreeOf j ≤ H.degreeOf j := by
  obtain ⟨r, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hH) (right_ne_zero_of_mul hH)]
  omega

section
variable {K : Type} [Field K] [Algebra ℂ K] (z : Fin 2 → K) (G : MvPolynomial (Fin 2) ℂ)

theorem transcendental_snd_and_finite_dimensional (hG : Irreducible G) (hKernel18 : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) (hDegPos16 : 0 < G.degreeOf 0) :
    Transcendental ℂ (z 1) ∧ FiniteDimensional ℂ⟮z 1⟯ K := by
  have hStepError : Transcendental ℂ (z 1) := by
    intro ha
    obtain ⟨c, hc⟩ := exists_eq_algebra_map_of_is_algebraic ha
    have hd : G ∣ X 1 - MvPolynomial.C c := (hKernel18 _).1 (by simp [hc])
    have := degree_of_le_of_dvd3 hd (second_var_sub_const_ne_zero c) 0
    rw [degree_first_second_var_sub_const] at this
    omega
  refine ⟨hStepError, ?_⟩
  let F := ℂ⟮z 1⟯
  let w : F := ⟨z 1, mem_adjoin_simple_self ℂ (z 1)⟩
  let φ : MvPolynomial (Fin 1) ℂ →+* F := (aeval fun _ : Fin 1 => w).toRingHom
  have hcomp : (algebraMap F K).comp φ = (aeval fun _ : Fin 1 => z 1).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ, w]
  have hinj : Function.Injective ((algebraMap F K).comp φ) := by
    rw [hcomp]
    have h := (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ : Fin 1 => z 1)).2 hStepError
    exact algebraicIndependent_iff_injective_aeval.1 h
  have hφ : Function.Injective φ := fun a b h => hinj (by simp only [RingHom.comp_apply, h])
  let P := (finSuccEquiv ℂ 1 G).map φ
  have hP0 : P ≠ 0 := by
    intro h
    have : finSuccEquiv ℂ 1 G = 0 :=
      Polynomial.map_injective φ hφ (by rw [Polynomial.map_zero]; exact h)
    exact hG.ne_zero ((finSuccEquiv ℂ 1).injective (by rw [this, map_zero]))
  have hPe : Polynomial.aeval (z 0) P = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← aeval_pair_eq_eval_fin_succ_equiv2, pair_coords_eq_self]
    exact (hKernel18 G).2 dvd_rfl
  have ha : IsAlgebraic F (z 0) := ⟨P, hP0, hPe⟩
  have hint : IsIntegral F (z 0) := ha.isIntegral
  have hfd : FiniteDimensional F F⟮z 0⟯ := adjoin.finiteDimensional hint
  have hAdjoinTop28 : F⟮z 0⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, ← htop]
    congr 1
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
    tauto
  rw [hAdjoinTop28] at hfd
  exact LinearEquiv.finiteDimensional (topEquiv (F := F) (E := K)).toLinearEquiv

theorem is_curve_model_of_principal_kernel (hG : Irreducible G) (hKernel18 : ∀ f, aeval z f = 0 ↔ G ∣ f)
    (htop : adjoin ℂ (Set.range z) = ⊤) : IsCurveFunctionField ℂ K := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_cases h0 : 0 < G.degreeOf 0
  · exact ⟨z 1, transcendental_snd_and_finite_dimensional z G hG hKernel18 htop h0⟩
  · have h1 : 0 < G.degreeOf 1 := by
      by_contra h1
      have hj : ∀ j, G.degreeOf j ≤ 0 := by
        intro j; fin_cases j
        · exact Nat.le_of_not_lt h0
        · exact Nat.le_of_not_lt h1
      have hc := box_poly_coeff_eq_self G 0 hj
      simp [coordinateForm] at hc
      rw [← hc] at hG
      exact hG.not_isUnit ((is_unit_iff_eq_nonzero_const _).2 ⟨_, fun h => hG.ne_zero (by rw [h, map_zero]), rfl⟩)
    have hd : 0 < (rename swapCoords4 G).degreeOf 0 := by
      have := degreeOf_rename_of_injective (Equiv.injective swapCoords4) (p := G) 1
      rw [show swapCoords4 1 = 0 from rfl] at this
      rw [this]; exact h1
    have hKerEq : ∀ f, aeval (z ∘ swapCoords4) f = 0 ↔ rename swapCoords4 G ∣ f := by
      intro f
      rw [← aeval_rename, hKernel18]
      constructor
      · intro h; have := map_dvd (rename swapCoords4 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [rename_swap_swap2] at this
      · intro h; have := map_dvd (rename swapCoords4 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] _) h; rwa [rename_swap_swap2] at this
    have hAdjoinTop28 : adjoin ℂ (Set.range (z ∘ swapCoords4)) = ⊤ := by
      rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, htop]
    exact ⟨z 0, transcendental_snd_and_finite_dimensional (z ∘ swapCoords4) (rename swapCoords4 G) (irreducible_rename_swap hG) hKerEq hAdjoinTop28 hd⟩
end

section
variable (G : MvPolynomial (Fin 2) ℂ) [hp : (Ideal.span {G}).IsPrime]

abbrev Q := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {G}

def gen (j : Fin 2) : FractionRing (Q G) := algebraMap (Q G) _ (Ideal.Quotient.mk _ (X j))

theorem aeval_gen_eq_quotient (f : MvPolynomial (Fin 2) ℂ) :
    aeval (gen G) f = algebraMap (Q G) (FractionRing (Q G)) (Ideal.Quotient.mk _ f) := by
  have : (aeval (gen G) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G)) =
      (IsScalarTower.toAlgHom ℂ (Q G) (FractionRing (Q G))).comp (Ideal.Quotient.mkₐ ℂ _) :=
    MvPolynomial.algHom_ext fun i => by simp [gen]
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] FractionRing (Q G) => φ f) this

theorem aeval_gen_eq_zero_iff_dvd (f : MvPolynomial (Fin 2) ℂ) : aeval (gen G) f = 0 ↔ G ∣ f := by
  rw [aeval_gen_eq_quotient, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h; exact IsFractionRing.injective (Q G) (FractionRing (Q G)) (by rw [h, map_zero])
  · intro h; rw [h, map_zero]

theorem adjoin_gen_eq_top3 : adjoin ℂ (Set.range (gen G)) = ⊤ := by
  rw [eq_top_iff]
  intro k _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Q G) k
  have hm : ∀ a : Q G, algebraMap (Q G) (FractionRing (Q G)) a ∈ adjoin ℂ (Set.range (gen G)) := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aeval_gen_eq_quotient]
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  exact div_mem (hm a) (hm b)
end

def modelOfIrreducible (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) : PlaneCurveField :=
  haveI : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  { K := FractionRing (Q G)
    saturated_of_lift_base := is_curve_model_of_principal_kernel (gen G) G hG (aeval_gen_eq_zero_iff_dvd G) (adjoin_gen_eq_top3 G)
    z := gen G
    top := adjoin_gen_eq_top3 G }

theorem aeval_plane_curve_eq_zero (G : MvPolynomial (Fin 2) ℂ) (hG : Irreducible G) :
    aeval (modelOfIrreducible G hG).z G = 0 := by
  have : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
  exact (aeval_gen_eq_zero_iff_dvd G G).2 dvd_rfl

end ArithmeticCore.Vojta.PlaneCurve
