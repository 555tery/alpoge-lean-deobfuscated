/- Reading edition
Combines differential model hypotheses to obtain a bounded model, using finite sets closed
under inversion and identities for reciprocal products.
-/

module
public import P.Vojta.D.DifferentialModelAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Derivations2
open MvPolynomial
open ArithmeticCore.UniformSelection.Core (ImportedModel)

theorem exists_finite_inv_closed_superset {K : Type} [Field K] [DecidableEq K] (E : Finset K) (hE : ∀ y ∈ E, y ≠ 0) :
    ∃ F : Finset K, E ⊆ F ∧ (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
  refine ⟨E ∪ E.image (·⁻¹), Finset.subset_union_left, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact hE y h
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact inv_ne_zero (hE z hz)
  · intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      rw [inv_inv]
      exact Finset.mem_union_left _ hz

theorem inv_mul_eq_neg_of_cross_mul {K : Type} [Field K] {L L' a b n m : K} (hL : L ≠ 0) (hL' : L' ≠ 0) (hn : n ≠ 0)
    (hm : m ≠ 0) (h : L' * a * n = -(L * b * m)) : L⁻¹ * a * m⁻¹ = -(L'⁻¹ * b * n⁻¹) := by
  have hLBound2 : L * L⁻¹ = 1 := mul_inv_cancel₀ hL
  have hMulInv4 : L' * L'⁻¹ = 1 := mul_inv_cancel₀ hL'
  have hn1 : n * n⁻¹ = 1 := mul_inv_cancel₀ hn
  have hm1 : m * m⁻¹ = 1 := mul_inv_cancel₀ hm
  linear_combination (L⁻¹ * L'⁻¹ * n⁻¹ * m⁻¹) * h - (L⁻¹ * a * m⁻¹) * hMulInv4 - (L⁻¹ * a * m⁻¹ * L' * L'⁻¹) * hn1 -
    (L'⁻¹ * b * n⁻¹) * hLBound2 - (L'⁻¹ * b * n⁻¹ * L * L⁻¹) * hm1

theorem eval_pair_eq_aeval_sum_elim {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (p : MvPolynomial (γ ⊕ ι) ℤ) :
    evaluationHom2 c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem bounded_model_of_differential_model : FrameReductionImplication := by
  intro finite generator free cover identities exchange tree X hs γ c hκ B _ ξ hξ
  classical
  obtain ⟨B', _, η, root, par, rk, pos, hRoot5, hT, hη, hrk, hStep17, hSpecializes⟩ := tree X hs B ξ hξ
  obtain ⟨ϑ, W, hWAux, hW, hW', hMin2, hgen⟩ := generator X.K γ (Fin X.s) c X.T (finite X γ c hκ)
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), n ≠ 0 ∧ m ≠ 0 ∧ (β ≠ root →
      evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      logJacobianDet X.D (η (par β)) * η (par β) (pos β) * n = -(logJacobianDet X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, one_ne_zero, one_ne_zero, fun h' => absurd h h'⟩
    · obtain ⟨P, h0, h1, h2, h3⟩ :=
        exchange X γ c hκ (η β) (η (par β)) (pos β) (hη β).1 (hη (par β)).1 (hStep17 β h).2
      exact ⟨P, _, _, h1, h2, fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du localUnit hDifferentialNe hDenomNe3 hP using hex
  obtain ⟨a₀, basisLift, ha₀, ha₀', hsub⟩ : ∃ a₀ basisLift : X.K, a₀ ≠ 0 ∧ basisLift ≠ 0 ∧ a₀ - basisLift = ϑ := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self]⟩
    · exact ⟨2 * ϑ, ϑ, mul_ne_zero two_ne_zero h, h, by ring⟩
  obtain ⟨F₀, hEF, hF0Sub, hFieldAux12⟩ := exists_finite_inv_closed_superset
    ((Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪ Finset.univ.image (fun β => logJacobianDet X.D (η β)) ∪
      Finset.univ.image du ∪ Finset.univ.image localUnit ∪ {evalCoeffPoly c X.T ϑ (Polynomial.derivative W), a₀, basisLift}) (by
      intro y hy
      rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · rcases Finset.mem_union.1 hy with hy | hy
          · rcases Finset.mem_union.1 hy with hy | hy
            · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη p.1).2.1 p.2
            · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
              exact (hη β).1
          · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
            exact hDifferentialNe β
        · obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 hy
          exact hDenomNe3 β
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hW'
        · exact ha₀
        · exact ha₀')
  have hEtaMem8 : ∀ β i, η β i ∈ F₀ := fun β i => hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have hDInvMem2 : ∀ β, (logJacobianDet X.D (η β))⁻¹ ∈ F₀ := fun β => hFieldAux12 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have hDuInvMem : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => hFieldAux12 _ (hEF (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))
  have hLocalInvMem : ∀ β, (localUnit β)⁻¹ ∈ F₀ := fun β => hFieldAux12 _ (hEF (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))
  have hInvMem7 : (evalCoeffPoly c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    hFieldAux12 _ (hEF (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have hA0Mem : a₀ ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hBasisLiftMem : basisLift ∈ F₀ :=
    hEF (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  choose q num hq hnum using hgen
  have hMul12 : ∀ p r, evalCoeffPoly c X.T ϑ (p * Polynomial.C r) = evalCoeffPoly c X.T ϑ p * evaluationHom2 c X.T r := fun p r => by
    simp only [evalCoeffPoly, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  obtain ⟨dl, hIsUnit, hClearDenom⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, evaluationHom2 c X.T dl ≠ 0 ∧
      ∀ f : {y // y ∈ F₀}, ∃ p, evaluationHom2 c X.T dl * f.1 = evalCoeffPoly c X.T ϑ p := by
    refine ⟨∏ g : {y // y ∈ F₀}, q g.1, ?_, fun f => ⟨num f.1 * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g.1), ?_⟩⟩
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun g _ => hq g.1
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), hMul12, ← hnum, map_prod]
      ring
  have hcases : ∀ y ∈ F₀ ∪ {evaluationHom2 c X.T dl, (evaluationHom2 c X.T dl)⁻¹},
      y ∈ F₀ ∨ y = evaluationHom2 c X.T dl ∨ y = (evaluationHom2 c X.T dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, hF0SubF, hDlInvMem, hFieldGen, hF0, hInvAux⟩ : ∃ F : Finset X.K, (∀ y ∈ F₀, y ∈ F) ∧
      (evaluationHom2 c X.T dl)⁻¹ ∈ F ∧ (∀ y ∈ F, y ∈ F₀ ∨ y = evaluationHom2 c X.T dl ∨ y = (evaluationHom2 c X.T dl)⁻¹) ∧
      (∀ y ∈ F, y ≠ 0) ∧ ∀ y ∈ F, y⁻¹ ∈ F := by
    refine ⟨F₀ ∪ {evaluationHom2 c X.T dl, (evaluationHom2 c X.T dl)⁻¹}, fun y hy => Finset.mem_union_left _ hy,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_⟩
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact hF0Sub y h
      · exact hIsUnit
      · exact inv_ne_zero hIsUnit
    · intro y hy
      rcases hcases y hy with h | rfl | rfl
      · exact Finset.mem_union_left _ (hFieldAux12 y h)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have heAux : ∀ f : {y // y ∈ F}, ∃ p, evaluationHom2 c X.T dl * f.1 = evalCoeffPoly c X.T ϑ p := by
    intro f
    rcases hFieldGen f.1 f.2 with h | h | h
    · obtain ⟨p, hp⟩ := hClearDenom ⟨f.1, h⟩
      exact ⟨p, hp⟩
    · refine ⟨Polynomial.C (dl * dl), ?_⟩
      rw [h]
      show _ = Polynomial.eval₂ (evaluationHom2 c X.T) ϑ (Polynomial.C (dl * dl))
      rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ?_⟩
      rw [h, mul_inv_cancel₀ hIsUnit]
      simp only [evalCoeffPoly, Polynomial.eval₂_one]
  choose el heAux using heAux
  let 𝓜 : ImportedModel γ X.s {y // y ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, hInvAux f.1 f.2⟩
      fr := fun β i => ⟨η β i, hF0SubF _ (hEtaMem8 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, hF0SubF _ (hDuInvMem β)⟩
      u' := fun β => ⟨(localUnit β)⁻¹, hF0SubF _ (hLocalInvMem β)⟩
      twistedBlock := fun β => ⟨(logJacobianDet X.D (η β))⁻¹, hF0SubF _ (hDInvMem2 β)⟩
      monic := ⟨hWAux, fun _ => Polynomial.monic_X⟩
      hRankLe3 := fun β => (hη β).2.2
      base_eq := hrk
      step := fun β h => ⟨(hStep17 β h).1, fun i hi => Subtype.ext ((hStep17 β h).2 i hi)⟩ }
  let e : {y // y ∈ F} := ⟨_, hF0SubF _ hInvMem7⟩
  have auxiliaryBlockCompatibility : SatisfiesFrameIdentities 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun hRoot5 i, ?_, ?_⟩
    · show (logJacobianDet X.D (η root))⁻¹ = ∏ i, X.T i
      rw [hRoot5]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, inv_mul_eq_neg_of_cross_mul (hη β).1 (hη (par β)).1 (hDifferentialNe β) (hDenomNe3 β) h3⟩
      · show (du β)⁻¹ * evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (hDifferentialNe β)
      · show (localUnit β)⁻¹ * evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (hDenomNe3 β)
  have hCardFun2 : ∀ g, c g ∈ X.κ := fun g => by
    rw [hκ]
    exact IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {y // y ∈ F} → S),
      VanishesOnIdeal (differenceChartEquations c) c' → IsUnit (evaluationHom2 c' T' 𝓜.dl) → evalCoeffPoly c' T' Θ 𝓜.W = 0 →
      (∀ f, evaluationHom2 c' T' 𝓜.dl * v' f = evalCoeffPoly c' T' Θ (𝓜.el f)) →
      VanishesOnIdeal (differenceChartEquations (frameValues c X.T ϑ Subtype.val)) (frameValues c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {y // y ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' hWAux hMin2 hW heAux (free X.K X.κ γ (Fin X.s) c X.T hCardFun2 X.basis.1 S c' T' hc') hunit hΘ hv'
  let haStep : {y // y ∈ F} := ⟨a₀, hF0SubF _ hA0Mem⟩
  let sa' : {y // y ∈ F} := ⟨basisLift, hF0SubF _ hBasisLiftMem⟩
  let hbStep : {y // y ∈ F} := ⟨(evaluationHom2 c X.T dl)⁻¹, hDlInvMem⟩
  refine ⟨{y // y ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, ?_, ?_, hIsUnit, hW, heAux, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') auxiliaryBlockCompatibility
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨haStep, sa', hbStep, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hPreserved := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := hPreserved (MvPolynomial.X (Sum.inr (some haStep)) - MvPolynomial.X (Sum.inr (some sa')) - MvPolynomial.X (Sum.inr none)) (by
      simp only [differenceChartEquations, RingHom.mem_ker, map_sub, aeval_X, frameValues, Sum.elim_inr, Option.elim_some,
        Option.elim_none]
      exact sub_eq_zero.2 hsub)
    have h2 := hPreserved (MvPolynomial.X (Sum.inr (some hbStep)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {y // y ∈ F}) 𝓜.dl - 1) (by
      simp only [differenceChartEquations, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, frameValues,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← eval_pair_eq_aeval_sum_elim]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hIsUnit))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, frameValues, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← eval_pair_eq_aeval_sum_elim] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {y // y ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' hPreserved auxiliaryBlockCompatibility).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := hSpecializes β
    exact ⟨β', π, h⟩

end ArithmeticCore.V.Derivations2
