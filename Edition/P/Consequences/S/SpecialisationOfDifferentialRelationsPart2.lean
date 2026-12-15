/- Reading edition
Rewrites derivative identities as homogeneous linear relations and transfers them through
algebra homomorphisms that preserve such relations, with auxiliary evaluation and
nonvanishing results.
-/

module
public import P.Consequences.L.LogFormDerivationLinearRelations
public import P.Consequences.C.CompositumSpecialisationDifferences
public import P.Consequences.P.ParametricSpecializationAvoidance

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace DifferentialRelationSpecialisation

theorem aeval_mem_valuation_subring3 {E L σ : Type} [Field E] [Field L] [Algebra E L] (O : ValuationSubring L)
    (hE : ∀ c, algebraMap E L c ∈ O) (y : σ → L) (hy : ∀ v, y v ∈ O) (P : MvPolynomial σ E) : aeval y P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy v)

theorem aeval_partial_left {E A : Type} [CommRing E] [CommRing A] [Algebra E A] {m n : ℕ} (c : Fin m → E)
    (y : Fin n → A) (F : MvPolynomial (Fin m ⊕ Fin n) E) :
    aeval y (aeval (Sum.elim (fun s => C (c s)) X) F) = aeval (Sum.elim (fun s => algebraMap E A (c s)) y) F := by
  rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext v
  cases v <;> simp

theorem map_ne_zero_of_inv_mem {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {S : Subalgebra E K₂} (ψ : S →ₐ[E] L) (s : S) (hs : (s : K₂)⁻¹ ∈ S) (h0 : (s : K₂) ≠ 0) : ψ s ≠ 0 := by
  intro h
  have h1 : s * ⟨_, hs⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have h2 := congrArg ψ h1
  rw [map_mul, h, zero_mul, map_one] at h2
  exact zero_ne_one h2

theorem sum_linear_relation_expand {R' : Type} [CommRing R'] {n p m' : ℕ} (l : Fin n) (coeffs2 : Fin p → R')
    (coef : Fin p → Fin n → R') (σ : Fin m' → Fin n) (consts : Fin m' → R') (hzPrimeBound : Fin n → R') :
    ∑ l', ((if l' = l then 1 else 0) - ∑ j, coeffs2 j * coef j l' - ∑ s, if σ s = l' then consts s else 0) * hzPrimeBound l' =
      hzPrimeBound l - ∑ j, coeffs2 j * ∑ l', coef j l' * hzPrimeBound l' - ∑ s, consts s * hzPrimeBound (σ s) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun l' j => coeffs2 j * (coef j l' * hzPrimeBound l'))]
  congr 1
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem transfer_derivative_identity {E K₂ L : Type} [Field E] [Field K₂] [Field L] [Algebra E K₂] [Algebra E L]
    {n p m' : ℕ} (S : Subalgebra E K₂) (ψ : S →ₐ[E] L) (w : Fin n → K₂) (hw : ∀ l, w l ∈ S)
    (hOrderedRatio : ∀ a : Fin n → S, (∀ D₀ : Derivation E K₂ K₂, ∑ l, (a l : K₂) * D₀ (w l) = 0) →
      ∀ D : Derivation E L L, ∑ l, ψ (a l) * D (ψ ⟨w l, hw l⟩) = 0)
    (l : Fin n) (coeffs2 : Fin p → S) (coef : Fin p → Fin n → S) (σ : Fin m' → Fin n) (consts : Fin m' → S)
    (hK : ∀ D₀ : Derivation E K₂ K₂, D₀ (w l) =
      ∑ j, (coeffs2 j : K₂) * ∑ l', (coef j l' : K₂) * D₀ (w l') + ∑ s, (consts s : K₂) * D₀ (w (σ s)))
    (D : Derivation E L L) :
    D (ψ ⟨w l, hw l⟩) = ∑ j, ψ (coeffs2 j) * ∑ l', ψ (coef j l') * D (ψ ⟨w l', hw l'⟩) +
      ∑ s, ψ (consts s) * D (ψ ⟨w (σ s), hw (σ s)⟩) := by
  classical
  let a' : Fin n → S := fun l' =>
    (if l' = l then 1 else 0) - ∑ j, coeffs2 j * coef j l' - ∑ s, if σ s = l' then consts s else 0
  have h := hOrderedRatio a' (fun D₀ => ?_) D
  · have e := sum_linear_relation_expand l (fun j => ψ (coeffs2 j)) (fun j l' => ψ (coef j l')) σ (fun s => ψ (consts s))
      (fun l' => D (ψ ⟨w l', hw l'⟩))
    beta_reduce at e
    simp only [a', map_sub, map_sum, map_mul, apply_ite ψ, map_one, map_zero] at h
    linear_combination h - e
  · have e := sum_linear_relation_expand l (fun j => (coeffs2 j : K₂)) (fun j l' => (coef j l' : K₂)) σ (fun s => (consts s : K₂))
      (fun l' => D₀ (w l'))
    beta_reduce at e
    have hc : ∀ l', (a' l' : K₂) = (if l' = l then 1 else 0) - ∑ j, (coeffs2 j : K₂) * coef j l' -
        ∑ s, if σ s = l' then (consts s : K₂) else 0 := by
      intro l'
      simp [a', apply_ite Subtype.val]
    simp only [hc]
    linear_combination e + hK D₀

end DifferentialRelationSpecialisation

theorem specialise_differential_relations : DifferentialRelationSpecialisation := by
  intro hFiber k _ _ r ι ρ hρ ω G homogeneous_eq_span_variable_pow E K K₀ _ _ _ _ _ _ _ _ _ _ _ m p e lam hSumZero2 o β hβ h1 h2 pt0 ζ hζ _
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨K₂, _, _, _, _, i, β₂, z', o', j₀, m', σ, A, B, hBetaTwo, hInChart, hB, hℓ, hDistEq, hinj, auxiliaryBlockCompatibility⟩ :=
    DifferentialRelationSpecialisation.exists_limit_of_approx hρ G homogeneous_eq_span_variable_pow e lam hSumZero2 hβ h1 h2 hζ
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  have hζ₂ : ω.InChart2 pt0 ζ₂ := DifferentialRelationSpecialisation.in_chart_map2 (i.restrictScalars k) hζ
  set t : Fin m' → K₂ := fun s => z' (σ s)
  set ℓ := aeval (Sum.elim ζ₂ β₂) (G.law j₀ o')
  obtain ⟨hb, -, hbSpec8⟩ := DifferentialRelationSpecialisation.exists_denominators_for_deriv_relations (E := E) β₂
  obtain ⟨hz, -, hzSpec9⟩ := DifferentialRelationSpecialisation.exists_denominators_for_deriv_relations (E := E) z'
  let coneGenerators : Set K₂ := Set.range ζ₂ ∪ Set.range β₂ ∪ Set.range z' ∪
    Set.range (fun x : Fin (r + 1) × Fin p => A x.1 x.2) ∪ Set.range (fun x : Fin (r + 1) × Fin m' => B x.1 x.2) ∪
    Set.range (fun l => (aeval β₂ (hb l))⁻¹) ∪ Set.range (fun l => (aeval z' (hz l))⁻¹) ∪ {ℓ⁻¹}
  let S : Subalgebra E K₂ := Algebra.adjoin E coneGenerators
  have hFix : ∀ x ∈ coneGenerators, x ∈ S := fun x hx => Algebra.subset_adjoin hx
  have hZetaMem7 : ∀ l, ζ₂ l ∈ S := fun l => hFix _ (by simp [coneGenerators])
  have hBetaAux2 : ∀ l, β₂ l ∈ S := fun l => hFix _ (by simp [coneGenerators])
  have hzLeS : ∀ l, z' l ∈ S := fun l => hFix _ (by simp [coneGenerators])
  have hAEstimate : ∀ l j, A l j ∈ S := fun l j => hFix _ (by simp [coneGenerators])
  have hBS : ∀ l s, B l s ∈ S := fun l s => hFix _ (by simp [coneGenerators])
  have hUniform : ∀ l, (aeval β₂ (hb l))⁻¹ ∈ S := fun l => hFix _ (by simp [coneGenerators])
  have hInvMem20 : ∀ l, (aeval z' (hz l))⁻¹ ∈ S := fun l => hFix _ (by simp [coneGenerators])
  have hEllS : ℓ⁻¹ ∈ S := hFix _ (by simp [coneGenerators])
  have hfin : coneGenerators.Finite :=
    (((((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_singleton _)
  haveI : Algebra.FiniteType E S := (Subalgebra.fg_iff_finiteType S).1 ⟨hfin.toFinset, by simp [S]⟩
  let R : Subalgebra E K₂ := (aeval (Sum.elim t ζ₂) : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E →ₐ[E] K₂).range
  have hRS : R ≤ S := by
    rintro _ ⟨F, rfl⟩
    show aeval (Sum.elim t ζ₂) F ∈ S
    induction F using MvPolynomial.induction_on with
    | C a => rw [aeval_C]; exact S.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul, aeval_X]
      refine S.mul_mem hp ?_
      rcases v with s | l
      · exact hzLeS (σ s)
      · exact hZetaMem7 l
  letI : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  haveI : IsScalarTower E R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType E R S
  obtain ⟨f, hfNeZero2, hf⟩ := hFiber R S (Subalgebra.inclusion_injective hRS)
  obtain ⟨F, hF⟩ := f.2
  have hF0 : aeval (Sum.elim t fun l => i (ζ l)) F ≠ 0 := fun h => hfNeZero2 (Subtype.ext (hF.symm.trans h))
  obtain ⟨c, hc⟩ := DifferentialRelationSpecialisation.exists_const_aeval_sum_ne_zero i t ζ F hF0
  refine ⟨aeval (Sum.elim (fun s => C (c s)) X) F, by rwa [DifferentialRelationSpecialisation.aeval_partial_left], ?_⟩
  intro L _ _ _ _ _ x hx hEvalQ2
  rw [DifferentialRelationSpecialisation.aeval_partial_left] at hEvalQ2 ⊢
  obtain ⟨φ, hφ⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := E) (Sum.elim t ζ₂)
    (Sum.elim (fun s => algebraMap E L (c s)) x)
    fun G' hG' => DifferentialRelationSpecialisation.aeval_sum_const_eq_zero_of_spec i t hinj ζ x hx c G' hG'
  have hPhiEq5 : ∀ G' : MvPolynomial (Fin m' ⊕ Fin (r + 1)) E,
      φ ((aeval (Sum.elim t ζ₂)).rangeRestrict G') = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) G' := by
    intro G'
    rw [← AlgHom.comp_apply]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v => ?_) G'
    rw [AlgHom.comp_apply, aeval_X, ← hφ v]
    congr 1
    exact Subtype.ext (by simp)
  have hFSpec : f = (aeval (Sum.elim t ζ₂)).rangeRestrict F := Subtype.ext hF.symm
  have hPhiFNe : φ f = aeval (Sum.elim (fun s => algebraMap E L (c s)) x) F := by rw [hFSpec, hPhiEq5]
  obtain ⟨ψ, hψ, hIsBigO⟩ := hf L φ.toRingHom (by show φ f ≠ 0; rw [hPhiFNe]; exact hEvalQ2)
  have hPsiRel : ∀ y : R, ψ (Subalgebra.inclusion hRS y) = φ y := fun y => RingHom.congr_fun hψ y
  let evalHom6 : S →ₐ[E] L :=
    { ψ with commutes' := fun a => (congrArg ψ (Subtype.ext rfl)).trans ((hPsiRel (algebraMap E R a)).trans (φ.commutes a)) }
  let zetaS : Fin (r + 1) → S := fun l => ⟨ζ₂ l, hZetaMem7 l⟩
  let betaS : Fin (r + 1) → S := fun l => ⟨β₂ l, hBetaAux2 l⟩
  let evalPoint2 : Fin (r + 1) → S := fun l => ⟨z' l, hzLeS l⟩
  have hEvalZeta : ∀ l, evalHom6 (zetaS l) = x l := by
    intro l
    have h := (hPsiRel ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inr l)))).trans (hPhiEq5 _)
    rw [aeval_X, Sum.elim_inr] at h
    exact (congrArg ψ (Subtype.ext (by
      show ζ₂ l = aeval (Sum.elim t ζ₂) (X (Sum.inr l))
      rw [aeval_X]; rfl))).trans h
  have hAlgebraMapEq : ∀ s, evalHom6 (evalPoint2 (σ s)) = algebraMap E L (c s) := by
    intro s
    have h := (hPsiRel ((aeval (Sum.elim t ζ₂)).rangeRestrict (X (Sum.inl s)))).trans (hPhiEq5 _)
    rw [aeval_X, Sum.elim_inl] at h
    exact (congrArg ψ (Subtype.ext (by
      show z' (σ s) = aeval (Sum.elim t ζ₂) (X (Sum.inl s))
      rw [aeval_X]; rfl))).trans h
  have tr : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      evalHom6 (aeval u (map (algebraMap k E) P)) = aeval (fun v => evalHom6 (u v)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => evalHom6 (u v)) P, SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4]
  have exists_nonzero_coeff : ∀ {σ' : Type} (u : σ' → S) (P : MvPolynomial σ' k),
      ((aeval u (map (algebraMap k E) P) : S) : K₂) = aeval (fun v => (u v : K₂)) P := fun u P => by
    rw [← aeval_map_algebraMap E (fun v => (u v : K₂)) P]
    exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 S.val u _).symm
  have hRecover : ∀ {chartIdx : Fin (r + 1)} (u : Fin (r + 1) → S), ω.InChart2 chartIdx (fun l => (u l : K₂)) →
      ω.InChart2 chartIdx (fun l => evalHom6 (u l)) := by
    intro chartIdx u hu
    refine ⟨hu.1, ?_, fun j => ?_⟩
    · show evalHom6 (u chartIdx) = 1
      rw [show u chartIdx = 1 from Subtype.ext hu.2.1, map_one]
    · rw [← tr, show aeval u (map (algebraMap k E) (ρ j)) = 0 from
        Subtype.ext ((exists_nonzero_coeff u (ρ j)).trans (hu.2.2 j)), map_zero]
  have hxc : ω.InChart2 pt0 x := by
    have h := hRecover zetaS hζ₂
    rwa [show (fun l => evalHom6 (zetaS l)) = x from funext hEvalZeta] at h
  have hbc : ω.InChart2 o (fun l => evalHom6 (betaS l)) := hRecover betaS hBetaTwo
  have hChartAux : ω.InChart2 o' (fun l => evalHom6 (evalPoint2 l)) := hRecover evalPoint2 hInChart
  have hint : ∀ {chartIdx : Fin (r + 1)} {v : Fin (r + 1) → L}, ω.InChart2 chartIdx v → Interior2 ω.Λ v :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨projectiveNumerator, hpx⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hxc.2.2 (hint hxc)
  obtain ⟨pb, hpb⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hbc.2.2 (hint hbc)
  let uS : Fin (r + 1) ⊕ Fin (r + 1) → S := Sum.elim zetaS betaS
  have hScaleBound7 : (fun v => (uS v : K₂)) = Sum.elim ζ₂ β₂ := funext fun v => by cases v <;> rfl
  have hLogLeL : (fun v => evalHom6 (uS v)) = Sum.elim x fun l => evalHom6 (betaS l) :=
    funext fun v => by cases v <;> simp [uS, hEvalZeta]
  let lawS : Fin (r + 1) → S := fun l => aeval uS (map (algebraMap k E) (G.law j₀ l))
  have hLawSpec : ∀ l, (lawS l : K₂) = aeval (Sum.elim ζ₂ β₂) (G.law j₀ l) := fun l => by
    rw [exists_nonzero_coeff, hScaleBound7]
  have hEvalLaw : ∀ l, evalHom6 (lawS l) = aeval (Sum.elim x fun l => evalHom6 (betaS l)) (G.law j₀ l) := fun l => by
    rw [tr, hLogLeL]
  have hExpand : evalHom6 (lawS o') ≠ 0 :=
    DifferentialRelationSpecialisation.map_ne_zero_of_inv_mem evalHom6 (lawS o') (by rw [hLawSpec]; exact hEllS) (by rw [hLawSpec]; exact hℓ)
  have hLawMul : ∀ l, evalHom6 (evalPoint2 l) * evalHom6 (lawS o') = evalHom6 (lawS l) := fun l => by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hLawSpec, hLawSpec]
    exact hDistEq l
  have hsub := G.sound L projectiveNumerator pb x _ hpx hpb j₀ o' (by rw [← hEvalLaw]; exact hExpand)
  have hη : ((G.group L).sub projectiveNumerator pb).Has2 fun l => evalHom6 (evalPoint2 l) := by
    have h := hsub.smul (inv_ne_zero hExpand)
    convert h using 1
    funext l
    show evalHom6 (evalPoint2 l) = (evalHom6 (lawS o'))⁻¹ * aeval (Sum.elim x fun l => evalHom6 (betaS l)) (G.law j₀ l)
    rw [← hEvalLaw, ← hLawMul l, mul_comm (evalHom6 (evalPoint2 l)), ← mul_assoc, inv_mul_cancel₀ hExpand, one_mul]
  have hEntry5 : ∀ (D : Derivation E L L) a, ω.value2 a o' (fun l => evalHom6 (evalPoint2 l)) D =
      ω.value2 a pt0 x D - ω.value2 a o (fun l => evalHom6 (betaS l)) D :=
    fun D a => G.invariant L projectiveNumerator pb x _ _ pt0 o o' hpx hpb hη hxc hbc hChartAux a (D.restrictScalars k)
  have hbL : ∀ (D : Derivation E L L) j, ∑ a, lam j a • ω.value2 a o (fun l => evalHom6 (betaS l)) D = 0 := by
    intro D j
    have hs := hbSpec8 S hBetaAux2 hUniform
      (fun l => ∑ a, lam j a • aeval betaS (map (algebraMap k E) (ω.c a o l))) (fun D₀ => ?_) L evalHom6 D
    · rw [DifferentialRelationSpecialisation.sum_value_eq_sum_deriv]
      simp only [map_sum, map_smul, tr] at hs
      exact hs
    · have h := hB D₀ j
      rw [DifferentialRelationSpecialisation.sum_value_eq_sum_deriv] at h
      simpa [exists_nonzero_coeff, betaS] using h
  have hGenMem : ∀ (D : Derivation E L L) l, D (evalHom6 (evalPoint2 l)) = ∑ j, evalHom6 ⟨A l j, hAEstimate l j⟩ *
      ∑ a, lam j a • ω.value2 a o' (fun l => evalHom6 (evalPoint2 l)) D + ∑ s, evalHom6 ⟨B l s, hBS l s⟩ * D (evalHom6 (evalPoint2 (σ s))) := by
    intro D l
    let partialS : Fin p → Fin (r + 1) → S := fun j l' =>
      ∑ a, lam j a • aeval evalPoint2 (map (algebraMap k E) (ω.c a o' l'))
    have h := DifferentialRelationSpecialisation.transfer_derivative_identity S evalHom6 z' hzLeS (fun a' ha' D => hzSpec9 S hzLeS hInvMem20 a' ha' L evalHom6 D) l
      (fun j => ⟨A l j, hAEstimate l j⟩) partialS σ (fun s => ⟨B l s, hBS l s⟩) (fun D₀ => ?_) D
    · simp only [partialS, map_sum, map_smul, tr] at h
      simp only [DifferentialRelationSpecialisation.sum_value_eq_sum_deriv]
      exact h
    · rw [auxiliaryBlockCompatibility D₀ l]
      simp only [partialS, DifferentialRelationSpecialisation.sum_value_eq_sum_deriv, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, exists_nonzero_coeff]
      rfl
  refine ⟨o', fun l => evalHom6 (evalPoint2 l), hChartAux, fun O hE hXIntegral hMemO2 l => ?_, fun D => ⟨fun j => ?_, fun hD l => ?_⟩⟩
  · refine hIsBigO O (fun y => ?_) ?_ (evalPoint2 l)
    · obtain ⟨G', hG'⟩ := y.2
      have hy : y = (aeval (Sum.elim t ζ₂)).rangeRestrict G' := Subtype.ext hG'.symm
      show φ y ∈ O
      rw [hy, hPhiEq5]
      exact DifferentialRelationSpecialisation.aeval_mem_valuation_subring3 O hE _ (fun v => by rcases v with s | l'; exacts [hE (c s), hXIntegral l']) G'
    · show (φ f)⁻¹ ∈ O
      rw [hPhiFNe]
      exact hMemO2
  · simp only [hEntry5, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
  · have hθ : ∀ j, ∑ a, lam j a • ω.value2 a o' (fun l => evalHom6 (evalPoint2 l)) D = 0 := fun j => by
      simp only [hEntry5, smul_sub, Finset.sum_sub_distrib, hbL D j, sub_zero]
      exact hD j
    have hPos12 : ∀ s, D (evalHom6 (evalPoint2 (σ s))) = 0 := fun s => by rw [hAlgebraMapEq s]; exact D.map_algebraMap _
    show D (evalHom6 (evalPoint2 l)) = 0
    rw [hGenMem D l]
    simp [hθ, hPos12]

end ArithmeticResults.LogCotangent2
