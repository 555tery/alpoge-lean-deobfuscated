/- Reading edition
Builds a Witt-vector perturbation family with weights bounded by an explicit model
constant, shows that constant is at most 6g+6, and dominates it by the lifted growth
function.
-/

import P.ExplicitBounds.P.PowerSumAndLabelReductionStatements
import P.ExplicitBounds.P.PolynomialEncodingHeightBounds
import P.ExplicitBounds.F.FilteredWittPerturbationLifting

noncomputable section
namespace ArithBounds.EffectiveChain

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial WittPerturbations Construction6

theorem perturbation_family_exists (hfix : FilteredApproximateFixedPoint)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : FrameSpecialization γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : satisfiesFrameIdentities 𝓜 I) (hC : hasRootAndInverseRepresentatives 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type)
    [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n)
    (hc : vanishesOnIdeal I c) :
    ∃ ρ : CoordinateFamily p Φ (CoordPolynomial (TruncWittPoly K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ weightAtMost p _ K 1 (coordinateDegreeBound 𝓜 * indexWeight p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : CoordinateFamily p (Fin s) A) (Θ : WittVector p A)
        (v : CoordinateFamily p Φ A), IsFrameSolution 𝓜
            (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : WittMultiIndex fun _ : Fin s => n, t ≤ indexWeight p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (theta3 : WittVector p A) (v' : CoordinateFamily p Φ A),
          IsFrameSolution 𝓜
              (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) theta3 v' ∧
          ∀ f, coeffsAgreeBelow n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, hfbFix, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set wittVars := weightFiltration p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have hFiltMono : Monotone wittVars.F := WittAuxiliary.weightFiltration_monotone _
  set v₀ : CoordinateFamily p Φ (TruncWittPoly K (m + 1) Φ) := wittVariables p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (TruncWittPoly K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (TruncWittPoly K (m + 1) Φ)) (c g) with hOffsetEq
  have hv₀ : ∀ f, v₀ f ∈ (wittDegreeFiltration2 wittVars m).F 1 := fun f =>
    (genericWitt_degreeBound (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).of_eq2
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (wittDegreeFiltration2 wittVars m).F 1 := fun g =>
    witt_degree_filtration_mono hFiltMono m zero_le_one (WittAuxiliary.HasWittDegreeBound.constantLift (S :=
        TruncWittPoly K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact WittAuxiliary.C_mem_weightFiltration _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (wittDegreeFiltration2 wittVars m).F 1 := fun i => hv₀ _
  have hDiffMem : v₀ fa - v₀ fa' ∈ (wittDegreeFiltration2 wittVars m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have hPolyFilt : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (TruncWittPoly K (m + 1) Φ)),
      N ∈ (coeffFiltration (wittDegreeFiltration2 wittVars m) 0).F (correctionDegreeBound 𝓜) →
        ∀ a, WittAuxiliary.HasWittDegreeBound wittVars (correctionDegreeBound 𝓜) m (N.coeff a) := fun N hN a => by
    have := mem_coeff_filtration_iff2.1 hN a
    rwa [AddMonoidHom.zero_apply, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (TruncWittPoly K (m + 1) Φ) Unit (Fin s) wittVars m (correctionDegreeBound 𝓜) t
    (fun _ => rootCorrection 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ hfbFix)) hFiltMono
    (fun _ => hPolyFilt _ (root_correction_mem_filtration 𝓜 (wittDegreeFiltration2 wittVars m)
        (witt_degree_filtration_mono hFiltMono m) hc₀ hT₀ hDiffMem
      (hv₀ hfbFix)))
    (fun _ a ha => root_correction_mem_remainder_ideal 𝓜 _ _ _ _ a ha)
  obtain ⟨η', hEtaFix⟩ := hfix p (TruncWittPoly K (m + 1) Φ) Unit (Fin s) wittVars m (correctionDegreeBound 𝓜) t
    (fun _ => inverseCorrection 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) hFiltMono
    (fun _ => hPolyFilt _ (inverse_correction_mem_filtration 𝓜 (wittDegreeFiltration2 wittVars m)
        (witt_degree_filtration_mono hFiltMono m) hc₀ hT₀
      (hv₀ fb)))
    (fun _ a ha => inverse_correction_mem_remainder_ideal 𝓜 _ _ _ a ha)
  set unitWittVars := wittVariables p (fun _ : Fin s => m + 1) (TruncWittPoly K (m + 1) Φ) with hCoordsEq
  set baseChangeHom : WittVector p (TruncWittPoly K (m + 1) Φ) →+*
      WittVector p (CoordPolynomial (TruncWittPoly K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with hCoordEq14
  set ρ : CoordinateFamily p Φ (CoordPolynomial (TruncWittPoly K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f =>
    rho2 𝓜 (baseChangeHom ∘ c₀) (fun i => baseChangeHom (v₀ (𝓜.fr 𝓜.root i))) (baseChangeHom (v₀ fa - v₀ fa'))
      (baseChangeHom (v₀ fb)) (baseChangeHom ∘ v₀) unitWittVars (η ()) (η' ()) f with hRhoDef2
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := coeffFiltration wittVars ((2 * (correctionDegreeBound 𝓜 : ℤ)) •
      Finsupp.weight (wittCoordWeight3 p : CoordIndex (fun _ : Fin s => m + 1) → ℤ))
    have hΨ : Monotone Ψ.F := coeff_filtration_mono hFiltMono _
    have hC' : ∀ {w γ'}, w ∈ (wittDegreeFiltration2 wittVars m).F γ' → baseChangeHom w ∈ (wittDegreeFiltration2 Ψ m).F γ' :=
        fun hw j hj => by
      change (baseChangeHom _).coeff j ∈ Ψ.F _
      rw [hCoordEq14, WittVector.map_coeff]; exact const_mem_coeff_filtration _ (hw j hj)
    have hUnitCoordMem : ∀ i, unitWittVars i ∈ (wittDegreeFiltration2 Ψ m).F 0 := fun i j hj => by
      have h : (unitWittVars i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [hCoordsEq, wittVariables, hj]
      change (unitWittVars i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      refine hΨ (neg_nonpos.2 ?_) (X_mem_coeff_filtration _ (neg_add_cancel _))
      rw [AddMonoidHom.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (witt_weight_nonneg _)
    have hZetaFilt2 : ∀ ζ : CoordinateFamily p Unit (CoordPolynomial (TruncWittPoly K (m + 1) Φ) fun _ : Fin s => m + 1),
        (∀ j ≤ m, ∀ J,
          ((ζ ()).coeff j).coeff J ∈ wittVars.F (2 * (correctionDegreeBound 𝓜 : ℤ) * ∑ k, (slotDegree p J k : ℤ))) →
          ζ () ∈ (wittDegreeFiltration2 Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (slotDegree p J k : ℤ)) = Finsupp.weight (wittCoordWeight3 p) J :=
        (perturbation_weight_eq_sum_slot_degree J).symm
      have := h j hj J
      rw [hs] at this
      simpa using this
    have hRhoMem : ∀ f, ρ f ∈ (wittDegreeFiltration2 Ψ m).F (1 + (combinedTotalDegree (𝓜.el f) + 1)) := fun f =>
      rho_mem_filtration 𝓜 (wittDegreeFiltration2 Ψ m) (witt_degree_filtration_mono hΨ m) (fun g => hC' (hc₀ g))
        (fun i => hC' (hT₀ i)) (hC' hDiffMem) (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) hUnitCoordMem
        (hZetaFilt2 η fun j hj => (hη () j hj).2.1) (hZetaFilt2 η' fun j hj => (hEtaFix () j hj).2.1) f
    set G := negativeWittWeightFiltration p (TruncWittPoly K (m + 1) Φ) (Fin s) (m + 1) with hGDef
    have htop : ∀ w, w ∈ (wittDegreeFiltration2 (p := p) G m).F 0 := fun w j _ => by
      simpa using mem_negative_witt_filtration_zero (w.coeff j)
    set shiftedFiltration := filtrationIdeal (wittDegreeFiltration2 G m) htop (-1)
    have hUnitCoordShifted : ∀ i, unitWittVars i ∈ shiftedFiltration := fun i j hj => witt_variables_coeff_mem_neg_filtration i hj
    have hZetaFilt : ∀ ζ : CoordinateFamily p Unit (CoordPolynomial (TruncWittPoly K (m + 1) Φ) fun _ : Fin s => m + 1),
        (∀ j ≤ m, (ζ ()).coeff j ∈
          weightAtLeast p (fun _ : Fin s => m + 1) (TruncWittPoly K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ shiftedFiltration := fun ζ h j hj => mem_neg_filtration_of_weight_at_least (h j hj)
    have hRhoShifted : ∀ f, ρ f ∈ shiftedFiltration := fun f => rho_mem_ideal 𝓜 shiftedFiltration _ _ _ _ _ hUnitCoordShifted
      (hZetaFilt η fun j hj => (hη () j hj).1) (hZetaFilt η' fun j hj => (hEtaFix () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support,
        ((p ^ j : ℕ) : ℤ) ≤ Finsupp.weight (wittCoordWeight3 p) a := by
      have h1 := hRhoShifted f j hj'
      have h2 : (ρ f).coeff j ∈ (WittAuxiliary.weightFiltration2 (TruncWittPoly K (m + 1) Φ)
          fun v : CoordIndex (fun _ : Fin s => m + 1) => -wittCoordWeight3 p v).F (-((p ^ j : ℕ) : ℤ)) := by
        simpa [hGDef, negativeWittWeightFiltration] using h1
      intro a ha
      have h3 := WittAuxiliary.mem_weightFiltration_iff.1 h2 a ha
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib,
        neg_le_neg_iff] at h3
      simpa [Finsupp.weight_apply, Finsupp.sum] using h3
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases hIndexJ : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 hIndexJ]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ Finsupp.weight (wittCoordWeight3 p) J := hG J hIndexJ
      have hWeightLeSup : (combinedTotalDegree (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => combinedTotalDegree (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => combinedTotalDegree (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          wittVars.F ((coordinateDegreeBound 𝓜 : ℤ) * Finsupp.weight (wittCoordWeight3 p) J) := by
        refine hFiltMono ?_ (hRhoMem f j hj' J)
        push_cast at hw ⊢
        simp only [coordinateDegreeBound, Pi.smul_apply, smul_eq_mul]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (combinedTotalDegree (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right
          (by linarith : (combinedTotalDegree (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => combinedTotalDegree (𝓜.el f) : ℕ) : ℤ) + 2)
          (witt_weight_nonneg (p := p) J)
        nlinarith
      have hWeightMem := WittAuxiliary.mem_weightFiltration_iff.1 hmem
      rw [weightAtMost, mem_restrictSupport_iff]
      intro a ha
      have h1 : (Finsupp.weight (scaledCoordWeight p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          coordinateDegreeBound 𝓜 * (Finsupp.weight (wittCoordWeight3 p) J : ℝ) := by
        have hc : Finsupp.weight (fun v => (scaledCoordWeight p (m + 1) (Finset.univ : Finset Φ) v : ℤ)) a =
            (Finsupp.weight (scaledCoordWeight p (m + 1) (Finset.univ : Finset Φ)) a : ℤ) := by
          simp [Finsupp.weight_apply, Finsupp.sum]
        exact_mod_cast hc.symm.le.trans (hWeightMem a (Finset.mem_coe.1 ha))
      have h2 := scaled_weight_eq_index_weight_mul (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      rw [show indicatorWeight2 (Finset.univ : Finset Φ) = 1 from funext fun l => by simp [indicatorWeight2]] at h2
      change indexWeight p 1 a ≤ (coordinateDegreeBound 𝓜 : ℝ) * indexWeight p 1 J
      refine le_of_mul_le_mul_right ?_ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (m + 1))
      rw [← h2, mul_assoc, index_weight_mul_pow_eq, mul_comm (p : ℝ), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg p)
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set mappedCoeffs : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with hCombinedEq2
    set evalHom : TruncWittPoly K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with hEvalEq28
    set E : (CoordPolynomial (TruncWittPoly K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom evalHom fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have hCombinedOffset : vanishesOnIdeal I mappedCoeffs := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, hInvAux, -, -⟩ := hH (WittVector p A) mappedCoeffs T Θ v hCombinedOffset hP.1 hP.2.1 hP.2.2
    obtain ⟨hCompat, hb, he⟩ := hC (WittVector p A) mappedCoeffs T Θ v hCombinedOffset hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (baseChangeHom w) = WittVector.map evalHom w := fun w =>
      WittVector.ext fun j => by simp [hE, hCoordEq14, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map evalHom (c₀ g) = mappedCoeffs g := fun g =>
      WittVector.ext fun j => by simp [hOffsetEq, hCombinedEq2, hEvalEq28, WittVector.map_coeff]
    have hTraceV : ∀ f, tr (WittVector.map evalHom (v₀ f)) = tr (v f) := fun f =>
      truncate_map_ev_genericWitt (K := K) (dep := fun _ : Φ => m + 1) v f
    have hTraceUnitCoord : ∀ i, tr (WittVector.map E (unitWittVars i)) = tr (ε i) := fun i =>
      truncate_map_eval_witt_variables evalHom ε i
    have hTraceDiff : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, hCompat]
    have hEvalVanish : ∀ P ∈ weightAtLeast p (fun _ : Fin s => m + 1) (TruncWittPoly K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J hIndexJ => ?_
      have hWeightBound : (t : ℝ) ≤ indexWeight p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 hIndexJ)
      have h0 := hε J hWeightBound
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have hCoeffNilpotent : ∀ x : CoordIndex (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      is_nilpotent_coeff_of_high_weight_vanish (K := K) ε hε
    have hPolyEval : ∀ P : CoordPolynomial (TruncWittPoly K (m + 1) Φ) (fun _ : Fin s => m + 1),
        (∀ a ∈ P.support, a ≠ 0) → IsNilpotent (E P) := fun P hP => by
      have hMemSpanX : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (hCoeffNilpotent x)
      exact mem_nilradical.1 (hle hMemSpanX)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hEtaNilpotent : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine hPolyEval _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have hWeightZero : indexWeight p 1 (0 : WittMultiIndex fun _ : Fin s => m + 1) = 0 := by simp [indexWeight]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, hWeightZero] at h
      linarith
    have hZetaTrace : ∀ (ζ : CoordinateFamily p Unit (CoordPolynomial (TruncWittPoly K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (TruncWittPoly K (m + 1) Φ))),
        (∀ j ≤ m,
          (ζ () - eval₂ baseChangeHom (Sum.elim ζ unitWittVars) N).coeff j ∈ weightAtLeast p _ (TruncWittPoly K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp baseChangeHom)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ unitWittVars i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ baseChangeHom (Sum.elim ζ unitWittVars) N)) = tr 0 :=
          WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact hEvalVanish _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have hTraceEta : tr (WittVector.map E (η ())) = tr (-v hfbFix *
        (evalAtRoot mappedCoeffs (fun i => T i + ε i) (Θ + WittVector.map E (η ())) 𝓜.W -
          evalAtRoot mappedCoeffs T Θ 𝓜.W -
          evalAtRoot mappedCoeffs T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [hZetaTrace η _ fun j hj => (hη () j hj).2.2, eval_root_correction]
      simp only [map_mul, map_neg, map_sub, map_add, map_eval_poly, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, hTraceV, hTraceUnitCoord, hInvAux, hTraceDiff]
    have hTraceEtaPrime : tr (WittVector.map E (η' ())) = tr (-v fb *
        (evalParamsAndVars mappedCoeffs (fun i => T i + ε i) 𝓜.dl - evalParamsAndVars mappedCoeffs T 𝓜.dl) *
          (v fb + WittVector.map E (η' ()))) := by
      rw [hZetaTrace η' _ fun j hj => (hEtaFix () j hj).2.2, eval_inverse_correction]
      simp only [map_mul, map_neg, map_sub, map_add, map_eval_mv_polynomial, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, hTraceV, hTraceUnitCoord, hInvAux]
    have hTraceRho : ∀ f, tr (WittVector.map E (ρ f)) = tr (rho2 𝓜 mappedCoeffs T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [hRhoDef2, map_rho, Function.comp_def, s1, s2, hTraceV, hTraceUnitCoord, hInvAux, map_sub, hTraceDiff]
    obtain ⟨theta3, v', hP', hPointAux⟩ := exists_perturbed_witt_solution 𝓜 m fb hfbFix hP hinv hb he
      (fun i => hCoeffNilpotent ⟨(i, 0), Nat.succ_pos m⟩) hEtaNilpotent hTraceEta hTraceEtaPrime
    refine ⟨theta3, v', hP', fun f => ?_⟩
    have h := hPointAux f
    rw [agree_iff_truncate_eq] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, hTraceRho]

private theorem weight_le_of_univariate_bound {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : ArithmeticCore.V.Vojta.UnivariateCoefficientBound g a) :
    combinedTotalDegree a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem weight_derivative_le_of_univariate_bound {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : ArithmeticCore.V.Vojta.UnivariateCoefficientBound g a) :
    combinedTotalDegree (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have hCoeffNeZero : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero hCoeffNeZero
    have h3 := h.1
    omega

theorem perturbation_constant_le_linear {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : FrameSpecialization γ s Φ B} (h : frameSpecializationBounded g 𝓜) :
    coordinateDegreeBound 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, hDegBound, -⟩ := h
  have he : Finset.univ.sup (fun f => combinedTotalDegree (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => weight_le_of_univariate_bound (hDegBound f)
  have hf : correctionDegreeBound 𝓜 ≤ 2 * g + 2 := by
    have := weight_le_of_univariate_bound hW
    have := weight_derivative_le_of_univariate_bound hW
    have := hdl.1
    simp only [correctionDegreeBound]
    omega
  simp only [coordinateDegreeBound]
  omega

private theorem linear_le_lift {G G' : ℕ → ℕ} (hG : ArithmeticCore.V.Vojta.Lift G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  have h1 := GrowthEstimates3.add_two_sq_le_growth_function hG.1 g
  have h2 := GrowthEstimates3.add_two_sq_le_growth_function hG.1 (G g)
  have h3 := GrowthEstimates3.iterate_le_iterate_of_le2 hG.1 g (by norm_num : 2 ≤ 99)
  nlinarith [hG.2 g, show G^[2] g = G (G g) from rfl]

theorem perturbation_statement_holds : perturbation_holds := by
  intro hfix _ G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨coordinateDegreeBound 𝓜, (perturbation_constant_le_linear hB).trans (linear_le_lift hG g),
    perturbation_family_exists hfix 𝓜 I hH hC⟩

end ArithBounds.EffectiveChain
