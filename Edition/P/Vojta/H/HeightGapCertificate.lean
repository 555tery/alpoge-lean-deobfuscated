/- Reading edition
Combines an iterated growth domination bound with a mean comparison estimate to construct
a certificate that separates heights at points supported in a given region.
-/

import P.Vojta.H.HeightGapIntegralityCertificates
import P.Vojta.F.FiniteScalarWitnessesForIntegrality
import P.Vojta.M.MaximumPoleOrdersAndValuationSuprema

noncomputable section
namespace ArithmeticCore.Vojta
open ValuedFunctionFields ValuationHeights2
open scoped NNReal Classical IntermediateField

theorem height_gap_certificate_holds : heightGapCertificateStatement := by
  intro uniformThetaSelfBound DominatesAckIterates hComparison32 L Ω _ _ _ τ hB r x hSupp3 hlt
  have growthProp := DominatesAckIterates.mean L Ω τ hB
  haveI := hB.char
  haveI : CharZero Ω := (RingHom.charZero_iff (algebraMap L Ω).injective).1 hB.char
  obtain ⟨N, -, hxFamily, -⟩ := growthProp.level bottomStage ((Finset.range (2 * r)).image x)
  have hmem : ∀ i, i < 2 * r → x i ∈ N.1 := fun i hi =>
    hxFamily _ (Finset.mem_image_of_mem x (Finset.mem_range.2 hi))
  have hTauEq : τ ∈ N.1 := N.1.algebraMap_mem ⟨τ, IntermediateField.mem_adjoin_simple_self L τ⟩
  obtain ⟨hReduction, π, -, -, hValEq, hIntegralZero, -⟩ := growthProp.slot_optional_label_card_le N
  haveI := hReduction
  obtain ⟨boxAverage, hsN⟩ : ∃ boxAverage : Fin r → N.1, ∀ i, (boxAverage i : Ω) = x (2 * (i : ℕ)) :=
    ⟨fun i => ⟨x (2 * (i : ℕ)), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨isTerm_nat_binary, htReal2⟩ : ∃ isTerm_nat_binary : Fin r → N.1, ∀ i, (isTerm_nat_binary i : Ω) = x (2 * (i : ℕ) + 1) :=
    ⟨fun i => ⟨x (2 * (i : ℕ) + 1), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨tauN, hTauCoe⟩ : ∃ tauN : N.1, (tauN : Ω) = τ := ⟨⟨τ, hTauEq⟩, rfl⟩
  have hTauNonneg : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have hTauNNe : tauN ≠ 0 := fun h => hTauNonneg (by rw [← hTauCoe, h]; rfl)
  have hs : ∃ i, boxAverage i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := hSupp3.1
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := hsN ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  have ht : ∃ i, isTerm_nat_binary i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := hSupp3.2
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := htReal2 ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  obtain ⟨ThetaConjugation, hDs⟩ : ∃ D : Divisor2 L N.1, ∀ P, D P = maxPoleOrder boxAverage hs P :=
    ⟨Finsupp.ofSupportFinite _ (finite_support_max_pole_order (k := L) uniformThetaSelfBound boxAverage hs), fun P => rfl⟩
  obtain ⟨Datum2, hDNe⟩ : ∃ D : Divisor2 L N.1, ∀ P, D P = maxPoleOrder isTerm_nat_binary ht P :=
    ⟨Finsupp.ofSupportFinite _ (finite_support_max_pole_order (k := L) uniformThetaSelfBound isTerm_nat_binary ht), fun P => rfl⟩
  have hpτ : (Function.support fun P : Place5 L N.1 => max 0 (-P.order3 tauN)).Finite :=
    (uniformThetaSelfBound.finiteSupport2 L N.1 tauN hTauNNe).subset fun P hP h0 => hP (by simp [h0])
  obtain ⟨auxDivisor, hPWeight⟩ : ∃ D : Divisor2 L N.1, ∀ P, D P = max 0 (-P.order3 tauN) :=
    ⟨Finsupp.ofSupportFinite _ hpτ, fun P => rfl⟩
  have hfr : (0 : ℝ) < Module.finrank L⟮τ⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hlm : ∀ (a : Fin r → N.1) (h : ∃ i, a i ≠ 0) (D : Divisor2 L N.1), (∀ P, D P = maxPoleOrder a h P) →
      logSupFirstMoment L τ (fun i => (a i : Ω)) = (D.indexWeight : ℝ) / Module.finrank L⟮τ⟯ N.1 := by
    intro a h D hD
    obtain ⟨ψ, hψ, hψs⟩ := exists_real_finsupp_preserving_sum D
    have e : (fun b : NormalizedPlace L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = fun b => ψ (π b) * b.positiveOrderInf N :=
      funext fun b => by rw [hψ, hD]; exact log_sup_eq_max_pole_order_mul growthProp N π hValEq a h b
    show mean2 (fun b : NormalizedPlace L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = _
    rw [e, (hIntegralZero ψ).2, hψs]
    rfl
  have hNegS : (fun i : Fin r => x (2 * (i : ℕ))) = fun i => (boxAverage i : Ω) := funext fun i => (hsN i).symm
  have intervalProjection2 : (fun i : Fin r => x (2 * (i : ℕ) + 1)) = fun i => (isTerm_nat_binary i : Ω) := funext fun i => (htReal2 i).symm
  rw [hNegS, intervalProjection2, hlm boxAverage hs ThetaConjugation hDs, hlm isTerm_nat_binary ht Datum2 hDNe] at hlt
  have hdeg : ThetaConjugation.indexWeight < Datum2.indexWeight := by
    have := (div_lt_div_iff_of_pos_right hfr).1 hlt
    exact_mod_cast this
  obtain ⟨n, hn1, hn'⟩ : ∃ n : ℕ, 1 ≤ n ∧ auxDivisor.indexWeight + 2 * (genus2 L N.1 : ℤ) + 3 ≤ (n : ℤ) :=
    ⟨(auxDivisor.indexWeight + 2 * (genus2 L N.1 : ℤ) + 2).toNat + 1, by omega, by
      have := Int.self_le_toNat (auxDivisor.indexWeight + 2 * (genus2 L N.1 : ℤ) + 2); push_cast; linarith⟩
  obtain ⟨E, hE⟩ : ∃ E : Divisor2 L N.1, ∀ P, E P = n * Datum2 P - n * ThetaConjugation P - auxDivisor P :=
    ⟨n • Datum2 - n • ThetaConjugation - auxDivisor, fun P => by simp⟩
  have hWeightEq11 : E.indexWeight = n * Datum2.indexWeight - n * ThetaConjugation.indexWeight - auxDivisor.indexWeight := by
    unfold Divisor2.indexWeight
    have hsub : ∀ D ∈ [E, Datum2, ThetaConjugation, auxDivisor], D.support ⊆ ThetaConjugation.support ∪ Datum2.support ∪ auxDivisor.support ∪ E.support := by
      intro D hD P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [hP]
    rw [finsupp_sum_eq_sum_of_support_subset E (hsub E (by simp)), finsupp_sum_eq_sum_of_support_subset Datum2 (hsub Datum2 (by simp)), finsupp_sum_eq_sum_of_support_subset ThetaConjugation (hsub ThetaConjugation (by simp)),
      finsupp_sum_eq_sum_of_support_subset auxDivisor (hsub auxDivisor (by simp))]
    simp only [hE, Finset.sum_sub_distrib, Finset.mul_sum]
  have hLowerBound22 : 2 * (genus2 L N.1 : ℤ) + 3 ≤ E.indexWeight := by
    rw [hWeightEq11]
    have h1 : ThetaConjugation.indexWeight + 1 ≤ Datum2.indexWeight := hdeg
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (sub_nonneg.2 h1)]
  have hLocalAux2 := uniformThetaSelfBound.weightData L N.1 E (by linarith)
  have hNonzero : riemannRochSpace2 L E ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hLocalAux2
    push_cast at hLocalAux2
    linarith
  obtain ⟨f, hFunctionMem, hfNeZero2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNonzero
  have hfo := (uniformThetaSelfBound.spaceMono L N.1 E f).1 hFunctionMem
  have hint : ∀ (l i : Fin r) (e : ℕ), e ≤ 1 → x (2 * (l : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure (Set.range (algebraMap L Ω) ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (l : ℕ) + 1)))
        ((f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n) := by
    intro l i e he hLe3
    have htl' : isTerm_nat_binary l ≠ 0 := fun h0 => hLe3 (by rw [← htReal2 l, h0]; rfl)
    rw [← mem_integralClosure_iff, ← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset,
      Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hy : algebraMap N.1 Ω (f * boxAverage i ^ n * tauN ^ e / isTerm_nat_binary l ^ n) =
        (f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow]
      show (f : Ω) * (boxAverage i : Ω) ^ n * (tauN : Ω) ^ e / (isTerm_nat_binary l : Ω) ^ n = _
      rw [hsN i, htReal2 l, hTauCoe]
    rw [← hy]
    show algebraMap N.1 Ω (f * boxAverage i ^ n * tauN ^ e / isTerm_nat_binary l ^ n) ∈ V
    rw [← ValuationSubring.mem_comap]
    by_cases hW : V.comap (algebraMap N.1 Ω) = ⊤
    · rw [hW]
      exact ValuationSubring.mem_top _
    have hk : ∀ c : L, algebraMap L N.1 c ∈ V.comap (algebraMap N.1 Ω) := fun c => by
      rw [ValuationSubring.mem_comap]
      have e : algebraMap N.1 Ω (algebraMap L N.1 c) = algebraMap L Ω c := rfl
      rw [e]
      exact hV (Or.inl ⟨c, rfl⟩)
    let P : Place5 L N.1 := ⟨V.comap (algebraMap N.1 Ω), hk, hW⟩
    show f * boxAverage i ^ n * tauN ^ e / isTerm_nat_binary l ^ n ∈ P.R
    rw [uniformThetaSelfBound.hMemIff L N.1 P]
    unfold Place5.OrderAtLeast3
    by_cases hsi : boxAverage i = 0
    · left
      rw [hsi, zero_pow (by omega), mul_zero, zero_mul, zero_div]
    right
    have hwAux7 : ∀ j, isTerm_nat_binary j ≠ 0 → P.order3 (isTerm_nat_binary l) ≤ P.order3 (isTerm_nat_binary j) := by
      intro j hj
      have hMemRange3 : isTerm_nat_binary j / isTerm_nat_binary l ∈ P.R := by
        show isTerm_nat_binary j / isTerm_nat_binary l ∈ V.comap (algebraMap N.1 Ω)
        rw [ValuationSubring.mem_comap, map_div₀]
        have := hV (Or.inr ⟨j, rfl⟩)
        beta_reduce at this
        show (isTerm_nat_binary j : Ω) / (isTerm_nat_binary l : Ω) ∈ V
        rw [htReal2 j, htReal2 l]
        exact this
      have hControl4 := (uniformThetaSelfBound.hMemIff L N.1 P _).1 hMemRange3
      unfold Place5.OrderAtLeast3 at hControl4
      rcases hControl4 with h0 | h0
      · exact absurd h0 (div_ne_zero hj htl')
      · rw [ord_div3 uniformThetaSelfBound P hj htl'] at h0
        linarith
    have hFrameEstimate : f * boxAverage i ^ n ≠ 0 := mul_ne_zero hfNeZero2 (pow_ne_zero _ hsi)
    have hnum : f * boxAverage i ^ n * tauN ^ e ≠ 0 := mul_ne_zero hFrameEstimate (pow_ne_zero _ hTauNNe)
    rw [ord_div3 uniformThetaSelfBound P hnum (pow_ne_zero _ htl'), ord_mul6 uniformThetaSelfBound P hFrameEstimate (pow_ne_zero _ hTauNNe),
      ord_mul6 uniformThetaSelfBound P hfNeZero2 (pow_ne_zero _ hsi), ord_pow4 uniformThetaSelfBound P hsi, ord_pow4 uniformThetaSelfBound P hTauNNe, ord_pow4 uniformThetaSelfBound P htl']
    have h1 := hfo P
    unfold Place5.OrderAtLeast3 at h1
    rcases h1 with h1 | h1
    · exact absurd h1 hfNeZero2
    rw [hE, hDs, hDNe, hPWeight] at h1
    have h2 := neg_order_le_max_pole_order boxAverage hs P hsi
    have h3 : maxPoleOrder isTerm_nat_binary ht P ≤ -P.order3 (isTerm_nat_binary l) := max_pole_order_le isTerm_nat_binary ht P fun j hj => by
      have := hwAux7 j hj
      linarith
    have h4 : 0 ≤ max 0 (-P.order3 tauN) + (e : ℤ) * P.order3 tauN := by
      have hm1 := le_max_left (0 : ℤ) (-P.order3 tauN)
      have hHalfBound := le_max_right (0 : ℤ) (-P.order3 tauN)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
      · push_cast; linarith
      · push_cast; linarith
    have h5 : (0 : ℤ) ≤ n * (maxPoleOrder boxAverage hs P + P.order3 (boxAverage i)) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have h6 : (0 : ℤ) ≤ n * (-P.order3 (isTerm_nat_binary l) - maxPoleOrder isTerm_nat_binary ht P) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hG : ∀ T : Fin r × Fin r × Fin 2, ∃ G : List L, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure ((algebraMap L Ω) '' {a | a ∈ G} ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (T.1 : ℕ) + 1)))
        ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n) := by
    intro T
    by_cases hLe3 : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨[], fun h => absurd hLe3 h⟩
    · obtain ⟨G, hG⟩ := exists_scalar_list_of_integral _ (hint T.1 T.2.1 T.2.2 (by have := T.2.2.2; omega) hLe3)
      exact ⟨G, fun _ => hG⟩
  choose G hIntegrable using hG
  obtain ⟨generators5, hProd6⟩ : ∃ generators5 : List L, ∀ T, ∀ a ∈ G T, a ∈ generators5 :=
    ⟨(Finset.univ : Finset (Fin r × Fin r × Fin 2)).toList.flatMap G, fun T a ha =>
      List.mem_flatMap.2 ⟨T, Finset.mem_toList.2 (Finset.mem_univ _), ha⟩⟩
  have hClosed4 : ∀ l : ℕ, Subring.closure ((algebraMap L Ω) '' {a | a ∈ generators5} ∪
      Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * l + 1)) ≤
      (Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (generators5.getD i 0)) (u / 2)
        else truncateCoordinates r x u / x (2 * l + 1))).toSubring := by
    intro l
    rw [Subring.closure_le]
    rintro w (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
      refine Algebra.subset_adjoin ⟨2 * k, ?_⟩
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : 2 * k / 2 = k := by omega
      simp [h1, h2, List.getElem?_eq_getElem hk, hka]
    · refine Algebra.subset_adjoin ⟨2 * (j : ℕ) + 1, ?_⟩
      have h1 : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
      have h2 : 2 * (j : ℕ) + 1 < 2 * r := by have := j.2; omega
      simp [h1, truncateCoordinates, h2]
  have hSmooth : ∀ T : Fin r × Fin r × Fin 2, ∃ M : ℕ, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      ApproximationCondition M ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n)
        (fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (generators5.getD i 0)) (u / 2)
          else truncateCoordinates r x u / x (2 * (T.1 : ℕ) + 1)) := by
    intro T
    by_cases hLe3 : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨0, fun h => absurd hLe3 h⟩
    have h2 := is_integral_of_base_image_inclusion (R₂ := Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then
        (fun i => algebraMap L Ω (generators5.getD i 0)) (u / 2) else truncateCoordinates r x u / x (2 * (T.1 : ℕ) + 1)))
      Subtype.val_injective (fun a => ⟨⟨a.1, hClosed4 _ (closure_scalar_list_mono _ (hProd6 T) a.2)⟩, rfl⟩) (hIntegrable T hLe3)
    obtain ⟨M, hM⟩ := (hComparison32.ex _ _).1 h2
    exact ⟨M, fun _ => hM⟩
  choose M hM using hSmooth
  refine ⟨n, Finset.univ.sup M, fun i => generators5.getD i 0, ?_⟩
  unfold oddIntegralityCertificate
  refine ⟨(f : Ω), fun h0 => hfNeZero2 (Subtype.ext h0), fun l hl i hi e he => ?_⟩
  by_cases hLe3 : x (2 * l + 1) = 0
  · exact Or.inl hLe3
  · exact Or.inr (hComparison32.mono (Finset.le_sup (Finset.mem_univ ((⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) :
      Fin r × Fin r × Fin 2))) (hM (⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) hLe3))

end ArithmeticCore.Vojta
