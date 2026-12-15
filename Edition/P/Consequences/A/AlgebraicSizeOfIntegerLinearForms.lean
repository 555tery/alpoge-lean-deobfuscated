/- Reading edition
Bounds integer linear polynomials with coefficients of absolute value at most 2ʰ and
transfers this bound to linear combinations of elements of controlled algebraic size.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
public import P.Consequences.B.BoundedIntegralLinearNormalization
public import P.Consequences.B.BoundedGeneratingRelationAndFibres
public import P.Consequences.S.SpecialisationWithPrescribedLinearSum
public import P.Consequences.B.BoundedLinearFormAvoidingZeros
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace NormalizationToSpecialisation

theorem bounded_integer_linear_form {ι : Type} [Fintype ι] {h : ℕ} (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    Bounded2 (h + 1 + Fintype.card ι) (∑ i, C (s i) * X i : MvPolynomial ι ℤ) := by
  classical
  have key : ∀ u : Finset ι, Bounded2 (h + 1 + u.card) (∑ i ∈ u, C (s i) * X i : MvPolynomial ι ℤ) := by
    intro u
    induction u using Finset.cons_induction with
    | empty => simpa using (polynomial_bound_properties2 ι ι (h + 1) 0 0 0).2.1
    | cons a u ha ih =>
      rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
      have hC := (polynomial_bound_properties2 ι ι h 0 0 0).2.2.2.1 (s a) (hs a)
      have hX := (polynomial_bound_properties2 ι ι 0 0 0 0).2.2.1 a
      have hPointwise := (polynomial_bound_properties2 ι ι h 1 (C (s a)) (X a)).2.2.2.2.2.2.1 hC hX
      have hTermEq3 := (polynomial_bound_properties2 ι ι (h + 1) (h + 1 + u.card) (C (s a) * X a) 0).1 (by omega) hPointwise
      exact (polynomial_bound_properties2 ι ι (h + 1 + u.card) 0 (C (s a) * X a) (∑ i ∈ u, C (s i) * X i)).2.2.2.2.2.1 hTermEq3 ih
  simpa using key Finset.univ

theorem algOfSize_integer_linear_combination {G : ℕ → ℕ} (hR : Size2.QuotientClosure G) (E : IndependentParameterField)
    {ι : Type} [Fintype ι] {h : ℕ}
    (w : ι → E.K) (hw : ∀ i, AlgOfSize2 h E.y (w i)) (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    AlgOfSize2 (G (h + 1 + Fintype.card ι)) E.y (∑ i, (s i : E.K) * w i) := by
  have h1 : Bounded2 (h + 1 + Fintype.card ι) (1 : MvPolynomial ι ℤ) := by
    simpa using (polynomial_bound_properties2 ι ι (h + 1 + Fintype.card ι) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  refine (hR E (h + 1 + Fintype.card ι) ι).1 w _ (fun i => algOfSize_mono3 (by omega) (hw i))
    ⟨∑ i, C (s i) * X i, 1, bounded_integer_linear_form s hs, h1, by simp, by simp⟩

end NormalizationToSpecialisation

open NormalizationToSpecialisation in
theorem lift_bound_using_integer_linear_forms : NormalizationToSpecialisation := by
  intro G G' hIndexJ hT hN E g ι _ w hw L _ _ x hx
  classical
  have hG := hIndexJ.1
  have hL := hT.1
  have hResult2 := hL.2.1
  have hSize5 := hL.2.2.1
  let L' := AlgebraicClosure L
  letI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
  let x' : ι → L' := fun i => algebraMap L L' (x i)
  suffices hs : Specialises2 w x' by
    intro f hf
    apply (algebraMap L L').injective
    rw [map_zero, map_aeval_int (algebraMap L L')]
    exact hs f hf
  have hx' : ∀ h : MvPolynomial ι ℤ, Bounded2 (G' g) h → aeval w h = 0 → aeval x' h = 0 := fun h hb hw0 => by
    have := map_aeval_int (algebraMap L L') x h
    rw [hx h hb hw0, map_zero] at this
    exact this.symm
  obtain ⟨r, ℓ, hr, hℓ, hind, hint⟩ := exists_bounded_int_normalization hG hL hN E g w hw
  set n := Fintype.card ι with hn
  set y : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with hy
  set y' : Fin r → L' := fun k => ∑ i, (ℓ k i : L') * x' i with hy'
  have hgLe : g ≤ G g := le_self_of_isGrowthFunction hG g
  set sizeBound5 := G (n * G^[4] g + g + 1 + n) with hYBound22
  have hY : ∀ k, AlgOfSize2 sizeBound5 E.y (y k) := fun k =>
    algOfSize_integer_linear_combination hResult2 E w (fun i => algOfSize_mono3 (Nat.le_add_left _ _) (hw.2.2 i)) (ℓ k)
      (fun i => (hℓ k i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have hIntegralPolynomial : ∀ (h : ℕ) (u : E.K), AlgOfSize2 h E.y u → IsIntegral (Algebra.adjoin ℚ (Set.range y)) u →
      ∃ P : MvPolynomial (Option (Fin r)) ℤ, Bounded2 ((G (h + sizeBound5 + G g + 1) + 2) ^ (r + 3)) P ∧
        aeval (fun o : Option (Fin r) => o.elim u y) P = 0 ∧
        (∀ Q : MvPolynomial (Option (Fin r)) ℚ, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 →
          P.map (Int.castRingHom ℚ) ∣ Q) ∧
        ∃ s : Finset L', s.card ≤ G (h + sizeBound5 + G g + 1) ∧
          ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := by
    intro h u hu hui
    have hFrameCond : E.StructuralData (h + sizeBound5 + G g + 1) (fun o : Option (Fin r) => o.elim u y) := by
      refine ⟨by have := hw.1; omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, ?_⟩
      rintro (_ | k)
      · exact algOfSize_mono3 (by omega) hu
      · exact algOfSize_mono3 (by omega) (hY k)
    have hOneLe : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin r) => o.elim u y) := fun hi =>
      (AlgebraicIndependent.option_iff.mp hi).2 hui.isAlgebraic
    obtain ⟨R, hRBound, hRb, hEachNondegenerate⟩ := hSize5 E _ _ _ hFrameCond hOneLe
    obtain ⟨P, hPb, hPEq2, hPolynomialBound3, hPolynomialSpec2⟩ :=
        exists_bounded_relation_generator y hind u hui hRb hRBound hEachNondegenerate
    obtain ⟨s, hs, hsr⟩ := hPolynomialSpec2 L' y'
    exact ⟨P, hPb, hPEq2, hPolynomialBound3, s, hs, hsr⟩
  have hCoord : ∀ i, ∃ P : MvPolynomial (Option (Fin r)) ℤ, aeval (fun o : Option (Fin r) => o.elim (w i) y) P = 0 ∧
      ∃ s : Finset L', s.card ≤ G (g + sizeBound5 + G g + 1) ∧
        ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := fun i => by
    obtain ⟨P, -, hPEq2, -, s, hs, hsr⟩ := hIntegralPolynomial g (w i) (hw.2.2 i) (hint i)
    exact ⟨P, hPEq2, s, hs, hsr⟩
  choose unitMonomialSupport hPc sc hScaled8 hCoordMem9 using hCoord
  set hNPos4 := G (g + sizeBound5 + G g + 1) with hN1
  let Spec : (ι → L') → Prop := fun v => Specialises2 (Sum.elim y w) (Sum.elim y' v)
  let S : Finset (ι → L') := (Fintype.piFinset sc).filter Spec
  have hSpMem : ∀ v, Spec v → v ∈ S := fun v hWitness => by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hCoordMem9 i (v i) ?_, hWitness⟩
    have hFun : (Sum.elim y w ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (w i) y := by
      funext o
      cases o <;> rfl
    have hFunEq3 : (Sum.elim y' v ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (v i) y' := by
      funext o
      cases o <;> rfl
    have hRename := hWitness (rename (fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) (unitMonomialSupport i))
      (by rw [aeval_rename, hFun]; exact hPc i)
    rw [aeval_rename, hFunEq3] at hRename
    exact hRename
  have hCardS : S.card ≤ hNPos4 ^ n :=
    (Finset.card_filter_le _ _).trans (by
      rw [Fintype.card_piFinset]
      exact (Finset.prod_le_pow_card _ _ _ fun i _ => hScaled8 i).trans_eq (by rw [Finset.card_univ]))
  by_cases hxS : Spec x'
  · intro f hf
    have := hxS (rename Sum.inr f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at this
  exfalso
  have hNonzero : ∀ d ∈ S.image (fun v => v - x'), d ≠ 0 := by
    intro d hd h0
    obtain ⟨v, hWitness, rfl⟩ := Finset.mem_image.mp hd
    apply hxS
    rw [← sub_eq_zero.mp h0]
    exact (Finset.mem_filter.mp hWitness).2
  obtain ⟨t, ht, htS⟩ := exists_bounded_nonvanishing_linear_form _ hNonzero
  have htBound5 : ∀ i, ((t i : ℤ)).natAbs ≤ 2 ^ (n * hNPos4) := fun i => by
    rw [Int.natAbs_natCast]
    calc t i ≤ (S.image fun v => v - x').card := ht i
      _ ≤ S.card := Finset.card_image_le
      _ ≤ hNPos4 ^ n := hCardS
      _ ≤ (2 ^ hNPos4) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * hNPos4) := by rw [← pow_mul, mul_comm]
  set tendsto_complex_line_zero : ι → ℤ := fun i => (t i : ℤ) with hStable
  set u : E.K := ∑ i, (tendsto_complex_line_zero i : E.K) * w i with huDef
  have hu : AlgOfSize2 (G (n * hNPos4 + g + 1 + n)) E.y u :=
    algOfSize_integer_linear_combination hResult2 E w (fun i => algOfSize_mono3 (Nat.le_add_left _ _)
        (hw.2.2 i)) tendsto_complex_line_zero
      (fun i => (htBound5 i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have hcast : ∀ z : ℤ, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (z : E.K) := fun z => by
    simpa using (isIntegral_algebraMap (R := Algebra.adjoin ℚ (Set.range y)) (A := E.K) (x := (z : _)))
  have hui : IsIntegral (Algebra.adjoin ℚ (Set.range y)) u :=
    IsIntegral.sum _ fun i _ => (hcast (tendsto_complex_line_zero i)).mul (hint i)
  obtain ⟨P, hPb, hPEq2, hPolynomialBound3, -⟩ := hIntegralPolynomial _ u hu hui
  let F : Option (Fin r) → MvPolynomial ι ℤ := fun o => o.elim (∑ i, C (tendsto_complex_line_zero i) * X i) fun k => ∑ i, C (ℓ k i) * X i
  have hcomp : ∀ {A : Type} [CommRing A] (z : ι → A), aeval z (aeval F P) = aeval (fun o => aeval z (F o)) P :=
    fun z => by rw [← AlgHom.comp_apply, comp_aeval]
  have hComm : (fun o => aeval w (F o)) = fun o : Option (Fin r) => o.elim u y := by
    funext o
    cases o <;> simp [F, u, y]
  have hFixed : (fun o => aeval x' (F o)) = fun o : Option (Fin r) => o.elim (∑ i, (tendsto_complex_line_zero i : L') * x' i) y' := by
    funext o
    cases o <;> simp [F, y']
  have hHomog4 : aeval w (aeval F P) = 0 := by rw [hcomp, hComm]; exact hPEq2
  have hBoundAux5 : Bounded2 (G' g) (aeval F P) := by
    have hF : ∀ o, Bounded2 (n * hNPos4 + n * G^[4] g + g + 1 + n) (F o) := by
      rintro (_ | k)
      · refine (polynomial_bound_properties2 ι ι _ _ (F none) 0).1 ?_ (bounded_integer_linear_form tendsto_complex_line_zero htBound5)
        rw [← hn]
        have := Nat.le_add_right (n * hNPos4) (n * G^[4] g)
        omega
      · refine (polynomial_bound_properties2 ι ι _ _ (F (some k)) 0).1 ?_ (bounded_integer_linear_form (ℓ k) (hℓ k))
        rw [← hn]
        have := Nat.le_add_left (n * G^[4] g) (n * hNPos4)
        omega
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, haevalEq, -⟩ :=
      polynomial_bound_properties2 (Option (Fin r)) ι ((G (G (n * hNPos4 + g + 1 + n) + sizeBound5 + G g + 1) + 2) ^ (r + 3))
        (n * hNPos4 + n * G^[4] g + g + 1 + n) P P
    refine (polynomial_bound_properties2 ι ι _ _ (aeval F P) 0).1 ?_ (haevalEq hPb F hF)
    obtain ⟨hlt, -, -, hmono, hClosed4, -, -, -, hIterate2, -, -⟩ := growth_closure_properties_hold G hG
    have up : ∀ {a i j : ℕ}, a ≤ G^[i] g → i ≤ j → a ≤ G^[j] g := fun ha hij => ha.trans (hmono _ _ g g hij le_rfl)
    have A : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a + b ≤ G^[i + 1] g :=
      fun i a b ha hb => (hClosed4 i g a b ha hb).1
    have M : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a * b ≤ G^[i + 1] g :=
      fun i a b ha hb => (hClosed4 i g a b ha hb).2.1
    have PowerOfTwoConstraints : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a ^ b ≤ G^[i + 1] g :=
      fun i a b ha hb => (hClosed4 i g a b ha hb).2.2.1
    have IsSpecializationGraph : ∀ i {a : ℕ}, a ≤ G^[i] g → G a ≤ G^[i + 1] g := fun i a ha => (hClosed4 i g a a ha ha).2.2.2.2.2
    have slotLabels : 4 ≤ G^[1] g := by
      refine le_trans ?_ (hG.2 g)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have constantLift : ∀ c ≤ 4, ∀ i, 1 ≤ i → c ≤ G^[i] g := fun c hc i hi => up (hc.trans slotLabels) hi
    have hgLeIterZero : g ≤ G^[0] g := le_rfl
    have hnLeIterZero : n ≤ G^[0] g := hw.2.1
    have hGLeIterOne : G g ≤ G^[1] g := le_rfl
    have hrLeIterOne : r ≤ G^[1] g := hr
    have overflow_le_bucket_capacity : n * G^[4] g ≤ G^[5] g := M 4 (up hnLeIterZero (by norm_num)) le_rfl
    have H_succ_le_two_pow_b : n * G^[4] g + g ≤ G^[6] g := A 5 overflow_le_bucket_capacity (up hgLeIterZero (by norm_num))
    have b_le_T : n * G^[4] g + g + 1 ≤ G^[7] g := A 6 H_succ_le_two_pow_b (constantLift 1 (by norm_num) 6 (by norm_num))
    have hEight4 : n * G^[4] g + g + 1 + n ≤ G^[8] g := A 7 b_le_T (up hnLeIterZero (by norm_num))
    have hYAux2 : sizeBound5 ≤ G^[9] g := IsSpecializationGraph 8 hEight4
    have hTenStep : g + sizeBound5 ≤ G^[10] g := A 9 (up hgLeIterZero (by norm_num)) hYAux2
    have hElevenStep : g + sizeBound5 + G g ≤ G^[11] g := A 10 hTenStep (up hGLeIterOne (by norm_num))
    have map_arithmeticAction2 : g + sizeBound5 + G g + 1 ≤ G^[12] g := A 11 hElevenStep (constantLift 1 (by norm_num) 11 (by norm_num))
    have hThetaLeIter : hNPos4 ≤ G^[13] g := IsSpecializationGraph 12 map_arithmeticAction2
    have hGradingMax : n * hNPos4 ≤ G^[14] g := M 13 (up hnLeIterZero (by norm_num)) hThetaLeIter
    have frameworkInput : n * hNPos4 + g ≤ G^[15] g := A 14 hGradingMax (up hgLeIterZero (by norm_num))
    have hSumLeIter : n * hNPos4 + g + 1 ≤ G^[16] g := A 15 frameworkInput (constantLift 1 (by norm_num) 15 (by norm_num))
    have hTotalLeIter : n * hNPos4 + g + 1 + n ≤ G^[17] g := A 16 hSumLeIter (up hnLeIterZero (by norm_num))
    have hSubLe2 : G (n * hNPos4 + g + 1 + n) ≤ G^[18] g := IsSpecializationGraph 17 hTotalLeIter
    have hSumIterBound : G (n * hNPos4 + g + 1 + n) + sizeBound5 ≤ G^[19] g := A 18 hSubLe2 (up hYAux2 (by norm_num))
    have hTwentyBound : G (n * hNPos4 + g + 1 + n) + sizeBound5 + G g ≤ G^[20] g := A 19 hSumIterBound (up hGLeIterOne (by norm_num))
    have hSumSuccBound : G (n * hNPos4 + g + 1 + n) + sizeBound5 + G g + 1 ≤ G^[21] g :=
        A 20 hTwentyBound (constantLift 1 (by norm_num) 20 (by norm_num))
    have hNestedGrowthBound : G (G (n * hNPos4 + g + 1 + n) + sizeBound5 + G g + 1) ≤ G^[22] g := IsSpecializationGraph 21 hSumSuccBound
    have l23 : G (G (n * hNPos4 + g + 1 + n) + sizeBound5 + G g + 1) + 2 ≤ G^[23] g :=
      A 22 hNestedGrowthBound (constantLift 2 (by norm_num) 22 (by norm_num))
    have hExponentBound11 : r + 3 ≤ G^[23] g := up (A 1 hrLeIterOne (constantLift 3 (by norm_num) 1 le_rfl)) (by norm_num)
    have hPowerIterBound : (G (G (n * hNPos4 + g + 1 + n) + sizeBound5 + G g + 1) + 2) ^ (r + 3) ≤ G^[24] g :=
        PowerOfTwoConstraints 23 l23 hExponentBound11
    have hProductSumBound : n * hNPos4 + n * G^[4] g ≤ G^[15] g := A 14 hGradingMax (up overflow_le_bucket_capacity (by norm_num))
    have hSixteen : n * hNPos4 + n * G^[4] g + g ≤ G^[16] g := A 15 hProductSumBound (up hgLeIterZero (by norm_num))
    have hLinearSuccBound : n * hNPos4 + n * G^[4] g + g + 1 ≤ G^[17] g := A 16 hSixteen (constantLift 1 (by norm_num) 16 (by norm_num))
    have hLinearTotalBound : n * hNPos4 + n * G^[4] g + g + 1 + n ≤ G^[18] g := A 17 hLinearSuccBound (up hnLeIterZero (by norm_num))
    have hDegreeBoundLe := M 24 hPowerIterBound (up hLinearTotalBound (by norm_num))
    have hCombinedIterBound := A 25 (up hPowerIterBound (by norm_num)) hDegreeBoundLe
    calc _ ≤ G^[26] g := hCombinedIterBound
      _ ≤ G^[99] g := hmono 26 99 g g (by norm_num) le_rfl
      _ ≤ jump2 G g := by simpa using hIterate2 1 (by norm_num) g
      _ ≤ G' g := by simpa using hIndexJ.2 g
  have hhx := hx' _ hBoundAux5 hHomog4
  rw [← AlgHom.comp_apply, comp_aeval, hFixed] at hhx
  obtain ⟨v, hWitness, hvt⟩ := exists_specialisation_with_linear_sum y hind w hint tendsto_complex_line_zero (P.map (Int.castRingHom ℚ))
    (by rw [aeval_map_intCastRingHom]; exact hPEq2) hPolynomialBound3 y' _ (by
      rw [aeval_map_intCastRingHom]
      have e : algebraMap ℤ L' = Int.castRingHom L' := RingHom.ext_int _ _
      rw [aeval_def, e] at hhx
      simpa only [aeval_def, algebraMap_int_eq] using hhx)
  refine htS (v - x') (Finset.mem_image_of_mem _ (hSpMem v hWitness)) ?_
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  simpa [tendsto_complex_line_zero] using hvt

end ArithmeticResults.LogCotangent2
