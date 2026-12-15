/- Reading edition
Establishes quotient bounds for logarithmic differential coefficients and derives size
bounds for evaluation determinants and their ratios in the generated coordinate field.
-/

module
public import P.Consequences.W.WeightedChartCoefficientDeterminants
public import P.Consequences.C.CoordinateBasisAndBoundedPairs

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.CoordinateHeightReduction
open NumberField Height Module MvPolynomial StatementData ArithmeticCore.V ArithmeticCore.V.Vojta

namespace DifferentialMinorBounds

private theorem le_growth_function {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem growth_iterate_mono5 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b :=
  (monotone_nat_of_le_succ (f := fun k => G^[k] b) fun k => by
    show G^[k] b ≤ G^[k + 1] b
    rw [Function.iterate_succ_apply']
    exact le_growth_function hG _) hij

private theorem twice_add_one_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem bounded_mono22 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P 0).1 h hP

private theorem bounded_var {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1 i

private theorem bounded_const_of_nat_abs_le2 {σ : Type} {g : ℕ} (a : ℤ) (ha : a.natAbs ≤ 2 ^ g) : Bounded2 g (C a : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 a ha

private theorem bounded_mul10 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_rename9 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : Bounded2 g P) :
    Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_finset_sum {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((polynomial_bound_properties2 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, bounded_mono22 h hb, he⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, bounded_mono22 h ha, bounded_mono22 h hb, h0, he⟩

private theorem alg_of_size_zero_of_one_le {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : AlgOfSize2 g y 0 :=
  ⟨X none, X_ne_zero _, bounded_mono22 hg (bounded_var none), by simp⟩

private theorem alg_of_size_one_of_two_le2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : AlgOfSize2 g y 1 := by
  have hL := polynomial_bound_properties2 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : Bounded2 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (polynomial_bound_properties2 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem aeval_eq_aeval_specialise {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (GeneratedCotangent2.specialise2 θ q) := by
  unfold GeneratedCotangent2.specialise2
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

variable {C : Type} [Field C] [CharZero C]

private def generatorInField2 {ι : Type} (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private theorem coe_aeval_int_gen2 {ι : Type} (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem coeff_quot_of_size (S : ProductCompatibility) [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] {N p : ℕ}
    {g : ℕ} (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (lam : Fin p × Fin S.ω.g → S.E)
    (y : Fin N × Fin (S.r + 1) → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (hGenusLe : S.ω.g ≤ g)
    (hc : ∀ a b l, Sized2 g θ (S.ω.c a b l)) (j : Fin N) (hn : 0 < n j ∧ n j ≤ g) (i : Fin p)
    (l : Fin (S.r + 1)) : QuotOfSize2 (2 * g + 1) (generatorInField2 (coordinateGenerators θ lam y)) (coeff S θ lam y hθ n o j i l) := by
  choose q hq hqc using fun a => hc a (o j) l
  let f : Option (Fin (S.r + 1)) → Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) :=
    fun o' => o'.elim none fun l' => some (Sum.inr (j, l'))
  have hnNonneg : (n j : C) ≠ 0 := Nat.cast_ne_zero.2 hn.1.ne'
  refine ⟨∑ a, X (some (Sum.inl (i, a))) * rename f (q a), MvPolynomial.C (n j : ℤ), ?_, ?_, ?_, ?_⟩
  · refine bounded_mono22 ?_ (bounded_finset_sum Finset.univ _ fun a _ => bounded_mul10 (bounded_var _) (bounded_rename9 f (hq a)))
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  · exact bounded_const_of_nat_abs_le2 _ (by rw [Int.natAbs_natCast]; exact (hn.2.trans (by omega : g ≤ 2 * g + 1)).trans Nat.lt_two_pow_self.le)
  · intro h
    have h' := congrArg Subtype.val h
    rw [coe_aeval_int_gen2] at h'
    simp at h'
    omega
  · apply Subtype.ext
    have hPointwise : ∀ a, aeval (fun o' => (generatorInField2 (coordinateGenerators θ lam y) (f o') : C)) (q a) =
        aeval (fun m => y (j, m)) (S.ω.c a (o j) l) := by
      intro a
      rw [aeval_eq_aeval_specialise θ (q a) _ rfl, hqc a]
      rfl
    rw [MulMemClass.coe_mul, coe_aeval_int_gen2, coe_aeval_int_gen2]
    show _ * normalizedCoeffValue S lam y n o j i l = _
    simp only [normalizedCoeffValue, aeval_C, map_sum, map_mul, aeval_X, aeval_rename, Function.comp_def, hPointwise]
    rw [eq_intCast, Int.cast_natCast, mul_inv_cancel_left₀ hnNonneg]
    rfl

end DifferentialMinorBounds

open DifferentialMinorBounds in
theorem bounded_eval_dets_and_ratios {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) (hG : Good G) (S : ProductCompatibility) (g : ℕ) (θ : S.k)
    (hS : S.DataAndLawsOfSize g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (hLamLowerBound : ∀ i, Exceptional2 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.InChart2 (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => coordinateGenerators θ lam y t)
    (hAtomCount2 : ∀ i, AlgOfSize2 m (fun t : T₀ => coordinateGenerators θ lam y t) (coordinateGenerators θ lam y i))
    (shiftDerivation : Basis (Fin T₀.card) (gen (coordinateGenerators θ lam y)) (Derivation ℚ (gen (coordinateGenerators θ lam y)) (gen (coordinateGenerators θ lam y))))
    (hDual : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation) (pairCoordIndex T₀)) (j₀ : Fin N) (J₀ : Fin T₀.card → Fin p)
    (h0 : selectedRowDet S θ lam y hθ n o j₀ shiftDerivation J₀ ≠ 0) :
    (∀ J, QuotOfSize2 (G^[20] m) (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x
      (selectedRowDet S θ lam y hθ n o j₀ shiftDerivation J / selectedRowDet S θ lam y hθ n o j₀ shiftDerivation J₀)) ∧
    ∀ J, AlgOfSize2 (G^[20] m) ((pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x ∘ pairCoordIndex T₀) (selectedRowDet S θ lam y hθ n o j₀ shiftDerivation J) := by
  have hBControl := pair_bounded_of_coordinate_relations hL hG (coordinateGenerators θ lam y) T₀ shiftDerivation m hcard hind hAtomCount2
  obtain ⟨hMAux8, hResult2, -, -, hQuot, -, -, hDerivationAux, -⟩ := hL
  obtain ⟨_, hD, -⟩ := hS
  let E : IndependentParameterField :=
    { K := gen (coordinateGenerators θ lam y)
      τ := Fin T₀.card
      y := (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x ∘ pairCoordIndex T₀
      indep := hBControl.2.1 }
  have hHalfBound : 2 ≤ m := by omega
  have hGAux2 : m ≤ G m := le_growth_function hG m
  have hTm : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have hGSq : G m ≤ G (G m) := le_growth_function hG _
  have hGCube : G (G m) ≤ G (G (G m)) := le_growth_function hG _
  have hTwoM := twice_add_one_le_growth hG m
  have hτ : ∀ b, T₀.card ≤ b → Fintype.card E.τ ≤ b := fun b h => (Fintype.card_fin _).trans_le h
  have hx : ∀ b, AlgOfSize2 (G m) E.y ((pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x b) := hBControl.2.2.1
  have hVal2 : ∀ i, AlgOfSize2 (G m) E.y (generatorInField2 (coordinateGenerators θ lam y) i) := by
    intro i
    by_cases hi : coordinateGenerators θ lam y i = 0
    · have hAtZero : generatorInField2 (coordinateGenerators θ lam y) i = 0 := Subtype.ext hi
      rw [hAtZero]
      exact alg_of_size_zero_of_one_le _ (by omega)
    · have h1 : generatorInField2 (coordinateGenerators θ lam y) i = (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x (Fintype.equivFin _ i).succ :=
        Subtype.ext (by simp [generatorInField2, pairOfGenerators, pairCoords, paddedCoordinates, nonzeroEntry, hi])
      rw [h1]
      exact hx _
  have hcoeff : ∀ i l, AlgOfSize2 (G (G m)) E.y (coeff S θ lam y hθ n o j₀ i l) := fun i l =>
    (hResult2 E (G m) _).1 (generatorInField2 (coordinateGenerators θ lam y)) _ hVal2
      (quot_of_size_mono (by omega)
        (coeff_quot_of_size S θ hθ lam y n o hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.2 j₀ ⟨(hy j₀).1, (hy j₀).2.1⟩ i l))
  have hderiv : ∀ t l, AlgOfSize2 (G (G m)) E.y (shiftDerivation t (trivialAbelianVariety S θ lam y j₀ l)) := by
    intro t l
    refine hDerivationAux E (G m) (shiftDerivation t) (trivialAbelianVariety S θ lam y j₀ l)
      ⟨hτ _ (hTm.trans hGAux2), hτ _ (hTm.trans hGAux2), fun s => ?_⟩ (hVal2 (some (Sum.inr (j₀, l))))
    show AlgOfSize2 (G m) E.y (shiftDerivation t ((pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x (pairCoordIndex T₀ s)))
    rw [show shiftDerivation t ((pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x (pairCoordIndex T₀ s)) = if s = t then 1 else 0 from hDual s t]
    split_ifs
    · exact alg_of_size_one_of_two_le2 _ (by omega)
    · exact alg_of_size_zero_of_one_le _ (by omega)
  have hentry : ∀ (J : Fin T₀.card → Fin p) i t, AlgOfSize2 (G (G (G m))) E.y
      (∑ l, coeff S θ lam y hθ n o j₀ (J i) l * shiftDerivation t (trivialAbelianVariety S θ lam y j₀ l)) := by
    intro J i t
    refine (hResult2 E (G (G m)) _).1 (Sum.elim (fun interleave2 : Fin p × Fin (S.r + 1) => coeff S θ lam y hθ n o j₀ interleave2.1 interleave2.2)
      (fun hTLeL : Fin T₀.card × Fin (S.r + 1) => shiftDerivation hTLeL.1 (trivialAbelianVariety S θ lam y j₀ hTLeL.2))) _
      (fun interleave2 => ?_) ⟨∑ l, X (Sum.inl (J i, l)) * X (Sum.inr (t, l)), MvPolynomial.C 1, ?_, ?_, ?_, ?_⟩
    · rcases interleave2 with interleave2 | hTLeL
      · exact hcoeff _ _
      · exact hderiv _ _
    · refine bounded_mono22 ?_ (bounded_finset_sum Finset.univ _ fun l _ => bounded_mul10 (bounded_var _) (bounded_var _))
      rw [Finset.card_univ, Fintype.card_fin]
      have := hD.2.2.2.1
      omega
    · exact bounded_const_of_nat_abs_le2 1 (by simpa using Nat.one_le_two_pow)
    · simp
    · simp [map_sum]
  have hDet3 : ∀ J, AlgOfSize2 (G (G (G (G m)))) E.y (selectedRowDet S θ lam y hθ n o j₀ shiftDerivation J) := fun J =>
    (hResult2 E (G (G (G m))) (Fin T₀.card)).2
      (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * shiftDerivation t (trivialAbelianVariety S θ lam y j₀ l))
      (by rw [Fintype.card_fin]; omega) fun i t => hentry J i t
  have hSixteenLe : G m ≤ G^[6] m := growth_iterate_mono5 hG m (i := 1) (by norm_num)
  refine ⟨fun J => ?_, fun J => alg_of_size_mono2 (growth_iterate_mono5 hG m (i := 4) (by norm_num)) (hDet3 J)⟩
  have hinv := (hMAux8 E _ _ _ (hDet3 J₀) (hDet3 J)).2.2.2.1
  have hDivBound := (hMAux8 E (G (G (G (G (G m))))) _ _ (alg_of_size_mono2 (le_growth_function hG _) (hDet3 J)) hinv).2.1
  rw [div_eq_mul_inv]
  refine quot_of_size_mono (growth_iterate_mono5 hG m (i := 7) (by norm_num))
    (hQuot E _ _ (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).x _ ⟨hτ _ (hTm.trans (hGAux2.trans hSixteenLe)),
      (Fintype.card_fin _).trans_le (hBControl.1.trans hSixteenLe), fun b => alg_of_size_mono2 hSixteenLe (hx b)⟩ hDivBound ?_)
  exact (pairOfGenerators (coordinateGenerators θ lam y) shiftDerivation).auxProof.ge IntermediateField.mem_top

end ArithmeticResults.LogCotangent2.CoordinateHeightReduction
