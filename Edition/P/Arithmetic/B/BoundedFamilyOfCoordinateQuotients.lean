/- Reading edition
Combines growth and counting estimates to construct a bounded family of quotients
containing shifted coordinate ratios and all elements satisfying the specified algebraic
size bound.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2
public import P.Arithmetic.R.RegularChartCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds.HasBoundedGaussianWitness
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.EffectiveHeights ArithmeticCore.EffectiveHeights.RegularGaussianRankBound

private theorem bounded_mono174 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded2 g p) :
    Bounded2 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem algOfSize_mono43 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono174 h hb, hz⟩

private theorem quotOfSize_mono7 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, bounded_mono174 h ha, bounded_mono174 h hb, h0, he⟩

private theorem sq_add_two_le_apply6 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem self_le_growth6 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  le_trans (by nlinarith : b ≤ (b + 2) ^ 2) (sq_add_two_le_apply6 hG b)

private theorem two_mul_le_growth2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * b ≤ G b :=
  le_trans (by nlinarith : 2 * b ≤ (b + 2) ^ 2) (sq_add_two_le_apply6 hG b)

private theorem iterate_mono9 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (self_le_growth6 hG _)

private def pairToSystem (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : IndependentParameterField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

theorem exists_enumeration_of_small {G G' : ℕ → ℕ} (hL : Lift G G') (additionLawsExistIff : Size2.BoxEstimates G) (alg_of_size_finite_card_le2 : BoundedAlgebraicElementCount G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) :
    ∃ t ≤ G' g, ∃ u : Fin t → P.K, (∀ l, QuotOfSize2 (G' g) P.x (u l)) ∧
      (∃ ι : Fin (2 * (P.M + 1) ^ 2) → Fin t, ∀ l, u (ι l) = chartCoord P l) ∧
      ∀ a, AlgOfSize2 (G (G (G g))) (P.x ∘ T) a → ∃ l, u l = a := by
  classical
  have hG := hL.1
  have hMg : P.M ≤ g := le_trans (Nat.le_add_right _ _) hP.1
  set E := pairToSystem P T hP.2.1
  have hM : P.M + 1 ≤ G (G (G g)) :=
    ((by omega : P.M + 1 ≤ g + 1).trans (by have := sq_add_two_le_apply6 hG g; nlinarith : g + 1 ≤ G g)).trans
      ((self_le_growth6 hG _).trans (self_le_growth6 hG _))
  have hn : Fintype.card E.τ ≤ G (G (G g)) := by
    have hT : Function.Injective T := hP.2.1.injective.of_comp
    have := Fintype.card_le_of_injective T hT
    simp only [Fintype.card_fin] at this
    exact (show Fintype.card E.τ = P.n from Fintype.card_fin _).le.trans (this.trans hM)
  obtain ⟨hfin, hcard⟩ := alg_of_size_finite_card_le2 E _ hn
  set s := hfin.toFinset
  have hs : s.card ≤ G (G (G (G g))) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have hFrameCond : E.StructuralData (G (G (G g))) P.x :=
    ⟨hn, by simpa using hM, fun l => algOfSize_mono43 ((self_le_growth6 hG _).trans ((self_le_growth6 hG _).trans (self_le_growth6 hG _)))
      (hP.2.2.1 l)⟩
  have h4 : G (G (G (G g))) ≤ G' g := (iterate_mono9 hG g (by norm_num : 4 ≤ 99)).trans (hL.2 g)
  have hframe : 2 * (P.M + 1) ^ 2 ≤ G (G (G (G g))) := by
    have h1 : (P.M + 1) ^ 2 ≤ G g := le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_add_two_le_apply6 hG g)
    have h2 : 2 * G g ≤ G (G g) := two_mul_le_growth2 hG _
    exact (by omega : 2 * (P.M + 1) ^ 2 ≤ G (G g)).trans ((self_le_growth6 hG _).trans (self_le_growth6 hG _))
  let u : Fin (2 * (P.M + 1) ^ 2 + s.card) → P.K :=
    Fin.append (chartCoord P) fun i => (s.equivFin.symm i).1
  refine ⟨2 * (P.M + 1) ^ 2 + s.card, ?_, u, ?_, ⟨Fin.castAdd _, fun l => Fin.append_left _ _ l⟩, ?_⟩
  · have h5 : 2 * G (G (G (G g))) ≤ G (G (G (G (G g)))) := two_mul_le_growth2 hG _
    have hIterate2 : G (G (G (G (G g)))) ≤ G' g := (iterate_mono9 hG g (by norm_num : 5 ≤ 99)).trans (hL.2 g)
    omega
  · intro l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [show u (Fin.castAdd _ i) = chartCoord P i from Fin.append_left _ _ i]
      exact quotOfSize_mono7 (hframe.trans h4) (chartCoord_quot_of_size P i)
    · rw [show u (Fin.natAdd _ i) = (s.equivFin.symm i).1 from Fin.append_right _ _ i]
      have hmem : ((s.equivFin.symm i).1) ∈ {f | AlgOfSize2 (G (G (G g))) E.y f} :=
        hfin.mem_toFinset.mp (s.equivFin.symm i).2
      have hgen : ((s.equivFin.symm i).1) ∈ gen P.x := by
        show _ ∈ IntermediateField.adjoin ℚ (Set.range P.x)
        rw [P.auxProof]; exact IntermediateField.mem_top
      exact quotOfSize_mono7 h4 (additionLawsExistIff.2.2.2.2.1 E _ (Fin (P.M + 1)) P.x _ hFrameCond hmem hgen)
  · intro a ha
    have hmem : a ∈ s := hfin.mem_toFinset.mpr ha
    refine ⟨Fin.natAdd _ (s.equivFin ⟨a, hmem⟩), ?_⟩
    rw [show u (Fin.natAdd _ (s.equivFin ⟨a, hmem⟩)) = (s.equivFin.symm (s.equivFin ⟨a, hmem⟩)).1 from
      Fin.append_right _ _ _, Equiv.symm_apply_apply]

end ArithmeticCore.EffectiveDerivationBounds.HasBoundedGaussianWitness
