/- Reading edition
Bounds the dimension of a bounded pair and controls the algebraic sizes of a logarithmic
Jacobian and its scalar multiple by iterating a growth function.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements
import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.LogJacobianWitnessAssembly
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2
open MvPolynomial

private theorem algOfSize_mono31 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem algOfSize_zero12 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize2 g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem algOfSize_one5 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize2 g y (1 : K) := by
  classical
  have hNonzero : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right hNonzero.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair hNonzero, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

theorem dimension_le_of_pair_bounded {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) : P.n ≤ g := by
  obtain ⟨hMr, hind, -, -⟩ := hP
  have hT : Function.Injective T := Function.Injective.of_comp hind.injective
  have h0 : ∀ i, T i ≠ 0 := fun i hi => hind.transcendental i (by
    rw [Function.comp_apply, hi, P.x_zero]
    exact isAlgebraic_one)
  have hle : P.n ≤ P.M := by
    simpa using Fintype.card_le_of_injective (fun i => (T i).pred (h0 i))
      fun i j hij => hT (Fin.pred_inj.mp hij)
  omega

theorem algOfSize_logJacobian {G : ℕ → ℕ} (hG : Good G) (hL : Size2.BoxEstimates G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) (hT : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) {b : P.K} {u : Fin P.n → P.K}
    (hb : AlgOfSize2 g (P.x ∘ T) b) (hu : ∀ i, AlgOfSize2 g (P.x ∘ T) (u i)) :
    AlgOfSize2 (G^[3] g) (P.x ∘ T) (P.logJacobian2 u) ∧ AlgOfSize2 (G^[4] g) (P.x ∘ T) (b * P.logJacobian2 u) := by
  classical
  have hn := dimension_le_of_pair_bounded hP
  let E : IndependentParameterField := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have h2 : g ≤ G^[2] g := hG.le_growth_iterate 2 g
  have h3 : g ≤ G^[3] g := hG.le_growth_iterate 3 g
  have hFrameCond : ∀ j, E.StructuralData g fun i => P.shiftDerivation j (E.y i) := by
    intro j
    refine ⟨by change Fintype.card (Fin P.n) ≤ g; rw [Fintype.card_fin]; exact hn,
      by rw [Fintype.card_fin]; exact hn, fun l => ?_⟩
    have hg : 1 ≤ g := by have := l.pos; omega
    change AlgOfSize2 g (P.x ∘ T) (P.shiftDerivation j (P.x (T l)))
    rw [hT l j]
    split_ifs
    · exact algOfSize_one5 _ hg
    · exact algOfSize_zero12 _ hg
  have hdu : ∀ i j, AlgOfSize2 (G g) (P.x ∘ T) (P.shiftDerivation j (u i)) := fun i j =>
    hL.2.2.2.2.2.2.2.1 E g (P.shiftDerivation j) (u i) (hFrameCond j) (hu i)
  have hui : ∀ i, AlgOfSize2 (G g) (P.x ∘ T) (u i)⁻¹ := fun i =>
    (hL.1 E g (u i) (u i) (hu i) (hu i)).2.2.2.1
  have hEntryBound : ∀ i j, AlgOfSize2 (G^[2] g) (P.x ∘ T) (P.shiftDerivation j (u i) / u i) := fun i j => by
    rw [div_eq_mul_inv, Function.iterate_succ_apply', Function.iterate_one]
    exact (hL.1 E (G g) _ _ (hdu i j) (hui i)).2.1
  have hJac : AlgOfSize2 (G^[3] g) (P.x ∘ T) (P.logJacobian2 u) := by
    rw [Function.iterate_succ_apply']
    exact (hL.2.1 E (G^[2] g) (Fin P.n)).2 _ (by rw [Fintype.card_fin]; omega) fun i j => hEntryBound i j
  refine ⟨hJac, ?_⟩
  rw [Function.iterate_succ_apply']
  exact (hL.1 E (G^[3] g) _ _ (algOfSize_mono31 h3 hb) hJac).2.1

end ArithmeticCore.Complete2.LogJacobianWitnessAssembly
