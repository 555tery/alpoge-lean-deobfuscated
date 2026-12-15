/- Reading edition
Combines algebraic size estimates and a growth hypothesis to bound shifted parameters,
Jacobian determinants, logarithmic Jacobians, and associated graded families.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Arithmetic.B.BoundedPairLogJacobianSize

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.TruncatedLogJacobianTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2 Variety2
open MvPolynomial

def independentParameterFieldOfPair (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : IndependentParameterField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

def shift {P : Pair} {s : ℕ} (t : Fin s → P.K) (I : Fin P.n → Fin s) (S : Finset (Fin P.n)) : Fin P.n → P.K :=
  fun i => if i ∈ S then 1 + t (I i) else t (I i)

private theorem algOfSize_mono38 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem alg_of_size_zero {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize2 g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem alg_of_size_one {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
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

private theorem pairBounded_mono3 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : PairBounded2 g P T) : PairBounded2 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => algOfSize_mono38 h (hP.2.2.1 b),
    fun j => ⟨(hP.2.2.2 j).1.trans h, (hP.2.2.2 j).2.trans (Nat.pow_le_pow_right two_pos h)⟩⟩

theorem algOfSize_shift_bounds {G G' : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {s : ℕ} {t : Fin s → P.K} {b : P.K}
    (hG : Lift G G') (hS : Size2.BoxEstimates G) (hP : PairBounded2 g P T) (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) (hs : s ≤ g)
    (ht : ∀ j, AlgOfSize2 g (P.x ∘ T) (t j)) (hb : AlgOfSize2 g (P.x ∘ T) b) :
    (independentParameterFieldOfPair P T hP.2.1).StructuralData (G^[3] g) t ∧
      (independentParameterFieldOfPair P T hP.2.1).StructuralData (G^[3] g) (fun I : Fin P.n → Fin s => b * jacobianDet4 P.shiftDerivation (t ∘ I)) ∧
      G (G^[3] g) + (P.n + 1) * g ≤ G' g ∧ AlgOfSize2 (G' g) (P.x ∘ T) b ∧
      (∀ j, AlgOfSize2 (G' g) (P.x ∘ T) (t j)) ∧
      ∀ (I : Fin P.n → Fin s) (S : Finset (Fin P.n)), (∀ i, AlgOfSize2 (G' g) (P.x ∘ T) (shift t I S i)) ∧
        AlgOfSize2 (G' g) (P.x ∘ T) (jacobianDet4 P.shiftDerivation (t ∘ I)) ∧
        AlgOfSize2 (G' g) (P.x ∘ T) (P.logJacobian2 (shift t I S)) := by
  classical
  have hGood := hG.1
  have hn : P.n ≤ g := LogJacobianWitnessAssembly.dimension_le_of_pair_bounded hP
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have hlift : ∀ {i x}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => hG.le hx hi
  have hInd2 : ∀ i, g ≤ G^[i] g := fun i => hGood.le_growth_iterate i g
  set E := independentParameterFieldOfPair P T hP.2.1
  have hcard : Fintype.card E.τ = P.n := Fintype.card_fin _
  have hFrameCond : ∀ l, E.StructuralData g fun i => P.shiftDerivation l (E.y i) := by
    intro l
    refine ⟨by rw [hcard]; exact hn, by rw [hcard]; exact hn, fun i => ?_⟩
    change AlgOfSize2 g (P.x ∘ T) (P.shiftDerivation l (P.x (T i)))
    rw [hD i l]
    split_ifs
    · exact alg_of_size_one _ hg
    · exact alg_of_size_zero _ hg
  have hJac : ∀ I : Fin P.n → Fin s, AlgOfSize2 (G^[2] g) (P.x ∘ T) (jacobianDet4 P.shiftDerivation (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact (hS.2.1 E (G g) (Fin P.n)).2 _ (by rw [Fintype.card_fin]; exact hn.trans (hInd2 1))
      fun i l => hS.2.2.2.2.2.2.2.1 E g (P.shiftDerivation l) (t (I i)) (hFrameCond l) (ht (I i))
  have hBinaryValuesAlgSize : ∀ I : Fin P.n → Fin s, AlgOfSize2 (G^[3] g) (P.x ∘ T) (b * jacobianDet4 P.shiftDerivation (t ∘ I)) := by
    intro I
    rw [Function.iterate_succ_apply']
    exact (hS.1 E (G^[2] g) _ _ (algOfSize_mono38 (hInd2 2) hb) (hJac I)).2.1
  have hshift : ∀ I S i, AlgOfSize2 (G g) (P.x ∘ T) (shift t I S i) := by
    intro I S i
    unfold shift
    split_ifs
    · exact (hS.1 E g _ _ (alg_of_size_one _ hg) (ht (I i))).1
    · exact algOfSize_mono38 (hInd2 1) (ht (I i))
  refine ⟨⟨by rw [hcard]; exact hn.trans (hInd2 3), by rw [Fintype.card_fin]; exact hs.trans (hInd2 3),
    fun j => algOfSize_mono38 (hInd2 3) (ht j)⟩, ⟨by rw [hcard]; exact hn.trans (hInd2 3), ?_, hBinaryValuesAlgSize⟩, ?_,
    algOfSize_mono38 (hlift (hInd2 0) (by norm_num)) hb, fun j => algOfSize_mono38 (hlift (hInd2 0) (by norm_num)) (ht j),
    fun I S => ⟨fun i => algOfSize_mono38 (hlift (i := 1) (by rw [Function.iterate_one]) (by norm_num)) (hshift I S i),
      ?_, ?_⟩⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hGood.up (hGood.twice_pow_le (i := 0) (by simpa using hs) (by simpa using hn)) (by norm_num)
  · have h4 : G (G^[3] g) ≤ G^[4] g := by rw [← Function.iterate_succ_apply' G 3]
    have h2 : (P.n + 1) * g ≤ G^[2] g :=
      hGood.val_prod_le_add (i := 1) (by have := hGood.lowerTail g; simp only [Function.iterate_one]; omega) (hInd2 1)
    exact hlift (hGood.val_add_le h4 (hGood.up h2 (by norm_num))) (by norm_num)
  · exact algOfSize_mono38 (hlift le_rfl (by norm_num)) (hJac I)
  · have h := (LogJacobianWitnessAssembly.algOfSize_logJacobian hGood hS (pairBounded_mono3 (hInd2 1) hP) hD
      (algOfSize_mono38 (hInd2 1) hb) (hshift I S)).1
    rw [← Function.iterate_add_apply] at h
    exact algOfSize_mono38 (hlift le_rfl (by norm_num)) h

end ArithmeticCore.Complete2.TruncatedLogJacobianTransfer
