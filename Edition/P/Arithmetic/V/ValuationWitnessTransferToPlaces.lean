/- Reading edition
Bounds the algebraic sizes of logarithmic Jacobians and their weighted powers, then
transfers bounded valuation witnesses to witnesses at number field places.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.B.BoundedPairLogJacobianSize
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds.TransferJacobianWitnessToPlaces
open StatementData NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2
open ArithmeticCore.Complete2 ArithmeticCore.Complete2.LogJacobianWitnessAssembly

private theorem algOfSize_mono35 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hWitness⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hWitness⟩

private theorem pair_bounded_mono2 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : PairBounded2 g P T) : PairBounded2 g' P T := by
  obtain ⟨hM, hind, hx, hB⟩ := hP
  exact ⟨hM.trans h, hind, fun c => algOfSize_mono35 h (hx c),
    fun j => ⟨(hB j).1.trans h, (hB j).2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩⟩

private theorem val_eq_of_mem7 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [RationalPoint2.val, ha]

private theorem val_mul_of_mem3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_of_mem7 z ha, val_eq_of_mem7 z hc, val_eq_of_mem7 z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem val_pow3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [val_eq_of_mem7 z ha, val_eq_of_mem7 z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem norm_pow2 (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem bound_factorial_le_of_le2 (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) {a c : ℕ}
    (h : a ≤ c) : w.bound (factorialPNat a) ≤ w.bound (factorialPNat c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorialPNat c = factorialPNat a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (factorialPNat a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (factorialPNat a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem alg_of_size_log_jacobian_and_power {G : ℕ → ℕ} (hG : Good G) (hL : Size2.BoxEstimates G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) (hT : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) {c : P.K} {e : ℕ} (he : e ≤ g)
    (hc : AlgOfSize2 g (P.x ∘ T) c) {u : Fin P.n → P.K} (hu : ∀ l, AlgOfSize2 (G g) (P.x ∘ T) (u l)) :
    AlgOfSize2 (G^[4] g) (P.x ∘ T) (P.logJacobian2 u) ∧
      AlgOfSize2 (G^[6] g) (P.x ∘ T) (c * P.logJacobian2 u ^ e) := by
  classical
  let E : IndependentParameterField := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have hg1 : g ≤ G g := hG.le_growth_iterate 1 g
  have hx0 : AlgOfSize2 g (P.x ∘ T) (P.x 0) := hP.2.2.1 0
  have hIndexJ : AlgOfSize2 (G^[4] g) (P.x ∘ T) (P.logJacobian2 u) :=
    (algOfSize_logJacobian hG hL (pair_bounded_mono2 hg1 hP) hT (algOfSize_mono35 hg1 hx0) hu).1
  refine ⟨hIndexJ, ?_⟩
  have h0 : AlgOfSize2 (G^[4] g) (P.x ∘ T) (0 : P.K) := by
    rw [Function.iterate_succ_apply']
    have h := (hL.1 E (G^[3] g) _ _ (algOfSize_mono35 (hG.le_growth_iterate 3 g) hx0)
      (algOfSize_mono35 (hG.le_growth_iterate 3 g) hx0)).2.2.2.2.2 0 (by simp)
    rw [Int.cast_zero] at h
    exact h
  have hPowBound8 : AlgOfSize2 (G^[5] g) (P.x ∘ T) (P.logJacobian2 u ^ e) := by
    have hDetAux4 := (hL.2.1 E (G^[4] g) (Fin e)).2 (Matrix.diagonal fun _ : Fin e => P.logJacobian2 u)
      (by rw [Fintype.card_fin]; exact he.trans (hG.le_growth_iterate 4 g)) fun i j => by
        rw [Matrix.diagonal_apply]
        split_ifs
        · exact hIndexJ
        · exact h0
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hDetAux4
    rw [Function.iterate_succ_apply']
    exact hDetAux4
  rw [Function.iterate_succ_apply']
  exact (hL.1 E (G^[5] g) _ _ (algOfSize_mono35 (hG.le_growth_iterate 5 g) hc) hPowBound8).2.1

end ArithmeticCore.Complete2.IdealSheafHeightBounds.TransferJacobianWitnessToPlaces

namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open StatementData NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2
open ArithmeticCore.Complete2 ArithmeticCore.Complete2.LogJacobianWitnessAssembly TransferJacobianWitnessToPlaces

theorem transfer_jacobian_witness_to_places : TransferJacobianWitnessToPlaces := by
  classical
  intro hPL G G' hLift2 hL hC hPLe hDF g P T s n e t b hP hT hs hn he ht hb hNonneg6 hDivEq2 F _ _ z w hz hw
  have hG := hLift2.1
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hLogBound := dimension_le_of_pair_bounded hP
  have hg1 : g ≤ G g := hG.le_growth_iterate 1 g
  obtain ⟨hFinite5, hSc⟩ := hC E (G g) (show Fintype.card (Fin P.n) ≤ G g by simpa using hLogBound.trans hg1)
  let S : Set P.K := {f | AlgOfSize2 (G g) (P.x ∘ T) f}
  have : Fintype S := hFinite5.fintype
  have hCardEq : Fintype.card S ≤ G^[2] g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let ι := {u : Fin P.n → S // P.logJacobian2 (fun l => (u l : P.K)) ≠ 0} × Fin n
  let weightedColumnBlocks : ι → P.K := fun j => b j.2 * P.logJacobian2 (fun l => (j.1.1 l : P.K)) ^ e
  let g₁ := G^[6] g
  have hgLeG1 : g ≤ g₁ := hG.le_growth_iterate 6 g
  have hGg1Le : G g₁ ≤ G' g := hLift2.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hsize : ∀ (u : Fin P.n → S) (i : Fin n), AlgOfSize2 (G^[4] g) (P.x ∘ T) (P.logJacobian2 fun l => (u l : P.K)) ∧
      AlgOfSize2 g₁ (P.x ∘ T) (b i * P.logJacobian2 (fun l => (u l : P.K)) ^ e) :=
    fun u i => alg_of_size_log_jacobian_and_power hG hL hP hT he (hb i) fun l => (u l).2
  have hcard : Fintype.card ι ≤ g₁ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    refine hG.up (i := 4) ?_ (by norm_num)
    refine hG.val_prod_le_add (i := 3) ((Fintype.card_subtype_le _).trans ?_) (hn.trans (hG.le_growth_iterate 3 g))
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.twice_pow_le (i := 2) hCardEq (hLogBound.trans (hG.le_growth_iterate 2 g))
  have hFBound2 : E.StructuralData g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hLogBound.trans hgLeG1, by simpa using hs.trans hgLeG1,
      fun l => algOfSize_mono35 hgLeG1 (ht l)⟩
  have hFc : E.StructuralData g₁ weightedColumnBlocks :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hLogBound.trans hgLeG1, hcard, fun j => (hsize j.1.1 j.2).2⟩
  have hVal2 : ∀ O : ValuationSubring E.K, ContainsCoords O t → ∃ j, 1 ≤ O.valuation (weightedColumnBlocks j) := by
    intro O hO
    obtain ⟨u, i, hu, hJNonneg, h1⟩ := hDF g P T s n e t b hP hT he ht hb hNonneg6 hDivEq2 O hO
    exact ⟨(⟨fun l => ⟨u l, hu l⟩, hJNonneg⟩, i), h1⟩
  have hgen : ContainsAlgebraicElementsOfSize (G g₁) E.y z := fun f hf => hz f (algOfSize_mono35 hGg1Le hf)
  obtain ⟨⟨⟨u, hJNonneg⟩, i⟩, hj⟩ := hPLe E g₁ (Fin s) ι t weightedColumnBlocks hFBound2 hFc hVal2 F z w hgen
    fun l => (hw l).trans (bound_factorial_le_of_le2 hPL w hgLeG1)
  have hGG' : G g ≤ G' g := hLift2.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  refine ⟨fun l => (u l : P.K), i, fun l => algOfSize_mono35 hGG' (u l).2, hJNonneg, ?_⟩
  have hScaleEq : b i ∈ z.A := hz _ (algOfSize_mono35 (hg1.trans hGG') (hb i))
  have hExists5 : P.logJacobian2 (fun l => (u l : P.K)) ∈ z.A :=
    hz _ (algOfSize_mono35 (hLift2.le (i := 4) le_rfl (by norm_num)) (hsize u i).1)
  have hl := (hPL F).1 w
  change 1 ≤ w.bound (factorialPNat (G g₁)) * w.norm (z.val (b i * P.logJacobian2 (fun l => (u l : P.K)) ^ e)) at hj
  rw [val_mul_of_mem3 z hScaleEq (z.A.pow_mem hExists5 e), (hl _ _).1, val_pow3 z hExists5, norm_pow2 hPL] at hj
  have hX : 0 ≤ w.norm (z.val (b i)) * w.norm (z.val (P.logJacobian2 fun l => (u l : P.K))) ^ e :=
    mul_nonneg (hl _ 1).2.2.1 (pow_nonneg (hl _ 1).2.2.1 e)
  exact hj.trans (mul_le_mul_of_nonneg_right (bound_factorial_le_of_le2 hPL w hGg1Le) hX)

end ArithmeticCore.Complete2.IdealSheafHeightBounds
