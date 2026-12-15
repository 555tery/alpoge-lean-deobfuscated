/- Reading edition
Proves a transfer statement for lifted growth functions, using monotonicity of algebraic
size and factorial place bounds together with point evaluation homomorphism rules.
-/

module
public import P.Arithmetic.B.BoundedPairLogJacobianSize
public import P.Arithmetic.L.LocalRingsAndPointEvaluation
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2
open LogJacobianWitnessAssembly

private theorem alg_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hWitness⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hWitness⟩

private theorem val_eq_map_of_mem {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A) :
    z.val a = z.φ ⟨a, ha⟩ := by
  simp [RationalPoint2.val, ha]

private theorem val_mul_of_mem3 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {a c : K} (ha : a ∈ z.A)
    (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [val_eq_map_of_mem z ha, val_eq_map_of_mem z hc, val_eq_map_of_mem z (z.A.mul_mem ha hc)]
  exact map_mul z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem val_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_eq_map_of_mem z z.A.zero_mem]
  exact map_zero z.φ

private theorem bound_factorial_mono (hPL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) {a c : ℕ}
    (h : a ≤ c) : w.bound (factorialPNat a) ≤ w.bound (factorialPNat c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorialPNat c = factorialPNat a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (factorialPNat a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (factorialPNat a) 1).1) (hl ⟨m, hm0⟩ 1).1

theorem lifted_place_bound_holds : LogJacobianWitnessAssembly := by
  intro hPL G G' hLift2 hL hC hPLe g P T s t b hP hT hs ht hb hF F _ _ z w hz hw
  have hG := hLift2.1
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hn := dimension_le_of_pair_bounded hP
  obtain ⟨hFinite5, hSc⟩ := hC E g (show Fintype.card (Fin P.n) ≤ g by simpa using hn)
  let S : Set P.K := {f | AlgOfSize2 g (P.x ∘ T) f}
  have : Fintype S := hFinite5.fintype
  have hCardEq : Fintype.card S ≤ G g := by
    rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact hSc
  let g₁ := G^[4] g
  have hgLeG1 : g ≤ g₁ := hG.le_growth_iterate 4 g
  have hGg1Le : G g₁ ≤ G' g := hLift2.le (i := 5) (Function.iterate_succ_apply' G 4 g).ge (by norm_num)
  have hsize : ∀ u : Fin P.n → S, AlgOfSize2 (G^[3] g) (P.x ∘ T) (P.logJacobian2 fun i => (u i : P.K)) ∧
      AlgOfSize2 (G^[4] g) (P.x ∘ T) (b * P.logJacobian2 fun i => (u i : P.K)) :=
    fun u => algOfSize_logJacobian hG hL hP hT hb fun i => (u i).2
  have hcard : Fintype.card (Fin P.n → S) ≤ g₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.up (hG.twice_pow_le (i := 1) (by simpa using hCardEq) (hn.trans (hG.le_growth_iterate 1 g))) (by norm_num)
  have hFBound2 : E.StructuralData g₁ t :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans hgLeG1, by simpa using hs.trans hgLeG1,
      fun l => alg_of_size_mono hgLeG1 (ht l)⟩
  have hFc : E.StructuralData g₁ fun u : Fin P.n → S => b * P.logJacobian2 fun i => (u i : P.K) :=
    ⟨show Fintype.card (Fin P.n) ≤ g₁ by simpa using hn.trans hgLeG1, hcard, fun u => (hsize u).2⟩
  have hVal2 : ∀ O : ValuationSubring E.K, ContainsCoords O t →
      ∃ u : Fin P.n → S, 1 ≤ O.valuation (b * P.logJacobian2 fun i => (u i : P.K)) := by
    intro O hO
    obtain ⟨u, hu, h1⟩ := hF O hO
    exact ⟨fun i => ⟨u i, hu i⟩, h1⟩
  have hgen : ContainsAlgebraicElementsOfSize (G g₁) E.y z := fun f hf => hz f (alg_of_size_mono hGg1Le hf)
  obtain ⟨j, hj⟩ := hPLe E g₁ (Fin s) (Fin P.n → S) t _ hFBound2 hFc hVal2 F z w hgen
    fun l => (hw l).trans (bound_factorial_mono hPL w hgLeG1)
  set u : Fin P.n → P.K := fun i => (j i : P.K)
  have hScaleEq : b ∈ z.A := hz b (alg_of_size_mono (hLift2.le (i := 0) le_rfl (by norm_num)) hb)
  have hExists5 : P.logJacobian2 u ∈ z.A := hz _ (alg_of_size_mono (hLift2.le (i := 3) le_rfl (by norm_num)) (hsize j).1)
  have hLamBound2 := (hPL F).1 w
  have hLogTwo3 := (hPL F).2.1 w
  have hj' : 1 ≤ w.bound (factorialPNat (G g₁)) * (w.norm (z.val b) * w.norm (z.val (P.logJacobian2 u))) := by
    rw [← (hLamBound2 _ _).1, ← val_mul_of_mem3 z hScaleEq hExists5]
    exact hj
  have hB1 : 1 ≤ w.bound (factorialPNat (G g₁)) := (hLogTwo3 _ 1).1
  have hnb := (hLamBound2 (z.val b) 1).2.2.1
  have hCtl := (hLamBound2 (z.val (P.logJacobian2 u)) 1).2.2.1
  have hpos : 0 < w.norm (z.val b) * w.norm (z.val (P.logJacobian2 u)) := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hNonneg6 : 0 < w.norm (z.val b) := lt_of_le_of_ne hnb fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl _ hpos
  have hJNonneg : 0 < w.norm (z.val (P.logJacobian2 u)) :=
    lt_of_le_of_ne hCtl fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
  refine ⟨u, fun i => (j i).2, fun h0 => ?_, ?_⟩
  · rw [h0, val_zero2, ((hLamBound2 0 1).2.2.2.1).2 rfl] at hJNonneg
    exact lt_irrefl _ hJNonneg
  · have hlog : 0 ≤ Real.log (w.bound (factorialPNat (G g₁))) + Real.log (w.norm (z.val b)) +
        Real.log (w.norm (z.val (P.logJacobian2 u))) := by
      rw [← Real.log_mul (by positivity) hNonneg6.ne', ← Real.log_mul (by positivity) hJNonneg.ne']
      exact Real.log_nonneg (by rw [mul_assoc]; exact hj')
    have hBLe2 := Real.log_le_log (by positivity) (bound_factorial_mono hPL w hGg1Le)
    linarith

end ArithmeticCore.Complete2
