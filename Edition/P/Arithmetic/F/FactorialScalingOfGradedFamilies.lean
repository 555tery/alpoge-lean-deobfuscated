/- Reading edition
Establishes monotonicity properties for size bounds and controls graded families scaled by
a factorial or its reciprocal using four growth function iterations.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.ValuationTransferReduction
open StatementData NumberField Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2

private theorem bounded_mono149 {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hgh : g ≤ h) (hP : Bounded2 g P) :
    Bounded2 h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ} (hgh : g ≤ h)
    (hx : AlgOfSize2 g y x) : AlgOfSize2 h y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono149 hgh hb, hz⟩

theorem gradedFamily_mono3 (E : IndependentParameterField) {ι : Type} [Fintype ι] {w : ι → E.K} {g h : ℕ} (hgh : g ≤ h) (hw : E.StructuralData g w) :
    E.StructuralData h w :=
  ⟨hw.1.trans hgh, hw.2.1.trans hgh, fun l => alg_of_size_mono2 hgh (hw.2.2 l)⟩

theorem contains_bounded_elements_antitone {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : RationalPoint2 K F} {e e' : ℕ} (hee : e' ≤ e)
    (hz : ContainsAlgebraicElementsOfSize e y z) : ContainsAlgebraicElementsOfSize e' y z :=
  fun f hf => hz f (alg_of_size_mono2 hee hf)

private theorem self_le_of_isGrowthFunction3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

theorem iterate_mono_in_count {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) hij
  rw [Function.iterate_succ_apply']
  exact self_le_of_isGrowthFunction3 hG _

private theorem algOfSize_zero13 {τ K : Type} [CommRing K] (y : τ → K) {n : ℕ} (hn : 1 ≤ n) :
    AlgOfSize2 n y (0 : K) := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hn
  · simp [MvPolynomial.support_X, MvPolynomial.coeff_X, Nat.one_le_two_pow]

theorem graded_family_factorial_scale {G : ℕ → ℕ} (hG : Good G) (hL : Size2.ArithmeticSizeBounds G) (E : IndependentParameterField) (g : ℕ) {α : Type}
    [Fintype α] (a : α → E.K) (ha : E.StructuralData g a) (c : ℚ) (hc : c = g.factorial ∨ c = (g.factorial : ℚ)⁻¹) :
    E.StructuralData (G^[4] g) (fun i => a i * c) ∧ AlgOfSize2 (G^[4] g) E.y (c : E.K) := by
  have hle : ∀ n, g ≤ G^[n] g := fun n => iterate_mono_in_count hG (Nat.zero_le n) g
  have hFactor2 : g.factorial ≤ G g :=
    calc g.factorial ≤ g ^ g := Nat.factorial_le_pow g
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have hGOne : 1 ≤ G g := (Nat.one_le_pow _ _ (by omega)).trans (hG.2 g)
  obtain ⟨k, hk⟩ : ∃ k : E.K, k = ((g.factorial : ℤ) : E.K) := ⟨_, rfl⟩
  have hkBound6 : AlgOfSize2 (G^[2] g) E.y k := by
    rw [hk]
    exact (hL E (G g) 0 0 (algOfSize_zero13 E.y hGOne) (algOfSize_zero13 E.y hGOne)).2.2.2.2.2 _
      (by rw [Int.natAbs_natCast]; exact hFactor2.trans Nat.lt_two_pow_self.le)
  have hai : ∀ n i, AlgOfSize2 (G^[n] g) E.y (a i) := fun n i => alg_of_size_mono2 (hle n) (ha.2.2 i)
  have hkInv2 : AlgOfSize2 (G^[3] g) E.y k⁻¹ := (hL E (G^[2] g) k k hkBound6 hkBound6).2.2.2.1
  have hcard : Fintype.card E.τ ≤ G^[4] g ∧ Fintype.card α ≤ G^[4] g :=
    ⟨ha.1.trans (hle 4), ha.2.1.trans (hle 4)⟩
  rcases hc with rfl | rfl
  · have hCast8 : (((g.factorial : ℚ)) : E.K) = k := by simp [hk]
    simp only [hCast8]
    have hThreeLtFour : G^[3] g ≤ G^[4] g := iterate_mono_in_count           hG (by norm_num) g
    have hTwentyFour : G^[2] g ≤ G^[4] g := iterate_mono_in_count           hG (by norm_num) g
    exact ⟨⟨hcard.1, hcard.2, fun i => alg_of_size_mono2            hThreeLtFour
      ((hL E (G^[2] g) (a i) k (hai 2 i) hkBound6).2.1 : AlgOfSize2 (G^[3] g) E.y (a i * k))⟩, alg_of_size_mono2 hTwentyFour hkBound6⟩
  · have hCast8 : (((g.factorial : ℚ)⁻¹ : ℚ) : E.K) = k⁻¹ := by simp [hk]
    simp only [hCast8]
    exact ⟨⟨hcard.1, hcard.2, fun i => (hL E (G^[3] g) (a i) k⁻¹  (hai 3 i) hkInv2).2.1⟩,
      alg_of_size_mono2 (iterate_mono_in_count hG (i := 3) (j := 4)                       (by norm_num) g) hkInv2⟩

end ArithmeticCore.Complete2.ValuationTransferReduction
