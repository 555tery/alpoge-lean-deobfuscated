/- Reading edition
Bounds selected coordinates, their inverses and products involving powers of inverse
coordinates by iterating the growth function in the box estimates.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.C.ChartEvaluationAndJacobianRatios

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveValuationJacobianWitness
open StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7.HeightTransfer2

variable {G : ℕ → ℕ}

theorem iterate_mono_of_le4 (hG : Good G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG.lowerTail _).le

def coordinateSizeData (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    IndependentParameterField :=
  ⟨P.K, Fin P.n, P.x ∘ T, h⟩

theorem pairBounded_n_le_and_M_lt {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  obtain ⟨j₀, -⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
  have := Fintype.card_le_of_injective T hinj
  simp only [Fintype.card_fin] at this
  exact ⟨by omega, hM⟩

theorem algOfSize_div2 (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) (E : IndependentParameterField) {g : ℕ} {a b : E.K}
    (ha : AlgOfSize2 g E.y a) (hb : AlgOfSize2 g E.y b) : AlgOfSize2 (G (G g)) E.y (a / b) := by
  have hb' := (additionLawsExistIff.1 E g b b hb hb).2.2.2.1
  have ha' := EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 ha (hG.lowerTail g).le
  rw [div_eq_mul_inv]
  exact (additionLawsExistIff.1 E (G g) a b⁻¹ ha' hb').2.1

theorem algOfSize_inv (additionLawsExistIff : Size2.BoxEstimates G) (E : IndependentParameterField) {g : ℕ} {a : E.K} (ha : AlgOfSize2 g E.y a) :
    AlgOfSize2 (G g) E.y a⁻¹ :=
  (additionLawsExistIff.1 E g a a ha ha).2.2.2.1

theorem alg_of_size_coord_and_inv (additionLawsExistIff : Size2.BoxEstimates G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : PairBounded2 g P T) (c : Fin P.n) :
    AlgOfSize2 (G g) (P.x ∘ T) (P.x (T c)) ∧ AlgOfSize2 (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := by
  set E := coordinateSizeData P T hP.2.1
  have h : AlgOfSize2 (G g) E.y (P.x (T c)) :=
    (additionLawsExistIff.1 E g (P.x 0) (P.x 0) (hP.2.2.1 0) (hP.2.2.1 0)).2.2.2.2.1 c
  exact ⟨h, algOfSize_inv additionLawsExistIff E h⟩

theorem alg_of_size_mul_inv_coord_prod_pow (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) {e : ℕ} (he : e ≤ g) {a : P.K}
    (ha : AlgOfSize2 g (P.x ∘ T) a) :
    AlgOfSize2 (G (G (G g))) (P.x ∘ T) (a * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  set E := coordinateSizeData P T hP.2.1
  let d : Option (Fin P.n × Fin e) → P.K := fun o => o.elim a fun p => (P.x (T p.1))⁻¹
  have hDetAux4 : (Matrix.diagonal d).det = a * (∏ c, (P.x (T c))⁻¹) ^ e := by
    rw [Matrix.det_diagonal, Fintype.prod_option, Fintype.prod_prod_type, ← Finset.prod_pow]
    simp [d]
  have hg₁ : g ≤ G g := (hG.lowerTail g).le
  have ha₁ : AlgOfSize2 (G g) E.y a := EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 ha hg₁
  have ha₂ : AlgOfSize2 (G (G g)) E.y a := EffectiveDerivationBounds.HasBoundedGaussianWitness.alg_of_size_mono2 ha₁ (hG.lowerTail _).le
  have hZeroTerm : AlgOfSize2 (G (G g)) E.y 0 := by
    simpa using (additionLawsExistIff.1 E (G g) a a ha₁ ha₁).2.2.2.2.2 0 (by simp)
  have hentry : ∀ i j, AlgOfSize2 (G (G g)) E.y (Matrix.diagonal d i j) := by
    intro i j
    show AlgOfSize2 (G (G g)) (P.x ∘ T) (Matrix.diagonal d i j)
    rw [Matrix.diagonal_apply]
    split_ifs
    · rcases i with _ | p
      · exact ha₂
      · exact (alg_of_size_coord_and_inv additionLawsExistIff hP p.1).2
    · exact hZeroTerm
  have hcard : Fintype.card (Option (Fin P.n × Fin e)) ≤ G (G g) := by
    have hn := (pairBounded_n_le_and_M_lt hP).1
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h₁ : P.n * e + 1 ≤ (g + 2) ^ 2 := by nlinarith
    have h₂ : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h₁.trans (h₂.trans ((hG.2 g).trans (hG.lowerTail _).le))
  rw [← hDetAux4]
  exact (additionLawsExistIff.2.1 E (G (G g)) _).2 (Matrix.diagonal d) hcard hentry

end ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveValuationJacobianWitness
