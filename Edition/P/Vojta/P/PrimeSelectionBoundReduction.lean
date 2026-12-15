/- Reading edition
Proves monotonicity of weighted polynomial spaces and derives prime selection bounds from
the assumed constant estimates and number field vanishing reduction.
-/

module
public import P.Arithmetic.U.UniformHeightBoundsFromRuleExposure
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.PrimeSelectionBound
open ArithmeticCore AuxiliaryTheory.CoordinateModels.WittPolynomials

theorem weightAtMost_mono10 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {a b : ℝ} (h : a ≤ b) :
    weightAtMost p dep K ω a ≤ weightAtMost p dep K ω b := by
  intro f hf
  rw [weightAtMost, MvPolynomial.mem_restrictSupport_iff] at hf ⊢
  exact fun m hm => (show indexWeight p ω m ≤ a from hf hm).trans h

theorem null_mono_of_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → CoordPolynomial K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ U j := by
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 hk
  have h0 : relationSpace p K n k r ≤ relationSpace p K n k' r :=
    Submodule.map_mono (inf_le_inf_left _ (weightAtMost_mono10 p _ K 1 hk'))
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf_right _ (weightAtMost_mono10 p _ K 1 hk'))
      (iInf_mono fun f => Submodule.mul_le.2 fun a ha b hb =>
        Submodule.mul_mem_mul (sup_le_sup (sup_le_sup le_rfl h0) ih ha) (weightAtMost_mono10 p _ K 1 hk' hb)))

theorem prime_selection_bound_of_le {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k k' J₀ Q : ℕ} (hk : 0 < k)
    (hKLe : k ≤ k') (h : NumberFieldPrimeSelectionBound d ι κ n s k' J₀ Q) : NumberFieldPrimeSelectionBound d ι κ n s k J₀ Q := by
  intro F _ _ hF J z ρ u g τ γ M hkLe hD hz hρ hu hM hMk
  have hk' : (k : ℝ) ≤ k' := Nat.cast_le.2 hKLe
  have hJNonneg : 0 ≤ J := le_trans (Nat.cast_nonneg _) hkLe
  have hinv : 1 / (k' : ℝ) ≤ 1 / k := one_div_le_one_div_of_le (Nat.cast_pos.2 hk) hk'
  obtain ⟨p, hp, σ, h1, h2, h3, h4⟩ := h F hF J z ρ u g τ γ M hkLe hD hz
    (fun i => ⟨(hρ i).1.trans hKLe, (hρ i).2⟩)
    (fun j hj => ⟨(hu j hj).1.trans hKLe, (hu j hj).2.1, (hu j hj).2.2.1,
      le_trans (by linarith) (hu j hj).2.2.2⟩)
    hM (hMk.trans (mul_le_mul_of_nonneg_right hk' hJNonneg))
  exact ⟨p, hp, σ, h1, lt_of_le_of_lt hKLe h2, h3, fun G hG => h4 G (null_mono_of_le hKLe _ _ _ _ s hG)⟩

theorem prime_selection_bound_of_reduction {importedConstantSizeC importedBlockSize : ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction importedConstantSizeC) (hO : numberFieldVanishingReduction importedBlockSize) :
    PrimeSelectionBoundExists := by
  intro d ι κ _ _ n s k hn hk
  obtain ⟨m, hm⟩ : ∃ m, m = max k (max (Fintype.card ι) (max (Fintype.card κ) (max d (max n s)))) := ⟨_, rfl⟩
  have hkLeM : k ≤ m := by omega
  have hCardIota : Fintype.card ι ≤ m := by omega
  have hCardKappa : Fintype.card κ ≤ m := by omega
  have hdm : d ≤ m := by omega
  have hnm : n ≤ m := by omega
  have hsLeM : s ≤ m := by omega
  have hsq : m * m ≤ importedBlockSize m := by rw [← sq]; exact hO.1 m
  have hmLe : m ≤ importedBlockSize m := le_trans (Nat.le_mul_of_pos_left m (by omega)) hsq
  obtain ⟨𝒯, hT, h⟩ := hC (ι × Fin d) (κ × Fin d) Unit n s (importedBlockSize m)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul hCardIota hdm).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul hCardKappa hdm).trans hsq)
    (by rw [Fintype.card_unit]; omega) hn (hnm.trans hmLe) (hsLeM.trans hmLe)
  obtain ⟨J₀, Q, hH⟩ := exists_common_grade_exposure hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, prime_selection_bound_of_le hk hkLeM (hO.2 d ι κ n s m _ _ hCardIota hCardKappa hdm hn hnm hsLeM (h J₀ Q hH))⟩

end ArithmeticCore.V.PrimeSelectionBound
