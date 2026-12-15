import RationalAbc.Elimination.RemoveHigherCoordinate

/-!
# Iterated reduction to level zero

Project 11, P.M21694. Original mathematics: Alpöge–Anonymous–Claude.
The nonzero-level coordinates are in bijection with Fin r × Fin m.
Remove a maximal-level coordinate at each step, preserving downward
closure, and increase the derivative budget by 2δ. The complement size
increases by one, so the original uniform prime threshold suffices.
After r*m steps apply the closed-support power bound once more.
The original two mathematical inputs remain explicit.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · lines 58–62
def ReduceToLevelZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ) (Q : WittCoordinatePolynomial K (constantDepth r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ weightAtMost p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ → (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : WittCoordinatePolynomial K (constantDepth r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ MvPolynomial.supported K {v | v.1.2 = 0} ∧
      R ∈ derivativeIdeal p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧ R ∈ weightAtMost p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

-- Project 11 · P.M00775 · line 89
def ReduceToLevelZeroFromInputs : Prop := PowerBoundForClosedSupport → RemoveHigherCoordinate → ReduceToLevelZero

-- Project 11 · P.M21694 · line 8 · adapted
private def higherCoordinatesEquiv (r m : ℕ) :
    ({v : WittCoordIdx (constantDepth r (m + 1)) | v.1.2 = 0}ᶜ : Set (WittCoordIdx (constantDepth r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [constantDepth] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [constantDepth]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, hv⟩ := v
    have h₂ : j ≠ 0 := hv
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

-- Project 11 · P.M21694 · line 25 · adapted
private theorem higherCoordinates_card (r m : ℕ) :
    ({v : WittCoordIdx (constantDepth r (m + 1)) | v.1.2 = 0}ᶜ : Set (WittCoordIdx (constantDepth r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (higherCoordinatesEquiv r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]

-- Project 11 · P.M21694 · line 29 · adapted
private theorem levelZero_closed (r m : ℕ) : ClosedCoordinateSupport {v : WittCoordIdx (constantDepth r (m + 1)) | v.1.2 = 0} := by
  intro v hv u _ hu
  simp only [Set.mem_ofPred_eq] at hv ⊢
  omega

-- Project 11 · P.M21694 · line 34 · adapted
private theorem remove_maximal_preserves_closed {r m : ℕ} {S : Set (WittCoordIdx (constantDepth r (m + 1)))} (hS : ClosedCoordinateSupport S) {y : WittCoordIdx (constantDepth r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : WittCoordIdx (constantDepth r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) : ClosedCoordinateSupport (S \ {y}) := by
  intro v hv u hu₁ hu₂
  refine ⟨hS v hv.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨hv.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact hv.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

-- Project 11 · P.M21694 · line 43 · adapted
private theorem iterate_remove_higher (hRemove : RemoveHigherCoordinate) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : WittCoordinatePolynomial K (constantDepth r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ weightAtMost p _ K 1 γ) (hδ : 0 < δ)
    (hδγ : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (WittCoordIdx (constantDepth r (m + 1)))) (c : ℝ), ClosedCoordinateSupport S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → HasSupportedWitness (derivativeIdeal p c Q) S →
      HasSupportedWitness (derivativeIdeal p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ hWitness
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using hWitness
  | succ n ih =>
    intro S c hS hsub hn hc hWitness
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have hNonempty : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr hNonempty)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have hMax : ∀ v ∈ S \ {v : WittCoordIdx (constantDepth r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v hv =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr hv)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have hRemoved := hRemove p K r m S y Q c γ δ e hS hy0 hγ hδ hδγ he hpk hWitness
    have hCardS := Set.ncard_add_ncard_compl S
    have hCardRemoved := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have hCardPos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (remove_maximal_preserves_closed hS hy0 hMax)
      (fun v hv => ⟨hsub hv, by rintro rfl; exact hy0 hv⟩) hn' (by omega) hRemoved
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

-- Project 11 · P.M21694 · line 88 · adapted
theorem reduce_to_level_zero : ReduceToLevelZeroFromInputs := by
  intro hPower hRemove p _ K _ _ _ r m Q γ δ e hQ hγ hδ hδγ he hp
  have hstart : HasSupportedWitness (derivativeIdeal p 0 Q) (Set.univ : Set (WittCoordIdx (constantDepth r (m + 1)))) :=
    ⟨Q, self_mem_derivativeIdeal (p := p) (by norm_num) Q, hQ, by simp [MvPolynomial.supported_univ]⟩
  have hWitness := iterate_remove_higher hRemove p K r m Q γ δ e hγ hδ hδγ he hp (r * m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, higherCoordinates_card]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, hWeight⟩ :=
    hPower p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e (levelZero_closed r m) hγ hδ hδγ he hWitness
  rw [higherCoordinates_card] at hWeight
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, hWeight⟩


/-- Integrated level-zero reduction, conditional only on the derivative
criterion of P.M55106. All other original hypotheses are supplied above. -/
theorem reduce_to_level_zero_of_derivative
    (hd : NonzeroLevelZeroDerivative) : ReduceToLevelZero :=
  reduce_to_level_zero closed_support_power_bound
    (remove_higher_coordinate_of_level_zero_derivative hd)

/-- Integrated reduction: only the original Witt prime-power identity remains
explicit at this composition point. The imported candidate proofs still
require joint kernel verification. -/
theorem reduce_to_level_zero_of_prime_power
    (h : WittPrimePowerIdentity) : ReduceToLevelZero :=
  reduce_to_level_zero_of_derivative (nonzero_level_zero_derivative_of_prime_power h)

end RationalAbcReading.Elimination
