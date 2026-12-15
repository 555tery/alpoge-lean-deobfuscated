/- Reading edition
Counts positive-level Witt coordinates and successively removes maximal levels while
preserving downward closure, increasing the derivative weight budget by twice the
threshold per removal.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private def positiveLevelCoordEquiv (r m : ℕ) :
    ({v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}ᶜ : Set (CoordIndex (constantDepth r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [constantDepth] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [constantDepth]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, hWitness⟩ := v
    have h₂ : j ≠ 0 := hWitness
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem ncard_positive_level_coords (r m : ℕ) :
    ({v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}ᶜ : Set (CoordIndex (constantDepth r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (positiveLevelCoordEquiv r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem lowest_coords_downward_closed (r m : ℕ) : IsLevelDownwardClosed {v : CoordIndex (constantDepth r (m +
    1)) | v.1.2 = 0} := by
  intro v hWitness u _ hu
  simp only [Set.mem_ofPred_eq] at hWitness ⊢
  omega

private theorem downward_closed_remove_max_level {r m : ℕ} {S : Set (CoordIndex (constantDepth r (m + 1)))} (hS :
    IsLevelDownwardClosed S) {y : CoordIndex (constantDepth r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) : IsLevelDownwardClosed (S \ {y}) := by
  intro v hWitness u hu₁ hu₂
  refine ⟨hS v hWitness.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨hWitness.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact hWitness.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem eliminate_remaining_higher_coords (hInduction7 : RemovePositiveLevelCoordinate) (p :
    ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : CoordPolynomial K (constantDepth r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ weightAtMost p _ K 1 γ) (hδ : 0 < δ)
    (hUpper8 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (CoordIndex (constantDepth r (m + 1)))) (c : ℝ), IsLevelDownwardClosed S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → HasSupportedNonzero (derivativeIdeal p c Q) S →
      HasSupportedNonzero (derivativeIdeal p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ hBase25
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using hBase25
  | succ n ih =>
    intro S c hS hsub hn hc hBase25
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have hRestNonempty : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr hRestNonempty)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have hHeightLeY : ∀ v ∈ S \ {v : CoordIndex (constantDepth r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v hWitness =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr hWitness)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have hDropApplied := hInduction7 p K r m S y Q c γ δ e hS hy0 hγ hδ hUpper8 he hpk hBase25
    have hCardCompl := Set.ncard_add_ncard_compl S
    have hCardComplErase := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have hCardPos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (downward_closed_remove_max_level hS hy0 hHeightLeY)
      (fun v hWitness => ⟨hsub hWitness, by rintro rfl; exact hy0 hWitness⟩) hn' (by omega) hDropApplied
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem reduceToLevelZero : BasePowerOfCoordinateRemoval := by
  intro hInd hInduction7 p _ K _ _ _ r m Q γ δ e hQ hγ hδ hUpper8 he hp
  have hstart : HasSupportedNonzero (derivativeIdeal p 0 Q) (Set.univ : Set (CoordIndex (constantDepth r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [indexWeight], by rw [D_zero]; rfl⟩, hQ, by simp [MvPolynomial.supported_univ]⟩
  have hBase25 := eliminate_remaining_higher_coords hInduction7 p K r m Q γ δ e hγ hδ hUpper8 he hp (r *
      m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, ncard_positive_level_coords]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, hEst⟩ :=
    hInd p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e (lowest_coords_downward_closed r m) hγ hδ hUpper8 he hBase25
  rw [ncard_positive_level_coords] at hEst
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, hEst⟩

end ArithmeticCore.PolynomialElimination
