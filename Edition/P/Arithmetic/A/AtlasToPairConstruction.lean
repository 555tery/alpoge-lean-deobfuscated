/- Reading edition
Builds a pair from an atlas chart with a dual derivation basis, and proves it is bounded
and admissible with coordinates matching the atlas transcendence basis.
-/

module
public import P.Arithmetic.P.PairToAtlasTransferStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasInequalityTransfer
open StatementData NumberField Height Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2 ArithmeticCore.V.SchemeSetting2 Variety2
open MvPolynomial

variable {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ}

private theorem bounded_mono {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : g ≤ g')
    (hQ : Bounded2 g Q) : Bounded2 g' Q :=
  ⟨hQ.1.trans h, hQ.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem algOfSize_mono37 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono h hb, hz⟩

private theorem algOfSize_one6 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize2 g y (1 : K) := by
  classical
  have hNonzero : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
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

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

def atlasPair (𝒜 : V.Atlas2 q s) (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : Pair where
  K := V.K
  M := s
  x := Fin.cons 1 (𝒜.t 0)
  x_zero := rfl
  x_ne := Fin.cases one_ne_zero (𝒜.ne_zero 0)
  auxProof := by
    refine eq_top_iff.2 (le_trans (le_of_eq 𝒜.adjoinTop.symm) (IntermediateField.adjoin.mono _ _ _ ?_))
    rintro _ ⟨j, rfl⟩
    exact ⟨j.succ, rfl⟩
  n := V.dim
  shiftDerivation := shiftDerivation
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => MvPolynomial.isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def atlasCoordinateIndex (𝒜 : V.Atlas2 q s) : Fin V.dim → Fin (s + 1) := fun i => (𝒜.base i).succ

theorem atlas_pair_coords_eq_tau (𝒜 : V.Atlas2 q s) (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) :
    (atlasPair 𝒜 shiftDerivation).x ∘ atlasCoordinateIndex 𝒜 = 𝒜.τ := by
  funext i
  rfl

theorem atlas_pair_bounded {𝒜 : V.Atlas2 q s} {g g' : ℕ} (h : 𝒜.Size2 g) (hg : g + 1 ≤ g')
    (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) : PairBounded2 g' (atlasPair 𝒜 shiftDerivation) (atlasCoordinateIndex 𝒜) := by
  obtain ⟨hqs, ht⟩ := h
  refine ⟨?_, 𝒜.independent, fun b => ?_, fun _ => bounded_one g'⟩
  · change s + 1 ≤ g'
    omega
  · change AlgOfSize2 g' 𝒜.τ ((Fin.cons 1 (𝒜.t 0) : Fin (s + 1) → V.K) b)
    refine Fin.cases ?_ (fun j => ?_) b
    · exact algOfSize_one6 _ (by omega)
    · exact algOfSize_mono37 (by omega) (ht 0 j)

theorem atlas_pair_admissible (𝒜 : V.Atlas2 q s) (shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (hDual15 : ∀ a b, shiftDerivation b (𝒜.τ a) = if a = b then 1 else 0) : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 (atlasPair 𝒜 shiftDerivation) (atlasCoordinateIndex 𝒜) := by
  intro i j
  exact hDual15 i j

end ArithmeticCore.Complete2.AtlasInequalityTransfer
