/- Reading edition
Computes the Gram pairing of weights supported at one level and uses frame extension and
row operations to represent block combinations in a common expanded frame.
-/

import P.NumberFields.T.TwoCoordinateLevelCompatibility

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace ExpandedFrameAveraging

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ}

def singleLevelWeights {ρ : Type} (j : Fin n) (c : ρ → ℝ≥0) : ρ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j then c q.1 else 0

theorem singleLevelWeights_smul {ρ : Type} (j : Fin n) (t : ℝ≥0) (c : ρ → ℝ≥0) : singleLevelWeights j (t • c) =
    t • singleLevelWeights j c := by
  funext q
  simp only [singleLevelWeights, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem singleLevelWeights_gram {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (j : Fin n) (c d : ρ → ℝ≥0) :
    ∑ x, ∑ y, (singleLevelWeights j c x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram ρ n κ x y * singleLevelWeights j d y =
      ((j : ℕ) + 1) * κ * ∑ r, (c r : ℝ) * d r := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [singleLevelWeights, h]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ h => by simp [EffectiveMixedShimuraModelForm.blockMinGram, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun j' _ h => by simp [singleLevelWeights, h]) (by simp)]
  simp [singleLevelWeights, EffectiveMixedShimuraModelForm.blockMinGram]
  ring

omit [Fact p.Prime] in
theorem nondegenerate_sum_left {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (V : B → SampleDomain → ZMod (p ^ n))
    (hU : Uniform2 fun ω α => Sum.elim Z V α ω) : Uniform2 fun ω α => Z α ω := by
  let f : (A ⊕ B → ZMod (p ^ n)) →+ (A → ZMod (p ^ n)) :=
    { toFun := fun g a => g (Sum.inl a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hU.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f fun g => ⟨Sum.elim g 0, rfl⟩)

omit [NeZero p] in
theorem isFrame_updateRow_add_smul {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (ResidueClosureWittVectors p)}
    {α γ : σ}
    (hαγ : α ≠ γ) (s : ResidueClosureWittVectors p) (hw : IsFrame2 w) : IsFrame2 (w.updateRow α (w α + s • w γ)) := by
  rw [IsFrame2, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, ((w.updateRow α (w α + s • w γ)) x l).coeff 0 =
      (w x l).coeff 0 + if x = α then s.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    by_cases hx : x = α
    · subst hx
      simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [hx]
  have key := hw (g + Pi.single γ (g α * s.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx
    simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

variable {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ}

theorem combination_zero2 (hξ : WittFrameCombinationLaws ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (hU : Uniform2 fun ω α => Z α ω)
    (hw : IsFrame2 w) :
    ξ Z w 0 = 0 := by
  simpa using hξ.smul Z w 0 0 hU hw

theorem finsetBoxSum_frame_combination (hξ : WittFrameCombinationLaws ζ ξ κ) {A σ ι : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (hU : Uniform2 fun ω α => Z α ω)
    (hw : IsFrame2 w)
    (s : Finset ι) (g : ι → σ × Fin n → ℝ≥0) :
    PrimeCoordinates.coneSum s (fun x => ξ Z w (g x)) = ξ Z w (∑ x ∈ s, g x) := by
  have key : ∀ l : List ι, (l.map fun x => ξ Z w (g x)).foldr (· ⊞₂ ·) 0 = ξ Z w (l.map g).sum := by
    intro l
    induction l with
    | nil => exact (combination_zero2 hξ Z w hU hw).symm
    | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons,
                       hξ.add Z w _ _ hU hw]
  rw [PrimeCoordinates.coneSum, key, Finset.sum_map_toList]

theorem singleLevel_combination_eq_single_row (hξ : WittFrameCombinationLaws ζ ξ κ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [DecidableEq ρ]
    (Z : A → SampleDomain → ZMod (p ^ n)) (M : Matrix ρ A (ResidueClosureWittVectors p)) (hU : Uniform2 fun ω α => Z α ω)
    (hM : IsFrame2 M) (j : Fin n)
    (r : ρ) {v : A → ResidueClosureWittVectors p} (hWitness : M r = v) :
    ξ Z M (singleLevelWeights j (Pi.single r 1)) = ξ Z (singleRowMatrix v) (Pi.single ((), j) 1) := by
  rw [hξ.sub Z M ⟨fun _ : Unit => r, fun _ _ _ => rfl⟩ _ hU hM ?_]
  · subst hWitness
    congr 1
    funext q
    obtain ⟨⟨⟩, j'⟩ := q
    show singleLevelWeights j (Pi.single r 1) (r, j') =
        (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) ((), j')
    simp [singleLevelWeights, Pi.single_apply]
  · rintro ⟨r', j'⟩ hr
    have : r' ≠ r := fun h => hr ⟨(), h.symm⟩
    simp [singleLevelWeights, this]

theorem frame_combination_extend_zero (hξ : WittFrameCombinationLaws ζ ξ κ) {A B σ : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (V : B → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p))
    (a : σ × Fin n → ℝ≥0) (hU : Uniform2 fun ω α => Sum.elim Z V α ω) (hw : IsFrame2 w) :
    ξ Z w a = ξ (Sum.elim Z V) (Matrix.of fun s => Sum.elim (w s) 0) a := by
  let P : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = Sum.inl α then 1 else 0
  have e : ∀ α ω, ∑ β, (P α β : ZMod (p ^ n)) * Sum.elim Z V β ω = Z α ω := fun α ω => by
    simp [P]
  have h := hξ.pull (Sum.elim Z V) P w a hU (by simp only [e]; exact nondegenerate_sum_left Z V hU) hw
  simp only [e] at h
  rw [h]
  congr 1
  ext s β
  cases β <;> simp [P, Matrix.mul_apply]

theorem frame_combination_updateRow_sum (hξ : WittFrameCombinationLaws ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (a : σ × Fin n → ℝ≥0) (α : σ)
    (χ : σ → ResidueClosureWittVectors p)
    (hU : Uniform2 fun ω α => Z α ω) (hw : IsFrame2 w)
    (hComp2 : ∀ γ m, level2 (fun j => a (α, j)) m ≤ level2 (fun j => a (γ, j)) m) (s : Finset σ)
    (hs : α ∉ s) :
    IsFrame2 (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
    exact ⟨hw, rfl⟩
  | @insert γ s hγ ih =>
    have hNonzero : α ≠ γ := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨hf, he⟩ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have eq : w.updateRow α (w α + ∑ x ∈ insert γ s, χ x • w x) =
        (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)).updateRow α
          ((w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) α +
            ((p : ResidueClosureWittVectors p) ^ 0 * χ γ) • (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) γ) := by
      ext r x
      by_cases hr : r = α
      · subst hr
        simp [Finset.sum_insert hγ, Matrix.updateRow_ne hNonzero.symm, Finset.sum_apply]
        ring_nf
      · simp [Matrix.updateRow_ne hr]
    rw [eq]
    refine ⟨?_, (hξ.shearMatrix Z _ a α γ 0 (χ γ) hNonzero hU hf fun m => by simpa using hComp2 γ m).trans he⟩
    simpa using isFrame_updateRow_add_smul hNonzero (χ γ) hf

def blockIndicatorRow {A N L : Type} [DecidableEq N] (i : N) : A ⊕ N × L → ResidueClosureWittVectors p :=
  Sum.elim 0 fun q => if q.1 = i then 1 else 0

def teichmullerBlockRow {A N L : Type} [DecidableEq A] [DecidableEq N] [DecidableEq L] (k : L → A) (c : L → ℕ)
    (t : L → PrimeFieldClosure p)
    (i : N) (l : L) : A ⊕ N × L → ResidueClosureWittVectors p :=
  Sum.elim (Pi.single (k l) ((p : ResidueClosureWittVectors p) ^ c l * WittVector.teichmuller p (t l)))
      (Pi.single (i, l) 1)

section Frames

variable {A : Type} [DecidableEq A] {L : ℕ} (k : Fin (L + 1) → A) (c : Fin (L + 1) → ℕ)
  (t : Fin (L + 1) → PrimeFieldClosure p)

def extendedBlockMatrix (N : ℕ) : Matrix (Option (Fin (N + 1) × Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1))
    (ResidueClosureWittVectors p) :=
  Matrix.of fun r => r.elim (Sum.elim (teichmullerDigitRow k c t) 0) fun q =>
    if q.2 = Fin.last L then blockIndicatorRow q.1 else teichmullerBlockRow k c t q.1 q.2

def representativeOrZero {N : ℕ} (i : Fin (N + 1)) (r : Option (Fin (L + 1))) :
    Option (Fin (N + 1) × Fin (L + 1)) :=
  r.elim (some (i, Fin.last L)) fun l => if l = Fin.last L then none else some (i, l)

omit [Fact p.Prime] [NeZero p] in
theorem blockRowIndex_injective {N : ℕ} (i : Fin (N + 1)) : Function.Injective (representativeOrZero (L := L) i) := by
  rintro (_ | l) (_ | l') h
  · rfl
  · simp only [representativeOrZero, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [representativeOrZero, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [representativeOrZero, Option.elim] at h
    split_ifs at h with h1 h2 <;> simp_all

def selectedBlockFrame {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (ResidueClosureWittVectors p) :=
  Matrix.of fun r => r.elim (blockIndicatorRow i) fun l => if l =
      Fin.last L then Sum.elim (teichmullerDigitRow k c t) 0 else teichmullerBlockRow k c t i l

def leafBlockFrame {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (ResidueClosureWittVectors p) :=
  Matrix.of fun r => r.elim (blockIndicatorRow i) (teichmullerBlockRow k c t i)

def blockCancellationCoeff (r : Option (Fin (L + 1))) : ResidueClosureWittVectors p :=
  r.elim 1 fun l => if l = Fin.last L then 0 else -1

omit [NeZero p] in
theorem selectedBlockFrame_eq_submatrix {N : ℕ} (i : Fin (N + 1)) : selectedBlockFrame k c t i =
    (extendedBlockMatrix k c t N).submatrix (representativeOrZero i) id := by
  ext r x : 2
  rcases r with _ | l
  · simp [selectedBlockFrame, extendedBlockMatrix, representativeOrZero]
  · by_cases hl : l = Fin.last L <;> simp [selectedBlockFrame, extendedBlockMatrix, representativeOrZero, hl]

omit [NeZero p] in
theorem leafBlockFrame_eq_updateRow {N : ℕ} (i : Fin (N + 1)) : leafBlockFrame k c t i =
    (selectedBlockFrame k c t i).updateRow (some (Fin.last L))
    (selectedBlockFrame k c t i (some (Fin.last L)) +
      ∑ γ ∈ Finset.univ.erase (some (Fin.last L)),
          (blockCancellationCoeff γ : ResidueClosureWittVectors p) • selectedBlockFrame k c t i γ) := by
  rw [Finset.sum_erase _ (by simp [blockCancellationCoeff])]
  have hNonzero : ∀ m : Fin L, Fin.last L ≠ m.castSucc := fun m => (Fin.castSucc_ne_last m).symm
  ext r x : 2
  rcases r with _ | l
  · simp [leafBlockFrame, selectedBlockFrame, Matrix.updateRow_apply]
  · by_cases hl : l = Fin.last L
    · subst hl
      rcases x with a | ⟨i', l'⟩
      · simp [leafBlockFrame, selectedBlockFrame, blockCancellationCoeff, teichmullerBlockRow, blockIndicatorRow, teichmullerDigitRow, Fintype.sum_option,
            Finset.sum_apply,
          Fin.sum_univ_castSucc]
      · simp [leafBlockFrame, selectedBlockFrame, blockCancellationCoeff, teichmullerBlockRow, blockIndicatorRow, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi
          induction l' using Fin.lastCases with
          | last => simp [hNonzero]
          | cast m => simp [Fin.castSucc_inj, Finset.filter_eq, Fin.castSucc_ne_last]
        · simp [hi]
    · simp [leafBlockFrame, selectedBlockFrame, hl, Matrix.updateRow_apply]

omit [NeZero p] in
theorem is_frame_extended_block_matrix (N : ℕ) (hw : IsFrame2 (singleRowMatrix (teichmullerDigitRow k c t))) :
    IsFrame2 (extendedBlockMatrix k c t N) := by
  have hw0 := LinearIndependent.ne_zero () hw
  unfold IsFrame2
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ x, ∑ r, g r * (extendedBlockMatrix k c t N r x).coeff 0 = 0 := fun x => by
    simpa [Finset.sum_apply] using congrFun hg x
  have hGLastZero : ∀ i, g (some (i, Fin.last L)) = 0 := fun i => by
    have := ev (Sum.inr (i, Fin.last L))
    rw [Fintype.sum_eq_single (some (i, Fin.last L))] at this
    · simpa [extendedBlockMatrix, blockIndicatorRow] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [extendedBlockMatrix]
      · by_cases hl : l' = Fin.last L
        · subst hl
          have hi : i' ≠ i := fun h => hr (h ▸ rfl)
          simp [extendedBlockMatrix, blockIndicatorRow, Ne.symm hi]
        · simp [extendedBlockMatrix, teichmullerBlockRow, hl]
  have hGCastSuccZero : ∀ i (m : Fin L), g (some (i, m.castSucc)) = 0 := fun i m => by
    have := ev (Sum.inr (i, m.castSucc))
    rw [Fintype.sum_eq_single (some (i, m.castSucc))] at this
    · simpa [extendedBlockMatrix, teichmullerBlockRow, Fin.castSucc_ne_last] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [extendedBlockMatrix]
      · by_cases hl : l' = Fin.last L
        · subst hl
          by_cases hi : i' = i
          · subst hi
            simp [hGLastZero]
          · simp [extendedBlockMatrix, blockIndicatorRow, Ne.symm hi]
        · have hq : (i, m.castSucc) ≠ (i', l') := fun h => hr (h ▸ rfl)
          simp [extendedBlockMatrix, teichmullerBlockRow, hl, Pi.single_eq_of_ne hq]
  have hsome : ∀ q, g (some q) = 0 := by
    rintro ⟨i, l⟩
    induction l using Fin.lastCases with
    | last => exact hGLastZero i
    | cast m => exact hGCastSuccZero i m
  have hnone : g none = 0 := by
    by_contra h
    refine hw0 (funext fun a => ?_)
    have := ev (Sum.inl a)
    simpa [Fintype.sum_option, hsome, extendedBlockMatrix, singleRowMatrix, h] using this
  rintro (_ | q)
  · exact hnone
  · exact hsome q

def blockWeights2 (N : ℕ) (i : Fin (N + 1)) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun q => if q.1 = i then 1 else 0

def averagedBlockWeights2 (N : ℕ) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun _ => ((N + 1 : ℕ) : ℝ≥0)⁻¹

omit [Fact p.Prime] [NeZero p] in
theorem sum_scaled_singleLevel_blockWeights (N : ℕ) (j : Fin n) :
    ∑ i, singleLevelWeights j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • blockWeights2 (L := L) N i) = singleLevelWeights j (averagedBlockWeights2 N) := by
  funext ⟨r, j'⟩
  simp only [singleLevelWeights, Finset.sum_apply]
  by_cases h : j' = j
  · rcases r with _ | ⟨i', l⟩
    · simp [h, blockWeights2, averagedBlockWeights2]
    · simp [h, blockWeights2, averagedBlockWeights2]
  · simp [h]

variable {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ}

theorem block_combination_eq_expanded_frame (hξ : WittFrameCombinationLaws ζ ξ κ) [Fintype A] (Z : A → SampleDomain → ZMod (p ^ n)) {N : ℕ}
    (V : Fin (N + 1) × Fin (L + 1) → SampleDomain → ZMod (p ^ n)) (j : Fin n)
    (hU : Uniform2 fun ω α => Sum.elim Z V α ω)
    (hw : IsFrame2 (singleRowMatrix (teichmullerDigitRow k c t))) (i : Fin (N + 1)) :
    auxiliaryRowBoxSum ξ Z V k c t j i = ξ (Sum.elim Z V) (extendedBlockMatrix k c t N) (singleLevelWeights j (blockWeights2 N i)) := by
  have hB := is_frame_extended_block_matrix k c t N hw
  have hF : IsFrame2 (selectedBlockFrame k c t i) := by
    rw [selectedBlockFrame_eq_submatrix]
    exact hB.comp _ (blockRowIndex_injective i)
  obtain ⟨hG, hGDivE⟩ := frame_combination_updateRow_sum hξ (Sum.elim Z V) (selectedBlockFrame k c t i) (singleLevelWeights j 1)
      (some (Fin.last L)) blockCancellationCoeff
    hU hF (fun _ _ => by simp [singleLevelWeights]) (Finset.univ.erase (some (Fin.last L)))
        (Finset.notMem_erase _ _)
  rw [← leafBlockFrame_eq_updateRow] at hG hGDivE
  have hXiSingleEq : (fun l => ξ (Sum.elim Z V) (singleRowMatrix (teichmullerBlockRow k c t i l)) (Pi.single ((), j) 1)) =
      fun l => ξ (Sum.elim Z V) (leafBlockFrame k c t i) (singleLevelWeights j (Pi.single (some l) 1)) :=
    funext fun l => (singleLevel_combination_eq_single_row hξ _ _ hU hG j (some l) (v := teichmullerBlockRow k c t i l) rfl).symm
  change ξ (Sum.elim Z V) (singleRowMatrix (blockIndicatorRow i)) (Pi.single ((), j) 1) ⊞₂
    PrimeCoordinates.coneSum Finset.univ (fun l =>
        ξ (Sum.elim Z V) (singleRowMatrix (teichmullerBlockRow k c t i l)) (Pi.single ((), j) 1)) = _
  rw [hXiSingleEq, ← singleLevel_combination_eq_single_row hξ _ _ hU hG j none (v := blockIndicatorRow i) rfl, finsetBoxSum_frame_combination hξ _ _ hU hG,
      ← hξ.add _ _ _ _ hU hG]
  have hsum : singleLevelWeights j (Pi.single none 1) + ∑ l, singleLevelWeights j (Pi.single (some l) 1) =
      singleLevelWeights j (1 : Option (Fin (L + 1)) → ℝ≥0) := by
    funext ⟨r, j'⟩
    simp only [singleLevelWeights, Pi.add_apply, Finset.sum_apply]
    by_cases h : j' = j
    · rcases r with _ | l <;> simp [h, Pi.single_apply]
    · simp [h]
  rw [hsum, hGDivE, hξ.sub _ (extendedBlockMatrix k c t N) ⟨representativeOrZero i, blockRowIndex_injective i⟩ _ hU hB ?_]
  · congr 1
    · exact selectedBlockFrame_eq_submatrix k c t i
    funext ⟨r, j'⟩
    show singleLevelWeights j 1 (r, j') = singleLevelWeights j (blockWeights2 N i) (representativeOrZero i r, j')
    by_cases h : j' = j
    · rcases r with _ | l
      · simp [singleLevelWeights, blockWeights2, representativeOrZero, h]
      · by_cases hl : l = Fin.last L <;> simp [singleLevelWeights, blockWeights2, representativeOrZero, h, hl]
    · simp [singleLevelWeights, h]
  · rintro ⟨r, j'⟩ hr
    rcases r with _ | ⟨i', l⟩
    · exact absurd ⟨some (Fin.last L), by simp [representativeOrZero]⟩ hr
    · by_cases hi : i' = i
      · subst hi
        by_cases hl : l = Fin.last L
        · exact absurd ⟨none, by simp [representativeOrZero, hl]⟩ hr
        · exact absurd ⟨some l, by simp [representativeOrZero, hl]⟩ hr
      · simp [singleLevelWeights, blockWeights2, hi]

end Frames

end ExpandedFrameAveraging

open ExpandedFrameAveraging in
theorem expanded_frame_averaging : ExpandedFrameAveraging := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z N L V k c t j hU hw
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := by
    rcases L with _ | L
    · exact absurd (funext fun a => by simp [singleRowMatrix, teichmullerDigitRow]) (LinearIndependent.ne_zero () hw)
    · exact ⟨L, rfl⟩
  have hB := is_frame_extended_block_matrix k c t N hw
  have hScaledSumEq : (fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • auxiliaryRowBoxSum ξ Z V k c t j i) =
      fun i => ξ (Sum.elim Z V) (extendedBlockMatrix k c t N) (singleLevelWeights j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • blockWeights2 N i)) :=
    funext fun i => by rw [block_combination_eq_expanded_frame k c t hξ Z V j hU hw i, singleLevelWeights_smul, hξ.smul _ _ _ _ hU hB]
  rw [hScaledSumEq, finsetBoxSum_frame_combination hξ _ _ hU hB, sum_scaled_singleLevel_blockWeights,
    (frame_combination_extend_zero hξ Z V _ _ hU hw).trans (singleLevel_combination_eq_single_row hξ _ _ hU hB j none
        (v := Sum.elim (teichmullerDigitRow k c t) 0) rfl).symm,
    dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB,
        hξ.gram _ _ _ _ hU hB,
    singleLevelWeights_gram, singleLevelWeights_gram, singleLevelWeights_gram]
  apply le_of_eq
  simp [Fintype.sum_option, averagedBlockWeights2, Pi.single_apply]
  field_simp
  ring

end ArithmeticCore.NumberFields.AuxiliaryEstimates
