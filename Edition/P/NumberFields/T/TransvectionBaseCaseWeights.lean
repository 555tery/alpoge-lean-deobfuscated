/- Reading edition
Computes frame values for a single transvection between distinct coordinates, splitting
depth weights into a unit spike plus a shifted spike, and evaluates Gram pairings, masses
and Teichmüller reductions of these values.
-/

import P.NumberFields.D.DepthWeightWitnessReductions
import P.CoordinateModels.T.TwistedBlockThreePointSymmetry
import P.NumberFields.T.TwoShearInterpolationAssembly
import P.NumberFields.P.PairedRowShearsAndTwoRowGramBounds

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.TransvectionBaseCase

section prefixPartitionSum
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
  {ξ : WittFrameCombination W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (α γ : A) (j : Fin n)

def pairCoordinates : Unit × Bool → SampleDomain → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α

variable {Z α γ j}

omit [Fact p.Prime] in
theorem pairCoordinates_nondegenerate (hDataZ : Uniform2 (fun ω α => Z α ω)) (h : α ≠ γ) :
    Uniform2 (fun ω x => pairCoordinates Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) :=
    AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert hDataZ.comp (uniform_fibers_surjective_add_hom f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, pairCoordinates]

omit [NeZero p] in
theorem is_frame_row_add_one (h : α ≠ γ) (z : ResidueClosureWittVectors p) :
    IsFrame2 (rowShear α γ z (1 : Matrix A A (ResidueClosureWittVectors p))) := by
  have e : (fun a l => ((rowShear α γ z (1 : Matrix A A (ResidueClosureWittVectors p))) a l).coeff 0) =
      Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [rowShear, inverseBasisMatrix, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold IsFrame2
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero
      (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

def shiftedWeight2 (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 :=
  fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

omit [NeZero p] in
theorem is_frame_one4 : IsFrame2 (1 : Matrix A A (ResidueClosureWittVectors p)) := by
  have e : (fun a l => ((1 : Matrix A A (ResidueClosureWittVectors p)) a l).coeff 0) = (1 : Matrix A A (PrimeFieldClosure p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold IsFrame2
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)

omit [NeZero p] in
theorem is_frame_block_pair_row (z : ResidueClosureWittVectors p) : IsFrame2 (blockPairRow () z) := by
  unfold IsFrame2
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [blockPairRow] at this

omit [Fintype A] in
theorem depthWeight_eq_single_add_shifted : adjacentPairWeights α γ j = Pi.single (α, j) 1 + shiftedWeight2 γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [adjacentPairWeights, shiftedWeight2, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]

theorem transvection_value_split (fr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : ResidueClosureWittVectors p) :
    ξ Z (rowShear α γ z 1) (adjacentPairWeights α γ j) =
      ξ (pairCoordinates Z α γ) (blockPairRow () z) (Pi.single ((), j) 1) ⊞₂ ξ Z 1 (shiftedWeight2 γ j) := by
  have hw := is_frame_row_add_one h z
  rw [depthWeight_eq_single_add_shifted, fr.add _ _ _ _ hDataZ hw]
  let embAlpha : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let embGamma : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have hEmbAlpha : ∀ u, embAlpha u = α := fun _ => rfl
  have hEmbedConst : ∀ u, embGamma u = γ := fun _ => rfl
  have s1 := fr.sub Z (rowShear α γ z 1) embAlpha (Pi.single (α, j) 1) hDataZ hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (rowShear α γ z 1) embGamma (shiftedWeight2 γ j) hDataZ hw fun q hq => by
    simp only [shiftedWeight2]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have subFrame2 := fr.sub Z 1 embGamma (shiftedWeight2 γ j) hDataZ is_frame_one4 fun q hq => by
    simp only [shiftedWeight2]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : pairCoordinates Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, pairCoordinates]
  have pl := fr.pull Z L (blockPairRow () z) (Pi.single ((), j) 1) hDataZ (by
    convert pairCoordinates_nondegenerate hDataZ h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (is_frame_block_pair_row z)
  rw [← hL] at pl
  rw [s1, s2, subFrame2, pl]
  congr 1
  · congr 1
    · funext u l
      simp [hEmbAlpha, rowShear, inverseBasisMatrix, blockPairRow, Matrix.mul_apply, L, Fintype.sum_prod_type,
          Matrix.one_apply,
        Matrix.map]
      by_cases hl : l = α
      · simp [hl, h, Ne.symm h]
      · by_cases hg : l = γ
        · simp [hg, h, Ne.symm h]
        · simp [hl, hg, Ne.symm hl, Ne.symm hg]
    · funext q
      rcases q with ⟨⟨⟩, i⟩
      simp [hEmbAlpha, Pi.single_apply]
  · congr 1
    funext u l
    simp [hEmbedConst, rowShear, inverseBasisMatrix, Matrix.one_apply, h]

omit [Fintype A] in
theorem tailSum_depthWeight_succ_le (h : α ≠ γ) (m : ℕ) :
    EffectiveMixedShimuraModelForm.level2 (fun i => adjacentPairWeights α γ j (α, i)) (m + 1) ≤
        EffectiveMixedShimuraModelForm.level2 (fun i => adjacentPairWeights α γ j (γ, i)) m := by
  have hα : ∀ i, adjacentPairWeights α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [adjacentPairWeights, h]
  have hγ : ∀ i, adjacentPairWeights α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [adjacentPairWeights, Ne.symm h]
  unfold EffectiveMixedShimuraModelForm.level2
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le)
          (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte,
                                                                            le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]

theorem value_eq_teichmuller_transvection (fr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : ResidueClosureWittVectors p) :
    ξ Z (rowShear α γ z 1) (adjacentPairWeights α γ j) =
      ξ Z (rowShear α γ (WittVector.teichmuller p (z.coeff 0)) 1) (adjacentPairWeights α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have hSubMemKer : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at hSubMemKer
  obtain ⟨χ, hχ⟩ := hSubMemKer
  have e : rowShear α γ z (1 : Matrix A A (ResidueClosureWittVectors p)) =
      (rowShear α γ t (1 : Matrix A A (ResidueClosureWittVectors p))).updateRow α
      (rowShear α γ t (1 : Matrix A A (ResidueClosureWittVectors p)) α +
          ((p : ResidueClosureWittVectors p) ^ 1 * χ) • rowShear α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [rowShear, inverseBasisMatrix, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : ResidueClosureWittVectors p) * χ := by linear_combination (-1 : ResidueClosureWittVectors p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [rowShear, inverseBasisMatrix, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.shearMatrix Z _ _ α γ 1 χ h hDataZ (is_frame_row_add_one h t) (tailSum_depthWeight_succ_le h)]

theorem zeta_single (fr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : Uniform2 (fun ω (_ : Unit) => Z a ω) :=
    hDataZ.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun _ : Unit =>
        Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have subFrame := fr.sub Z 1 ia (Pi.single (a, i) 1) hDataZ is_frame_one4 fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) hDataZ (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) is_frame_one4
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, subFrame]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]

def swappedDepthWeight (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := adjacentPairWeights γ α j

omit [Fintype A] in
theorem shiftedWeight_of_zero (a : A) (hj : (j : ℕ) = 0) : shiftedWeight2 a j = 0 := by
  funext x
  simp [shiftedWeight2, hj]

omit [Fintype A] in
theorem shiftedWeight_of_succ (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    shiftedWeight2 a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [shiftedWeight2, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega

theorem value_zero_weight (fr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) :
    ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) hDataZ is_frame_one4
  rwa [zero_smul, MetricCone.zero_smul2] at this

def blockGramPairing (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * blockMinGram A n κ x y * b y

theorem blockGramPairing_add_left (a a' c : A × Fin n → ℝ≥0) : blockGramPairing κ (a + a') c =
    blockGramPairing κ a c + blockGramPairing κ a' c := by
  simp only [blockGramPairing, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem blockGramPairing_add_right (a c c' : A × Fin n → ℝ≥0) : blockGramPairing κ a (c + c') =
    blockGramPairing κ a c + blockGramPairing κ a c' := by
  simp only [blockGramPairing, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem blockGramPairing_zero_left (c : A × Fin n → ℝ≥0) : blockGramPairing κ 0 c = 0 := by simp [blockGramPairing]

theorem blockGramPairing_zero_right (a : A × Fin n → ℝ≥0) : blockGramPairing κ a 0 = 0 := by simp [blockGramPairing]

theorem blockGramPairing_single_single (x y : A × Fin n) : blockGramPairing κ (Pi.single x 1) (Pi.single y 1) =
    blockMinGram A n κ x y := by
  simp only [blockGramPairing, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem gram_single_depthWeight (fr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (h : α ≠ γ) :
    pairing2 (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (adjacentPairWeights α γ j)) = ((j : ℕ) + 1) * κ ∧
    pairing2 (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (swappedDepthWeight α γ j)) = (j : ℕ) * κ ∧
    norm2 (ξ Z 1 (adjacentPairWeights α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← inner_self, fr.gram _ _ _ _ hDataZ is_frame_one4, fr.gram _ _ _ _ hDataZ is_frame_one4,
      fr.gram _ _ _ _ hDataZ is_frame_one4]
  change blockGramPairing κ _ _ = _ ∧ blockGramPairing κ _ _ = _ ∧ blockGramPairing κ _ _ = _
  rw [swappedDepthWeight, depthWeight_eq_single_add_shifted, depthWeight_eq_single_add_shifted]
  simp only [blockGramPairing_add_left, blockGramPairing_add_right, blockGramPairing_single_single]
  by_cases hj : (j : ℕ) = 0
  · simp only [shiftedWeight_of_zero _ hj, blockGramPairing_zero_left, blockGramPairing_zero_right, blockMinGram, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [shiftedWeight_of_succ _ hk, blockGramPairing_single_single, blockMinGram, hk]
    simp [h, Ne.symm h]
    ring

def pairSelectionMatrix (α γ : A) : Matrix Bool A (ResidueClosureWittVectors p) :=
  fun b l => (1 : Matrix A A (ResidueClosureWittVectors p)) (if b then γ else α) l

def boolPairEmbedding (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩

omit [Fintype A] [DecidableEq A] in
theorem boolPairEmbedding_apply (h : α ≠ γ) (b : Bool) : boolPairEmbedding h b = if b then γ else α := rfl

omit [NeZero p] [Fintype A] in
theorem rowOp_pairSelection_eq_submatrix (h : α ≠ γ) (z : ResidueClosureWittVectors p) :
    twoRowShear z (pairSelectionMatrix α γ) = (rowShear α γ z (1 : Matrix A A (ResidueClosureWittVectors p))).submatrix
        (boolPairEmbedding h) id := by
  funext b l
  cases b <;> simp [twoRowShear, rowShear, inverseBasisMatrix, pairSelectionMatrix, boolPairEmbedding_apply, Matrix.one_apply, h]

omit [NeZero p] in
theorem isFrame_shear (h : α ≠ γ) (z : ResidueClosureWittVectors p) : IsFrame2 (twoRowShear z (pairSelectionMatrix α γ)) := by
  rw [rowOp_pairSelection_eq_submatrix h]
  exact (is_frame_row_add_one h z).comp _ (boolPairEmbedding h).injective

theorem value_transvection_eq_adjacent (fr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : ResidueClosureWittVectors p) :
    ξ Z (rowShear α γ z 1) (adjacentPairWeights α γ j) =
        ξ Z (twoRowShear z (pairSelectionMatrix α γ)) (adjacentLevelWeights j) := by
  rw [fr.sub Z _ (boolPairEmbedding h) _ hDataZ (is_frame_row_add_one h z) fun q hq => ?_, rowOp_pairSelection_eq_submatrix h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [adjacentPairWeights, adjacentLevelWeights, boolPairEmbedding_apply, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [boolPairEmbedding_apply, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [boolPairEmbedding_apply, e]⟩
    simp [adjacentPairWeights, hα, hγ]

theorem gram_distinct_teichmuller (fr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (h : α ≠ γ) {a b : PrimeFieldClosure p}
    (hab : a ≠ b) :
    pairing2 (ξ Z (rowShear α γ (WittVector.teichmuller p a) 1) (adjacentPairWeights α γ j))
      (ξ Z (rowShear α γ (WittVector.teichmuller p b) 1) (adjacentPairWeights α γ j)) =
          2 * (j : ℕ) * κ := by
  rw [value_transvection_eq_adjacent fr hDataZ h, value_transvection_eq_adjacent fr hDataZ h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : IsFrame2 (pairSelectionMatrix α γ : Matrix Bool A (ResidueClosureWittVectors p)) :=
      is_frame_one4.comp _ (boolPairEmbedding h).injective
  have P := adjacent_shears_box_eq_prime_power p W n ζ ξ κ fr Z (pairSelectionMatrix α γ) j ta tb ta hDataZ hw hu
  obtain ⟨G₁, G₂, -⟩ := adjacent_level_gram_identities p W n ζ ξ κ fr Z (twoRowShear ta (pairSelectionMatrix α γ)) j hDataZ
      (isFrame_shear h ta)
  have box := MetricCone2.gram_box_self_right (ξ Z (twoRowShear ta (pairSelectionMatrix α γ)) (adjacentLevelWeights j))
    (ξ Z (twoRowShear tb (pairSelectionMatrix α γ)) (adjacentLevelWeights j))
  rw [P, G₂, G₁] at box
  linarith

omit [Fintype A] in
theorem mass_depthWeight_sub (h : α ≠ γ) :
    mass2 n κ (fun i => adjacentPairWeights α γ j (α, i)) - mass2 n κ
        (fun i => adjacentPairWeights α γ j (γ, i)) = κ := by
  have hα : ∀ i, adjacentPairWeights α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [adjacentPairWeights, h]
  have hγ : ∀ i, adjacentPairWeights α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [adjacentPairWeights, Ne.symm h]
  simp only [EffectiveMixedShimuraModelForm.mass2, hα, hγ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero fun i _ => by simp; omega]
    simp [hj]
  · have hj' : (j : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩ (fun i _ hi => by
      have hSuccNe : ¬((i : ℕ) + 1 = j) := fun e => hi (Fin.ext (by simp; omega))
      simp [hSuccNe]) (by simp)]
    have e1 : (((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) + 1 = (j : ℕ)) := by simp only; omega
    simp only [e1, ↓reduceIte]
    have e2 : ((((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) : ℝ) + 1) = (j : ℕ) := by exact_mod_cast e1
    rw [e2]
    simp
    ring

variable (b : BlockData ζ κ (fun _ : Unit => (j : ℕ)) (pairCoordinates Z α γ))

theorem mapped_scaled_basis_eq_shifted (fr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) (side : Bool) :
    mapFilt (b.size2 ()) ((b.X ()).ζ (toFamily2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • basisVector side.toNat))) =
      ξ Z 1 (shiftedWeight2 (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, _root_.zero_smul, show toFamily2 (0 : LevelVector p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl,
      (b.X ()).additionLawsExistIff.bot, shiftedWeight_of_zero _ hj,
      value_zero_weight fr hDataZ]
    exact FiniteRankModel.isoTransfer_zero _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have hUpper13 : k < n := by omega
    have hln : ∀ a : LevelVector p (j : ℕ), toFamily2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) =
        linearCombo a ((⟨k, hUpper13⟩ : Fin n) + 1) := by
      intro a
      simp only [CoordinateModels.linearCombo, toFamily2]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, shiftedWeight_of_succ _ hk]
    cases side
    · have e := b.shiftValue () 0 ⟨k, hUpper13⟩ (by simp; omega)
      simp only [reduce2, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
      refine e.trans ?_
      exact zeta_single fr hDataZ α _
    · have e := b.unitValue () ⟨k, hUpper13⟩ (by simp; omega)
      refine e.trans ?_
      exact zeta_single fr hDataZ γ _

theorem mapped_scaled_basis_true (fr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) :
    mapFilt (b.size2 ()) ((b.X ()).ζ (toFamily2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • basisVector 1))) =
        ξ Z 1 (shiftedWeight2 γ j) :=
  mapped_scaled_basis_eq_shifted b fr hDataZ true

theorem mapped_basis_zero_eq_single (fr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) :
    mapFilt (b.size2 ()) ((b.X ()).ζ (toFamily2 (basisVector 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.shiftValue () 0 j le_rfl
  simp only [reduce2, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
  have hln : toFamily2 (basisVector 0 : LevelVector p (j : ℕ)) = CoordinateModels.linearCombo (basisVector 0) ((j : ℕ) + 1) := by
    simp [CoordinateModels.linearCombo, toFamily2]
  rw [hln]
  exact e.trans (zeta_single fr hDataZ α j)

theorem mapped_sum_eq_swapped (fr : WittFrameCombinationLaws ζ ξ κ) (hDataZ : Uniform2 (fun ω α => Z α ω)) :
    mapFilt (b.size2 ()) ((b.X ()).ζ (toFamily2 (basisVector 1)) ⊞₂ (b.X ()).ζ
        (toFamily2 ((p : ZMod (p ^ ((j : ℕ) + 1))) • basisVector 0))) =
      ξ Z 1 (swappedDepthWeight α γ j) := by
  rw [mapFilt, FiniteRankModel.isoTransfer_add]
  have e := b.unitValue () j le_rfl
  have hln : toFamily2 (basisVector 1 : LevelVector p (j : ℕ)) = CoordinateModels.linearCombo (basisVector 1) ((j : ℕ) + 1) := by
    simp [CoordinateModels.linearCombo, toFamily2]
  rw [hln, e, show ζ (fun _ : Unit => pairCoordinates Z α γ ((), true)) (Pi.single ((), j) 1) =
      ξ Z 1 (Pi.single (γ, j) 1)
    from zeta_single fr hDataZ γ j]
  have low := mapped_scaled_basis_eq_shifted b fr hDataZ false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [mapFilt] at low
  rw [low, swappedDepthWeight, depthWeight_eq_single_add_shifted, fr.add _ _ _ _ hDataZ is_frame_one4]
end prefixPartitionSum
end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration.TransvectionBaseCase
