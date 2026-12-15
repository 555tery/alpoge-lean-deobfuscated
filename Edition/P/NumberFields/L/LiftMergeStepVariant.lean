/- Reading edition
Bounds the number of small nonempty subsets by a power, proves update and subtype sum
identities, and uses these counting facts to establish the lift-and-merge step.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open NumberField HeightElimination

private theorem card_subsets_card_le_pow_succ (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact card_subsets_card_le_pow_succ r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem card_nonempty_small_subsets_le (m r : ℕ) : Fintype.card (NonemptySmallSubsets m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (NonemptySmallSubsets m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := card_subsets_card_le_pow_succ r m

private theorem sum_update_add_eq_add {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem sum_subtype_le_sum {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

set_option maxHeartbeats 1000000 in
theorem lift_merge_step : liftMergeStep := by
  intro hBase hStep hMain A n L hL H T G c₀ hF j hj
  have hHundredLeU : 100 ≤ L.U := hL.sizes2.1
  have hn : 0 < n := hL.sizes2.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have hOneLeH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hUPowLeJ : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have hFourHLe : 4 * H ≤ L.J := hF.size.1
  have hEllNonneg : 0 ≤ G.ℓ := G.weight.1
  have hEllRLe : G.ℓ * G.r ≤ H := G.weight.2
  have hCountLe : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hj1 : j + 1 ≤ n := hj
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hHundredLeU
  have hOneLeU : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have hHNonneg : 0 ≤ H := le_trans (mul_nonneg hEllNonneg (Nat.cast_nonneg _)) hEllRLe
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have hSelfLePow : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have hPowLeRight : (G.r + 1) ^ (j + 1) ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj1
  have hK : Fintype.card (NonemptySmallSubsets (j + 1) G.r) ≤ (G.r + 1) ^ n :=
    (card_nonempty_small_subsets_le (j + 1) G.r).trans hPowLeRight
  have hRLeU : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := hSelfLePow
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := hCountLe
  have hRLeUReal : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast hRLeU
  have hCountLeU : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ hCountLe
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := by nlinarith
    nlinarith
  have hNLe16 : 24 * (n * (G.r + 1) ^ n) ≤ L.U := by rw [← mul_assoc]; exact hCountLeU
  have hnn : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by positivity)
  have hHundredUPow15 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ hOneLeU (by norm_num)
  have hHundredPow30 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ hOneLeU (by norm_num)
  have hHundredPow36 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ hOneLeU (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    have h2 : (L.U : ℝ) ^ 36 * (L.H + L.x) = (L.U : ℝ) ^ 36 * L.H + (L.U : ℝ) ^ 36 * L.x := by
      ring
    linarith
  have hXLe5 : L.x ≤ L.U * L.x := by nlinarith
  have hHundredUx15 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right hHundredUPow15 hx0; linarith
  have hHundredUx30 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right hHundredPow30 hx0; linarith
  have hHundredUx36 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right hHundredPow36 hx0; linarith
  have hJNonneg : 0 ≤ L.J := by nlinarith
  have hCardUniv : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := hBase L hL G c₀ hF Finset.univ 0 (j + 1) (by rw [hCardUniv]; omega) hj1
  rw [hCardUniv] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree

  let importedIteratedJumpAckermannBound : Unit ⊕ NonemptySmallSubsets (j + 1) G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    Sum.elim (fun _ => ⟨∅, Finset.empty_subset _⟩) fun B => ⟨B.1, Finset.subset_univ _⟩
  have hrows : Function.Injective importedIteratedJumpAckermannBound := by
    rintro (⟨⟩ | B) (⟨⟩ | B') h
    · rfl
    · have h' := congrArg (fun I => I.1.card) h
      have := B'.2.1
      simp only [importedIteratedJumpAckermannBound, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' := congrArg (fun I => I.1.card) h
      have := B.2.1
      simp only [importedIteratedJumpAckermannBound, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' : B.1 = B'.1 :=
        congrArg (fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => I.1) h
      exact congrArg Sum.inr (Subtype.ext h')
  have hNotRange : ∀ I : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, I ∉ Set.range importedIteratedJumpAckermannBound →
      j + 1 - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [importedIteratedJumpAckermannBound, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have hTree := ((hMain L hL _ _ _ _ _).2 tree).2.2.2.1 importedIteratedJumpAckermannBound hrows hNotRange
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    fun I => ⟨I, Finset.subset_univ I⟩
  let two_mul_dist_le_of_geodesics : Unit ⊕ NonemptySmallSubsets (j + 1) G.r → Finset (Fin G.r) → A.CoordPolynomial :=
    fun β J => squarefreeMonomialDerivative G.s (importedIteratedJumpAckermannBound β).1 J
  let S₀ : ℕ := ∑ I : NonemptySmallSubsets (j + 1) G.r, (j + 1 - I.1.card)
  have hSZero : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : NonemptySmallSubsets (j + 1) G.r, (j + 1) := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (NonemptySmallSubsets (j + 1) G.r) * (j + 1) := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj1
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have hSumLe27 : j + 1 + S₀ + 2 * n ≤ L.U := by omega
  have hCancelSum : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ importedIteratedJumpAckermannBound) β
      = j + 1 + S₀ := by
    simp [Fintype.sum_sum_type, importedIteratedJumpAckermannBound, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have hBlockLower : ∀ I : Finset (Fin G.r), L.J - H - 4 * (L.U * L.x) ≤ blockOfSubmodules L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI hEllNonneg) hEllRLe
    have h2 : L.x * I.card ≤ L.U * L.x := by nlinarith
    unfold blockOfSubmodules
    nlinarith
  have hBlockUpper : ∀ I : Finset (Fin G.r), blockOfSubmodules L.J (G.ℓ + 4 * L.x) I ≤ L.J := by
    intro I
    have : 0 ≤ (G.ℓ + 4 * L.x) * (I.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    unfold blockOfSubmodules
    linarith
  have hXLeBlock : ∀ I : Finset (Fin G.r), L.x ≤ blockOfSubmodules L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have := hBlockLower I
    linarith
  have hVars := ((hMain L hL _ _ _ _ _).2 hTree).2.2.2.2.1 vars two_mul_dist_le_of_geodesics
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold tripleForm
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => hXLeBlock I.1) hcard (fun β => (Nat.sub_le _ _).trans hj1)
    (by rw [hCancelSum]; omega)

  let fl := G.flag j hj
  let ControlAssignment : Matrix (Unit ⊕ NonemptySmallSubsets (j + 1) G.r) (Unit ⊕ NonemptySmallSubsets (j + 1) G.r) A.CoordPolynomial :=
    Matrix.fromBlocks 1 0 0 fl.g
  have hDetEq : ControlAssignment.det = fl.g.det := by
    simp [ControlAssignment, Matrix.det_fromBlocks_zero₂₁]
  have hDetNeZero : ControlAssignment.det ≠ 0 := by rw [hDetEq]; exact fl.unit.ne_zero
  have hDetHeightLe : logNorm2 ControlAssignment.det ≤ L.J := by
    rw [hDetEq]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : integerLogHeight (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [integerLogHeight, h]
    simp only [logNorm2, h1, zero_div]
    exact hJNonneg
  have hControl11 : ∀ β β', ControlAssignment β β' ≠ 0 →
      ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ importedIteratedJumpAckermannBound) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ importedIteratedJumpAckermannBound) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [ControlAssignment] at h
    · simp [ControlAssignment] at h
    · have := fl.adapted I I' (by simpa [ControlAssignment] using h)
      simp only [Function.comp, importedIteratedJumpAckermannBound, Sum.elim_inr]
      omega
  have hPart := ((hMain L hL _ _ _ _ _).2 hVars).2.2.1 ControlAssignment (fun β => (Nat.sub_le _ _).trans hj1)
    hDetNeZero hDetHeightLe hControl11 hXLeBlock (by rw [Fintype.card_finset, Fintype.card_fin]; omega)

  let W := ControlAssignment * Matrix.of two_mul_dist_le_of_geodesics
  let weightFn : Finset (Fin G.r) → ℝ := blockOfSubmodules L.J (G.ℓ + 4 * L.x)
  have hWInl : ∀ J, W (Sum.inl ()) J = squarefreeMonomialDerivative G.s ∅ J := by
    intro J
    simp [W, ControlAssignment, two_mul_dist_le_of_geodesics, importedIteratedJumpAckermannBound, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, tripleForm W (Sum.inl ()) v = value2 G.s v := by
    intro v
    simp only [tripleForm, value2, hWInl]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, tripleForm W (Sum.inr I) v = transformedTaylorCoeff G.s fl.g I v := by
    intro I v
    simp only [tripleForm, transformedTaylorCoeff, W, ControlAssignment, two_mul_dist_le_of_geodesics, importedIteratedJumpAckermannBound, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hWNondeg : ∀ (I : AboveCutIndex fl) J, W (Sum.inr I.1) J = flagCoefficient fl I J := by
    intro I J
    simp [W, ControlAssignment, two_mul_dist_le_of_geodesics, importedIteratedJumpAckermannBound, flagCoefficient, Matrix.mul_apply, Fintype.sum_sum_type]

  let rk : Unit ⊕ NonemptySmallSubsets (j + 1) G.r → ℕ := Sum.elim (fun _ => fl.cut) fl.rank
  let ord : (NonemptySmallSubsets (j + 1) G.r → ℕ) → Unit ⊕ NonemptySmallSubsets (j + 1) G.r → ℕ :=
    fun o => Sum.elim (fun _ => j + 1) o
  let weightFun2 : (NonemptySmallSubsets (j + 1) G.r → ℕ) → ℝ := fun o => (j + 1) * L.J + ∑ I, (o I : ℝ) * weightFn I.1
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ (j + 1) - 3 + 1 + 1
  let ratioScale : (NonemptySmallSubsets (j + 1) G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have hULower5 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by exact_mod_cast hNLe16
  have hJLe11 : (j : ℝ) + 1 ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast hj1.trans hnn
  have hWeightBound18 : ∀ o : NonemptySmallSubsets (j + 1) G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |weightFun2 o| ≤ L.U * L.J := by
    intro o ho
    have hQNonneg : 0 ≤ ∑ I, (o I : ℝ) * weightFn I.1 := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (hx0.trans (hXLeBlock _))
    have hQLower : ∑ I, (o I : ℝ) * weightFn I.1 ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J := by
      calc ∑ I, (o I : ℝ) * weightFn I.1 ≤ ∑ I, (o I : ℝ) * L.J :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hBlockUpper _) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * L.J := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J := by
            gcongr
            exact_mod_cast ho.trans hSZero
    have hD0 : 0 ≤ weightFun2 o := by
      simp only [weightFun2]
      have : 0 ≤ ((j : ℝ) + 1) * L.J := mul_nonneg (by positivity) hJNonneg
      linarith
    have hkBound5 : ((j : ℝ) + 1) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J :=
      mul_le_mul_of_nonneg_right hJLe11 hJNonneg
    have hScaledLeUJ : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right hULower5 hJNonneg
    have hInd2 : weightFun2 o ≤ 2 * (((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J) := by simp only [weightFun2]; linarith
    rw [abs_of_nonneg hD0]
    linarith
  have hSumRewrite2 : ∀ (a : ℕ) (o : NonemptySmallSubsets (j + 1) G.r → ℕ), ∑ I, o I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + 1 + S₀ := by
    intro a o ho
    refine (sum_subtype_le_sum (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have hqLower : (c₀ + 3) * (G.r + 1) ^ (j + 1) ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) :=
    calc (c₀ + 3) * (G.r + 1) ^ (j + 1) ≤ (c₀ + 3) * (G.r + 1) ^ n := Nat.mul_le_mul_left _ hPowLeRight
      _ ≤ (3 * (c₀ + 1)) * (G.r + 1) ^ n := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by ring
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ hn
  have hPowBound9 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hSixth4 : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
    refine le_trans (le_of_eq ?_) hCountLe; ring
  have hNMulLe : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) :=
    Nat.le_mul_of_pos_left _ hn
  have hc₁ : c₁ ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by simp only [c₁]; omega
  have hULarge : c₁ + 8 * S₀ + 10 ≤ L.U := by omega
  have hApply : ∀ (a : ℕ) (o : NonemptySmallSubsets (j + 1) G.r → ℕ), (∀ I, o I ≤ j + 1) → ∑ I, o I ≤ S₀ →
      L.HarmonicBalance weightFn (fun β : {β // a ≤ rk β} => ord o β.1) (weightFun2 o) (ratioScale o) := by
    intro a o hle ho
    refine ⟨?_, hXLeBlock, ?_, ?_, hWeightBound18 o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj1
      · exact (hle I).trans hj1
    · have := hSumRewrite2 a o ho
      omega
    · have : ratioScale o ≤ c₁ + 8 * S₀ := by simp only [ratioScale]; omega
      omega
  have hlh : logHouse (1 : A.CoordPolynomial) ≤ L.J := by
    have h : house (1 : A.F) = 1 := by simpa using house_pow (1 : A.F) 0
    have h1 : logHouse (1 : A.CoordPolynomial) = 0 := by simp [HeightElimination.logHouse, h]
    rw [h1]
    exact hJNonneg
  have hFiveX : 5 * L.x ≤ (L.U : ℝ) ^ 30 * L.x := by linarith

  have hStep17 : ∀ (a : ℕ) (I : NonemptySmallSubsets (j + 1) G.r) (o : NonemptySmallSubsets (j + 1) G.r → ℕ), a < fl.cut →
      fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j + 1) → ∑ I', o I' ≤ S₀ →
      L.AbcCriteria weightFn (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (weightFun2 o) (ratioScale o) →
      L.AbcCriteria weightFn (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (weightFun2 (Function.update o I (o I - 1))) (ratioScale (Function.update o I (o I - 1))) := by
    intro a I o hCut4 hEnergy2 hI0 affine_height_le_projection_add_const hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have hYBound : (L.U : ℝ) ^ 15 * L.x ≤ weightFn I.1 - 5 * L.x := by
      have := hBlockLower I.1
      simp only [weightFn]
      linarith
    have hYAux : weightFn I.1 - 5 * L.x ≤ 2 * L.J := by
      have := hBlockUpper I.1
      simp only [weightFn]
      linarith
    have hTest : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (weightFn I.1 - 5 * L.x) →
        ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (weightFn l)) ∧
          ∀ β : {β // a ≤ rk β}, tripleForm (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then (N : A.CoordPolynomial) * 1 else 0 := by
      intro N hN
      obtain ⟨c, hVal2, hEvalEq6, hHigh, hc⟩ := fl.shift I
      have hRankFamily : ∀ β : {β // a ≤ rk β}, tripleForm (fun β : {β // a ≤ rk β} => W β.1) β
          (fun l => N * c l) = (N : A.CoordPolynomial) * tripleForm W β.1 c := by
        intro β
        simp only [tripleForm, Int.cast_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      refine ⟨fun l => N * c l, fun l => ?_, fun β => ?_⟩
      · show |((N * c l : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (weightFn l)
        by_cases hl : l.card = I.1.card
        · have hClosed4 : |c l| ≤ 1 := by simpa [hl] using hc l
          have hClosure : |(c l : ℝ)| ≤ 1  := by exact_mod_cast hClosed4
          have hz4 : weightFn l = weightFn I.1 := by simp only [weightFn, blockOfSubmodules, hl]
          calc |((N * c l : ℤ) : ℝ)| *    Real.exp (5 * L.x)
              = |(N : ℝ)| * |(c l : ℝ)|   * Real.exp (5 * L.x) := by push_cast; rw [abs_mul]
            _ ≤ Real.exp (weightFn I.1 - 5 * L.x) * 1 * Real.exp (5 * L.x) := by gcongr
            _ = Real.exp (weightFn l) := by rw [hz4, mul_one, ← Real.exp_add, sub_add_cancel]
        · have hClosed4 : c l = 0 := by simpa [hl] using hc l
          simp only [hClosed4, mul_zero, Int.cast_zero, abs_zero, zero_mul]
          positivity
      · rw [hRankFamily]
        rcases β with ⟨⟨⟩ | I', hβ⟩
        · have hNonzero : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [hNonzero, ↓reduceIte]
          change (N : A.CoordPolynomial) * tripleForm W (Sum.inl ()) c = 0
          rw [hWl, hVal2 (by omega), mul_zero]
        · change (N : A.CoordPolynomial) * tripleForm W (Sum.inr I') c = _
          rw [hWr]
          by_cases hConeMeasurable : I' = I
          · subst hConeMeasurable
            simp [α, hEvalEq6]
          · have hNonzero : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact hConeMeasurable this.symm
            simp only [hNonzero, ↓reduceIte]
            rw [hHigh I' (lt_of_le_of_ne ?_ fun h => hConeMeasurable (fl.rank_inj h).symm), mul_zero]
            have : a ≤ fl.rank I' := hβ
            omega
    have hApplied := hStep L hL hF.base.1 weightFn (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α 1 (weightFn I.1 - 5 * L.x) (weightFun2 o) (ratioScale o)
      (hApply a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := hSumRewrite2 a o hsum; omega) hI0 one_ne_zero hlh hYBound hYAux hTest hS
    have hComponent := ((hMain L hL _ _ _ _ _).2 hApplied).2.1
    have hValEq : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
        ((fun β : {β // a ≤ rk β} => ord o β.1) α - 1) =
        fun β => ord (Function.update o I (o I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with ⟨⟩ | I'
      · have hNonzero : (⟨Sum.inl (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne hNonzero]
        rfl
      · by_cases hConeMeasurable : I' = I
        · subst hConeMeasurable
          simp [α, ord]
        · have hNonzero : (⟨Sum.inr I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inr.injEq] at this
            exact hConeMeasurable this
          rw [Function.update_of_ne hNonzero]
          simp [ord, Function.update_of_ne hConeMeasurable]
    rw [hValEq] at hComponent
    have hs1 := sum_update_add_eq_add o I (o I - 1) (fun k _ => k)
    have hSqrtLe4 := sum_update_add_eq_add o I (o I - 1) (fun k I' => (k : ℝ) * weightFn I'.1)
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at hSqrtLe4
    refine ((hMain L hL _ _ _ _ _).2 hComponent).1 _ _ ?_ ?_
    · simp only [weightFun2]
      linarith
    · simp only [ratioScale]
      omega
  let Inv : ℕ → (NonemptySmallSubsets (j + 1) G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j + 1) ∧ ∑ I', o I' ≤ S₀ ∧
      L.AbcCriteria weightFn (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (weightFun2 o) (ratioScale o)
  have hInv14 : ∀ a I o, a < fl.cut → fl.rank I = a → o I ≠ 0 → Inv a o →
      Inv a (Function.update o I (o I - 1)) := by
    rintro a I o hCut4 hEnergy2 hI0 ⟨affine_height_le_projection_add_const, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, hStep17 a I o hCut4 hEnergy2 hI0 affine_height_le_projection_add_const hle hsum hS⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact affine_height_le_projection_add_const I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := sum_update_add_eq_add o I (o I - 1) (fun k _ => k)
      omega
  have hIterate : ∀ a I (k : ℕ) o, a < fl.cut → fl.rank I = a → o I = k → Inv a o →
      Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o hCut4 hEnergy2 hk h
      have h1 := hInv14 a I o hCut4 hEnergy2 (by omega) h
      have h2 := ih _ hCut4 hEnergy2 (by simp [hk]) h1
      rwa [Function.update_idem] at h2

  let corank : NonemptySmallSubsets (j + 1) G.r → ℕ := fun I => j + 1 - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ},
      ((j + 1 - x.1.card : ℕ) : ℝ) * blockOfSubmodules L.J (G.ℓ + 4 * L.x) x.1 ≤ weightFun2 corank := by
    rw [← Fintype.sum_of_injective importedIteratedJumpAckermannBound hrows
      (fun β => ((j + 1 - (importedIteratedJumpAckermannBound β).1.card : ℕ) : ℝ) * blockOfSubmodules L.J (G.ℓ + 4 * L.x) (importedIteratedJumpAckermannBound β).1) _
      (fun x hx => by simp [hNotRange x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j + 1 - (importedIteratedJumpAckermannBound (Sum.inl u)).1.card : ℕ) : ℝ) *
        blockOfSubmodules L.J (G.ℓ + 4 * L.x) (importedIteratedJumpAckermannBound (Sum.inl u)).1 = (j + 1) * L.J := by
      simp [importedIteratedJumpAckermannBound, blockOfSubmodules]
    rw [Fintype.sum_sum_type, hinl]
    exact le_rfl
  have init : Inv 0 corank := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((hMain L hL _ _ _ _ _).2 hPart).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hValEq : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j + 1 - I.1.card) ∘ importedIteratedJumpAckermannBound) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord corank β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [importedIteratedJumpAckermannBound, ord, corank]
    rw [hValEq] at h0
    refine ((hMain L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ fl.cut → ∃ o, Inv a o ∧ ∀ I', a ≤ fl.rank I' → o I' = corank I' := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨corank, init, fun _ _ => rfl⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho, hInd2⟩ := ih (by omega)
      obtain ⟨o', ho', hzero', hFix2⟩ : ∃ o', Inv a o' ∧ (∀ I, fl.rank I = a → o' I = 0) ∧
          ∀ I', a + 1 ≤ fl.rank I' → o' I' = corank I' := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, hIterate a I _ o (by omega) hI rfl ho, fun I' hI' => ?_, fun I' hI' => ?_⟩
          · have : I' = I := fl.rank_inj (hI'.trans hI.symm)
            subst this
            simp
          · have hNonzero : I' ≠ I := fun h => by subst h; omega
            rw [Function.update_of_ne hNonzero]
            exact hInd2 I' (by omega)
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex, fun I' hI' => hInd2 I' (by omega)⟩
      obtain ⟨affine_height_le_projection_add_const, hle, hsum, hS⟩ := ho'
      refine ⟨o', ⟨fun I hI => ?_, hle, hsum, ?_⟩, hFix2⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact affine_height_le_projection_add_const I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((hMain L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ fl.cut by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, ⟨affine_height_le_projection_add_const, hle, hsum, hS⟩, hInd2⟩ := hout fl.cut le_rfl
  let e : Unit ⊕ AboveCutIndex fl → {β // fl.cut ≤ rk β} :=
    Sum.elim (fun _ => ⟨Sum.inl (), le_rfl⟩) fun I => ⟨Sum.inr I.1, I.2⟩
  have he : Function.Injective e := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · rfl
    · have := congrArg Subtype.val h
      simp [e] at this
    · have := congrArg Subtype.val h
      simp [e] at this
    · have h' : I.1 = I'.1 := by
        have := congrArg Subtype.val h
        simpa [e] using this
      exact congrArg Sum.inr (Subtype.ext h')
  have hfin := ((hMain L hL _ _ _ _ _).2 hS).2.2.2.1 e he (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨Sum.inl (), rfl⟩ hn
    · exact absurd ⟨Sum.inr ⟨I, hβ⟩, rfl⟩ hn)
  have hwe : (fun β : {β // fl.cut ≤ rk β} => W β.1) ∘ e =
      Sum.elim (fun _ : Unit => squarefreeMonomialDerivative G.s ∅) (flagCoefficient fl) := by
    funext β J
    rcases β with ⟨⟩ | I
    · exact hWInl J
    · exact hWNondeg I J
  have hOpenEmbedding : (fun β : {β // fl.cut ≤ rk β} => ord o β.1) ∘ e =
      Sum.elim (fun _ => j + 1) (flagRowOrder fl) := by
    funext β
    rcases β with ⟨⟩ | I
    · rfl
    · exact hInd2 I.1 I.2
  rw [hwe, hOpenEmbedding] at hfin
  have hH : ∑ I, (o I : ℝ) * weightFn I.1 = flagRowWeightedCost fl weightFn := by
    calc ∑ I, (o I : ℝ) * weightFn I.1
        = ∑ I ∈ Finset.univ.filter (fun I => fl.cut ≤ fl.rank I),
            ((j + 1 - I.1.card : ℕ) : ℝ) * weightFn I.1 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun I _ => ?_
          split_ifs with h
          · rw [hInd2 I h]
          · rw [affine_height_le_projection_add_const I (by omega)]
            simp
      _ = flagRowWeightedCost fl weightFn := Finset.sum_subtype _ (fun I => by simp) _
  refine ((hMain L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · show (j + 1) * L.J + ∑ I, (o I : ℝ) * weightFn I.1 ≤ _
    rw [hH]
  · have h1 : ratioScale o ≤ c₁ + 8 * S₀ := by simp only [ratioScale]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r +     1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    omega

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
