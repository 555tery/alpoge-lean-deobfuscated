/- Reading edition
Factors a logarithmic Jacobian determinant into an ordinary derivative determinant and
inverse coordinates, then uses this identity to transfer germ estimates.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer
import P.Arithmetic.S.SummingLocalLogarithmicBounds
import P.Vojta.E.EndpointWeightAndGermBasicsPart2

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial NumberField Module Height ArithmeticCore.V.Vojta ArithmeticCore.Complete2
open ArithmeticCore.UniformSelection.PolyNorms (Small2)

namespace GermJacobianPlaceSumAssembly

private theorem val_inv_of_mem_of_ne_zero {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {x : K}
    (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := mem_and_val_mul z hx hi
  rw [mul_inv_cancel₀ h0, val_one2] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem derivation_aeval_eq_sum_pderiv14 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (d : Derivation ℚ K K)
    (g : ι → K) (P : MvPolynomial ι ℤ) : d (aeval g P) = ∑ i, aeval g (pderiv i P) * d (g i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C n =>
    have h : aeval g (C n : MvPolynomial ι ℤ) = algebraMap ℚ K (n : ℚ) := by simp
    rw [h, d.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have h1 : ∀ j, aeval g (pderiv j (p * X i)) =
        aeval g (pderiv j p) * g i + if i = j then aeval g p else 0 := by
      intro j
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem second_weight_bounds_for_transfer (a : ℕ) : 1 ≤ endpointCutWeight a 2 ∧ endpointCutWeight a 2 + endpointCutWeight a 2 + 1 ≤ endpointCutWeight a 3 := by
  unfold endpointCutWeight
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  set c := 1000 * (a + 1)
  refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
  have h2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : c ^ 3 = c * c ^ 2 := by ring
  nlinarith

private theorem size_mono11 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem locally_realizable_of_budget_le {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.Admissible4 a X L k) (hL : L ≤ L') (hc : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) :
    𝒢.Admissible4 a X L' k' := by
  obtain ⟨hs, ha, hX, hH⟩ := h
  refine ⟨hs, ha.trans hL, hX, fun H hNonzero hS => hH H hNonzero ⟨hS.1.trans (size_mono11 hc), ?_⟩⟩
  exact hS.2.trans (Nat.pow_le_pow_right (by omega) (size_mono11 hc))

private theorem log_jacobian_det_eq_det_mul_inv_prod {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    (u : Fin s → K) : logJacobianDet D u = (Matrix.of fun a i => D a (u i)).det * ∏ i, (u i)⁻¹ := by
  unfold logJacobianDet
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext a i
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

end GermJacobianPlaceSumAssembly

open GermJacobianPlaceSumAssembly in
theorem transfer_log_jacobian_estimates : GermJacobianPlaceSumAssembly := by
  intro hPL hSizeAux hPairNondeg hSize5 e err hDF F _ _ 𝒢 n a L β Φ hsn hR hβ hΦ hreg
  classical
  obtain ⟨hcBound3, hc3⟩ := second_weight_bounds_for_transfer a
  have hsa : 𝒢.s ≤ a := hR.1
  have hSqBound : 𝒢.Admissible4 a 2 L 2 :=
    locally_realizable_of_budget_le hR le_rfl (by have := endpointCutWeight_mono_right a (show 2 ≤ 3 by norm_num); omega)
  have hRBound : 𝒢.Admissible4 a 2 L 0 := locally_realizable_of_budget_le hR le_rfl (by simp only [endpointCutWeight_zero]; omega)
  have hLocalTwo : 𝒢.Admissible4 a 2 (L + endpointCutWeight a 2) 2 := locally_realizable_of_budget_le hR (by omega) (by omega)
  have hRNe : 𝒢.Admissible4 a 2 (L + endpointCutWeight a 2 + endpointCutWeight a 2) 0 :=
    locally_realizable_of_budget_le hR (by omega) (by simp only [endpointCutWeight_zero]; omega)
  have hSizeSpec3 := hSizeAux F 𝒢 a 2 L
  have hSimplex : ∀ i, 𝒢.weightedSimplex 2 L (𝒢.T i) := (hSizeSpec3.2.1 le_rfl).2
  have hDT : ∀ s i, 𝒢.weightedSimplex 2 L (𝒢.D s (𝒢.T i)) := (hSizeSpec3.2.1 le_rfl).1.2
  have hT4 : ∀ i, 𝒢.T i ∈ 𝒢.z.A := 𝒢.mem
  have hDerivWeighted : ∀ s (f : 𝒢.K), 𝒢.weightedSimplex 2 L f → 𝒢.weightedSimplex 2 (L + endpointCutWeight a 2) (𝒢.D s f) :=
    fun s f hf => hSizeSpec3.2.2.2.2.2.1 f (𝒢.D s) hSqBound hf (hDT s)
  have hPolyBound4 : ∀ u : Φ, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, Small2 2 (size (L + endpointCutWeight a 2)) P ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (u : 𝒢.K) 𝒢.T) P = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (u : 𝒢.K) 𝒢.T)) (pderiv none P) ≠ 0 := by
    intro u
    refine (hSize5 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 a 2 L u hSqBound 𝒢.basis.1 hSimplex (hreg u u.2) fun d hd => ?_
    rw [hSizeSpec3.2.2.1 d]
    simp [hd]
  choose P hPBound15 hPRel hEach3 using hPolyBound4
  let x : Fin 𝒢.s ⊕ Φ → F := Sum.elim (fun i => 𝒢.z.val (𝒢.T i)) fun u => 𝒢.z.val (u : 𝒢.K)
  let v : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0) fun u => 𝒢.z.val (𝒢.D s (u : 𝒢.K))
  let f : Φ → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ Φ := fun l o => o.elim (.inr l) .inl
  have hf : ∀ l, Function.Injective (f l) := by
    intro l o₁ o₂ h
    rcases o₁ with _ | t₁ <;> rcases o₂ with _ | t₂
    · rfl
    · exact absurd h (by simp [f])
    · exact absurd h (by simp [f])
    · simp only [f, Option.elim_some, Sum.inl.injEq] at h
      rw [h]
  have hxf : ∀ l, x ∘ f l = fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (l : 𝒢.K) 𝒢.T) := by
    intro l
    funext o
    cases o <;> rfl
  have hgA : ∀ (l : Φ) (o : Option (Fin 𝒢.s)), o.elim (l : 𝒢.K) 𝒢.T ∈ 𝒢.z.A := by
    intro l o
    cases o with
    | none => exact (hreg l l.2).1
    | some t => exact hT4 t
  have hVal2 : ∀ (l : Φ) (Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ), aeval (x ∘ f l) Q =
      𝒢.z.val (aeval (fun o : Option (Fin 𝒢.s) => o.elim (l : 𝒢.K) 𝒢.T) Q) := by
    intro l Q
    rw [hxf, (aeval_mem_and_val_aeval12 𝒢.z _ (hgA l) Q).2]
    rfl
  have hdiag : ∀ l, off_lines_criterion P l = rename (f l) (P l) := fun _ => rfl
  have hpd : ∀ l o, pderiv (f l o) (off_lines_criterion P l) = rename (f l) (pderiv o (P l)) :=
    fun l o => by rw [hdiag, pderiv_rename (hf l)]
  have hOffDiagPderiv : ∀ (l j : Φ), j ≠ l → pderiv (.inr j) (off_lines_criterion P l) = 0 := by
    intro l j hjl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (P l) hm)
    cases o with
    | none => exact hjl (Sum.inr_injective ho).symm
    | some t => cases ho
  have hZeroTerm : 𝒢.z.val 0 = 0 := val_zero2 𝒢.z
  have htan : IsTangentData (off_lines_criterion P) x v := by
    refine ⟨fun l => ?_, ?_, fun _ _ => rfl, fun s l => ?_⟩
    · rw [hdiag, aeval_rename, hVal2, hPRel, hZeroTerm]
    · have hM : (Matrix.of fun i j : Φ => aeval x (pderiv (.inr j) (off_lines_criterion P i))) =
          Matrix.diagonal fun i => aeval (x ∘ f i) (pderiv none (P i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.of_apply, Matrix.diagonal_apply_eq]
          rw [show (Sum.inr i : Fin 𝒢.s ⊕ Φ) = f i none from rfl, hpd, aeval_rename]
        · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, hOffDiagPderiv i j (Ne.symm hij), map_zero]
      rw [hM, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [hxf]
      exact hEach3 i
    · rw [Fintype.sum_sum_type,
        Finset.sum_eq_single l (fun j _ hj => by rw [hOffDiagPderiv l j hj, map_zero, mul_zero]) (by simp)]
      have hinl : ∀ t, pderiv (Sum.inl t) (off_lines_criterion P l) = rename (f l) (pderiv (some t) (P l)) :=
        fun t => hpd l (some t)
      have hinr : pderiv (Sum.inr l) (off_lines_criterion P l) = rename (f l) (pderiv none (P l)) := hpd l none
      simp only [hinl, hinr, aeval_rename, hVal2]
      simp only [v, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      set g : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim (l : 𝒢.K) 𝒢.T
      have hchain := derivation_aeval_eq_sum_pderiv14 (𝒢.D s) g (P l)
      rw [hPRel l, map_zero, Fintype.sum_option] at hchain
      have hDual7 : ∀ t, 𝒢.D s (𝒢.T t) = if s = t then 1 else 0 := 𝒢.dual s
      have hg0 : g none = l := rfl
      have hgs : ∀ t, g (some t) = 𝒢.T t := fun _ => rfl
      simp only [hg0, hgs, hDual7, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at hchain
      have hA1 := (aeval_mem_and_val_aeval12 𝒢.z g (hgA l) (pderiv none (P l))).1
      have hA2 := (aeval_mem_and_val_aeval12 𝒢.z g (hgA l) (pderiv (some s) (P l))).1
      have hDA : 𝒢.D s (l : 𝒢.K) ∈ 𝒢.z.A := (hDerivWeighted s _ (hreg l l.2)).1
      have := congrArg 𝒢.z.val hchain
      rw [hZeroTerm, mem_and_val_add 𝒢.z (mul_mem hA1 hDA) hA2, mem_and_val_mul 𝒢.z hA1 hDA] at this
      linear_combination -this
  rcases hDF n β (Fin 𝒢.s) Φ P (by simpa using hsn) (by simpa using hΦ)
    (fun l => ⟨(hPBound15 l).1.trans (le_trans (by rfl) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this)),
      (hPBound15 l).2.trans (Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this))⟩) F x v htan with hE | hCase11
  · exact Or.inl hE
  refine Or.inr fun N ℓ hℓ hfr => ?_
  choose U hUMem4 hUNonzero2 hUSpec9 using hfr
  have hAux : ∀ (u : Fin 𝒢.s → 𝒢.K) (hu : ∀ i, u i ∈ Φ), logJacobianDet 𝒢.D u ≠ 0 →
      tangentLogMinor x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (logJacobianDet 𝒢.D u) ∧
        tangentLogMinor x v (fun t => .inr ⟨u t, hu t⟩) ≠ 0 := by
    intro u hu hIndexJ
    have hUWeighted : ∀ i, 𝒢.weightedSimplex 2 L (u i) := fun i => hreg _ (hu i)
    have hu0 : ∀ i, u i ≠ 0 := by
      intro i h0
      apply hIndexJ
      unfold logJacobianDet
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hinv : ∀ i, 𝒢.weightedSimplex 2 (L + 1) (u i)⁻¹ := fun i => (hSizeSpec3.2.2.2.2.1 (u i) hRBound (hUWeighted i)).2
    have hValZero : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => (hSizeSpec3.2.2.2.2.1 (u i) hRBound (hUWeighted i)).1 (hu0 i)
    have hEst : ∀ b i, 𝒢.weightedSimplex 2 (L + endpointCutWeight a 2) (𝒢.D b (u i)) := fun b i => hDerivWeighted b _ (hUWeighted i)
    have hAddBound2 : ∀ b i, (Matrix.of fun b i => 𝒢.D b (u i) / u i) b i ∈ 𝒢.z.A := fun b i => by
      rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (hEst b i).1 (hinv i).1
    have heq : tangentLogMinor x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (logJacobianDet 𝒢.D u) := by
      unfold tangentLogMinor logJacobianDet
      rw [(det_mem_and_val_det4 𝒢.z _ hAddBound2).2]
      congr 1
      ext b i
      simp only [Matrix.of_apply, Matrix.map_apply, v, x, Sum.elim_inr, div_eq_mul_inv]
      rw [mem_and_val_mul 𝒢.z (hEst b i).1 (hinv i).1, val_inv_of_mem_of_ne_zero 𝒢.z (hUWeighted i).1 (hinv i).1 (hu0 i)]
    refine ⟨heq, ?_⟩
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => 𝒢.D b (u i)
    have hDetAux4 := (hPairNondeg F 𝒢 a 2 (L + endpointCutWeight a 2) hLocalTwo).2.1 (Fin 𝒢.s) M (by simpa using hsa)
      fun b i => hEst b i
    have hJ' := hIndexJ
    rw [log_jacobian_det_eq_det_mul_inv_prod] at hJ'
    have hDetAux : 𝒢.z.val M.det ≠ 0 :=
      ((hSizeAux F 𝒢 a 2 (L + endpointCutWeight a 2 + endpointCutWeight a 2)).2.2.2.2.1 _ hRNe hDetAux4.1).1 (left_ne_zero_of_mul hJ')
    have hProdBound := prod_mem_and_val_prod2 𝒢.z Finset.univ (fun i => (u i)⁻¹) fun i _ => (hinv i).1
    rw [heq, log_jacobian_det_eq_det_mul_inv_prod, mem_and_val_mul 𝒢.z hDetAux4.1.1 hProdBound.1, hProdBound.2]
    refine mul_ne_zero hDetAux (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    rw [val_inv_of_mem_of_ne_zero 𝒢.z (hUWeighted i).1 (hinv i).1 (hu0 i)]
    exact inv_ne_zero (hValZero i)
  let B := {I : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ // tangentLogMinor x v I ≠ 0}
  let c : IndexSet F → B := fun w => ⟨fun t => .inr ⟨U w t, hUMem4 w t⟩, (hAux (U w) (hUMem4 w) (hUNonzero2 w)).2⟩
  have hxB : ∀ (I : B) t, x (I.1 t) ≠ 0 := by
    intro I t h0
    apply I.2
    unfold tangentLogMinor
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]
  have key := PairInequalityTransfer.finsum_le_place_log_sum_add_error hPL (fun I : B => tangentLogMinor x v I.1)
    (fun (I : B) t => x (I.1 t)) (fun I => I.2) hxB c N ℓ hℓ fun w => by
      have h := hUSpec9 w
      rw [← (hAux (U w) (hUMem4 w) (hUNonzero2 w)).1] at h
      exact h
  have hF := hCase11 (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) (fun w => (c _).2)
    fun w => (c _).2
  change _ ≤ 1 / 2 ^ β * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) + _ at hF
  have hFrameEstimate : placeLogSum (fun I : B => tangentLogMinor x v I.1) (fun (I : B) t => x (I.1 t))
      (fun w => c (.inl w)) (fun w => c (.inr w)) = placeLogSum (tangentLogMinor x v) (fun I s => x (I s))
      (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) := rfl
  linarith

end ArithmeticCore.V.AtlasAssembly
