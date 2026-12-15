/- Reading edition
Expresses embedded logarithmic derivatives and their pairings through matrix products and
uses determinant nonvanishing and coefficient uniqueness in the forward step.
-/

module
public import P.Vojta.R.RationalPlacesVolumeExcessReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.stages2.ForwardStep
open Module StatementData Filter Matrix ArithmeticCore.V.AbcCriteria.Assumptions2

def logJacobianMatrix {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (f : Fin r → K) :
    Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

theorem mapped_log_deriv_matrix_det_ne_zero {K K' : Type} [Field K] [CharZero K] [Field K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (h : logJacobianDet v f ≠ 0) : ((logJacobianMatrix v f).map j).det ≠ 0 := by
  have e : ((logJacobianMatrix v f).map j).det = j (logJacobianMatrix v f).det := (RingHom.map_det j _).symm
  rw [e]
  exact (map_ne_zero j).2 h

theorem log_deriv_map_eq_vec_mul {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (k : Fin r) :
    u (j (f k)) / j (f k) = (c ᵥ* (logJacobianMatrix v f).map j) k := by
  simp only [hu, vecMul, dotProduct, Matrix.map_apply, logJacobianMatrix, Matrix.of_apply, map_div₀, Finset.sum_div,
    mul_div_assoc]

theorem log_deriv_pairing_eq_dot_product {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] (j : K →+* K') {r : ℕ}
    (v : Fin r → Derivation ℚ K K) (u : Derivation ℚ K' K') (c : Fin r → K')
    (hu : ∀ x, u (j x) = ∑ a, c a * j (v a x)) (f : Fin r → K) (h : Fin r → K') :
    logDerivPairing (fun k => j (f k)) h u = c ⬝ᵥ ((logJacobianMatrix v f).map j *ᵥ h) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  show ∑ k, h k * (u (j (f k)) / j (f k)) = ∑ k, h k * (c ᵥ* (logJacobianMatrix v f).map j) k
  exact Finset.sum_congr rfl fun k _ => by rw [log_deriv_map_eq_vec_mul j v u c hu f k]

theorem eq_of_invertible_matrix_row_sums {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ) (hM : M.det ≠ 0) (c d : Fin r → ℚ)
    (h : ∀ a, ∑ k, c k * M a k = ∑ k, M a k * d k) : c = d := by
  refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero hM (funext fun a => ?_))
  have e : ∑ k, M a k * (c k - d k) = ∑ k, c k * M a k - ∑ k, M a k * d k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  show ∑ k, M a k * (c k - d k) = 0
  rw [e, h a, sub_self]

theorem exists_rep_of_scaled_integer_steps {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) (S : Finset X.K) :
    ∃ Φ : Finset X.K, X.RepresentsWithOpposite Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ := by
  classical
  have hT : ∀ i, X.T i ≠ 0 ∧ X.T i ≠ -1 := by
    intro i
    have h := X.basis.1.transcendental i
    refine ⟨fun h0 => h (h0 ▸ isAlgebraic_zero), fun h1 => h ?_⟩
    rw [h1]
    simpa using isAlgebraic_algebraMap (R := X.κ) (A := X.K) (-1)
  let Φ := (S ∪ Finset.univ.biUnion fun i => ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K)).filter (· ≠ 0)
  refine ⟨Φ, ⟨fun f hf => (Finset.mem_filter.1 hf).2, fun i => ?_⟩,
    fun f hf h0 => Finset.mem_filter.2 ⟨Finset.mem_union_left _ hf, h0⟩⟩
  have mem : ∀ y ∈ ({X.T i, 1 + X.T i, 1 + (X.T i)⁻¹} : Finset X.K), y ≠ 0 → y ∈ Φ := fun y hy h0 =>
    Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩), h0⟩
  obtain ⟨h0, h1⟩ := hT i
  refine ⟨mem _ (by simp) h0, mem _ (by simp) fun h => h1 (by linear_combination h), mem _ (by simp) fun h => h1 ?_⟩
  field_simp at h
  linear_combination h

end ArithmeticCore.V.AbcCriteria.stages2.ForwardStep

namespace ArithmeticCore.V.AbcCriteria.stages2
open Module StatementData Filter Matrix ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.AbcCriteria.stages2.ForwardStep

theorem volume_excess_rank_reduction : RankReductionStep := by
  intro values adjoin curve jacobianMatrix tagCoordMap auxiliary_structure_of_components 𝒮 X Φ r v μ hΦ hWitness ⟨θ, hθ, hLatticeNorm⟩
  classical
  obtain ⟨-, -, -, hValBound8, -, hEventually15, -, hValLimit⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Fin r → X.K, logJacobianDet v f₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := hLatticeNorm.exists
    obtain ⟨f, -, -, hf, -⟩ := hi none
    exact ⟨f, hf⟩
  have hB₀ := mapped_log_deriv_matrix_det_ne_zero X.ι v f₀ hf₀
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin r → 𝒮.𝔸.L, (logJacobianMatrix v f₀).map X.ι *ᵥ c₀ = θ :=
    ⟨((logJacobianMatrix v f₀).map X.ι)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hB₀), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hθ (by rw [← hc₀, show c₀ = 0 from funext h, mulVec_zero])
  obtain ⟨X', j, g, hj, hg, hgen⟩ := adjoin 𝒮 X (Fin r) fun k => c₀ k / c₀ i₀
  have hg₁ : g i₀ = 1 := X'.ι.injective (by rw [hg, map_one, div_self hi₀])
  have hThetaNe : c₀ = c₀ i₀ • fun k => X'.ι (g k) := funext fun k => by
    show c₀ k = c₀ i₀ * X'.ι (g k)
    rw [hg]
    field_simp
  have hMapEq37 : ∀ (f : Fin r → X.K) (h : Fin r → X'.K), (logJacobianMatrix v f).map X.ι *ᵥ (fun k => X'.ι (h k)) =
      fun a => X'.ι (((logJacobianMatrix v f).map j *ᵥ h) a) := by
    intro f h
    funext a
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, hj]
  obtain ⟨W, hW, hsurj, hinv⟩ := curve 𝒮 X X' j r v hj hWitness.1
  have hA₀ := mapped_log_deriv_matrix_det_ne_zero j v f₀ hf₀
  have hSmallDist : ∀ y : Fin r → X'.K, ∃ u ∈ W, ∀ k, u (j (f₀ k)) / j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, huSpec⟩ := hsurj (y ᵥ* ((logJacobianMatrix v f₀).map j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [log_deriv_map_eq_vec_mul j v u _ huSpec, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ W, (∀ k, u (j (f₀ k)) / j (f₀ k) = 0 ∧ u (g k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨-, c, hc⟩ := (hW.mem_iff u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← log_deriv_map_eq_vec_mul j v u c hc]
      exact (h k).1)
    exact hgen u (fun x => by simp [hc, hc0]) fun k => (h k).2
  obtain ⟨labelIndex, cn, b, hRelation5, hComparison5, hb, hSpan, hHtShift, hKer, hEvalEq6, hMemRadical, hDetAux4⟩ :=
    jacobianMatrix X'.K (Fin r) W (fun k => j (f₀ k)) g (hinv hWitness) ⟨i₀, hg₁⟩ hSmallDist hsep
  have hVanish2 : ∀ u ∈ W, ∀ x ∈ X'.κ, u x = 0 := fun u hu => ((hW.mem_iff u).1 hu).1
  have hProdNe3 : ∀ x, b x ∈ W := fun x => hSpan ▸ Submodule.subset_span ⟨x, rfl⟩
  let e := Fintype.equivFin ((Fin labelIndex ⊕ Fin cn) ⊕ Unit)
  have hSpanEq : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = W := by
    rw [← hSpan]
    exact congrArg _ (e.symm.surjective.range_comp b)
  have hIndepComp : X'.IndependentVerticalDerivations fun a => b (e.symm a) := ⟨fun a => hVanish2 _ (hProdNe3 _), hb.comp _ e.symm.injective⟩
  obtain ⟨good, hGood⟩ : ∃ good : Finset (Fin r → Φ), ∀ F, F ∈ good ↔ logJacobianDet v (fun k => (F k : X.K)) ≠ 0 :=
    ⟨Finset.univ.filter fun F => logJacobianDet v (fun k => (F k : X.K)) ≠ 0, fun F => by simp⟩
  obtain ⟨placeLabel, importedConstantH⟩ : ∃ placeLabel : (Fin r → Φ) → Fin r → X'.K, ∀ F ∈ good,
      (logJacobianMatrix v fun k => (F k : X.K)).map j *ᵥ placeLabel F = (logJacobianMatrix v f₀).map j *ᵥ g :=
    ⟨fun F => ((logJacobianMatrix v fun k => (F k : X.K)).map j)⁻¹ *ᵥ ((logJacobianMatrix v f₀).map j *ᵥ g), fun F hF => by
      dsimp only
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (mapped_log_deriv_matrix_det_ne_zero j v _ ((hGood F).1 hF))),
        one_mulVec]⟩
  obtain ⟨𝒯, hTSpec11⟩ : ∃ 𝒯 : Finset ((Fin r → X'.K) × (Fin r → X'.K)),
      ∀ p, p ∈ 𝒯 ↔ ∃ F ∈ good, ((fun k => j (F k : X.K)), placeLabel F) = p := ⟨good.image _, fun p => Finset.mem_image⟩
  obtain ⟨Φ', hPhiAux, hsub⟩ := exists_rep_of_scaled_integer_steps X' (Φ.image j ∪ 𝒯.biUnion fun p =>
    Finset.univ.biUnion fun kl : Fin r × Fin r => {p.2 kl.1 / p.2 kl.2, 1 + p.2 kl.1 / p.2 kl.2})
  have hMapMem11 : ∀ f ∈ Φ, j f ∈ Φ' := fun f hf =>
    hsub _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero j).2 (hΦ.1 f hf))
  have hEvalAgree : ∀ p ∈ 𝒯, (∀ x, logDerivPairing p.1 p.2 (b x) = logDerivPairing (fun k => j (f₀ k)) g (b x)) ∧ ∀ k l,
      (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ') ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ') := by
    intro p hp
    refine ⟨fun x => ?_, fun k l => ?_⟩
    · obtain ⟨F, hF, rfl⟩ := (hTSpec11 p).1 hp
      obtain ⟨-, c, hc⟩ := (hW.mem_iff (b x)).1 (hProdNe3 x)
      exact (log_deriv_pairing_eq_dot_product j v (b x) c hc _ (placeLabel F)).trans
        ((congrArg (c ⬝ᵥ ·) (importedConstantH F hF)).trans (log_deriv_pairing_eq_dot_product j v (b x) c hc f₀ g).symm)
    · have mem : ∀ y ∈ ({p.2 k / p.2 l, 1 + p.2 k / p.2 l} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (hsub y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨p, hp, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (by simp), mem _ (by simp)⟩
  have hGrowthAux3 : ∀ᶠ i in 𝒮.U, ∀ F ∈ good, (∀ a, 𝒮.𝔸.val i (θ a) = ∑ k,
      𝒮.𝔸.val i (((logJacobianMatrix v fun k => (F k : X.K)).map X.ι) a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (placeLabel F k))) ∧
      ((((logJacobianMatrix v fun k => (F k : X.K)).map X.ι).map (𝒮.𝔸.val i)).det ≠ 0) := by
    refine (Filter.eventually_all_finset good).2 fun F hF => ?_
    have hTheta16 : θ = (logJacobianMatrix v fun k => (F k : X.K)).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (placeLabel F k)) :=
      calc θ = (logJacobianMatrix v f₀).map X.ι *ᵥ c₀ := hc₀.symm
        _ = (logJacobianMatrix v f₀).map X.ι *ᵥ (c₀ i₀ • fun k => X'.ι (g k)) := congrArg _ hThetaNe
        _ = _ := by rw [mulVec_smul, mulVec_smul, hMapEq37, hMapEq37, importedConstantH F hF]
    obtain ⟨B, hB⟩ : ∃ B, B = (logJacobianMatrix v fun k => (F k : X.K)).map X.ι := ⟨_, rfl⟩
    rw [← hB] at hTheta16 ⊢
    have hSubsetF : B.det ≠ 0 := hB ▸ mapped_log_deriv_matrix_det_ne_zero X.ι v _ ((hGood F).1 hF)
    have prod_char_eq_char_sum : ∀ᶠ i in 𝒮.U, ∀ a, 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (placeLabel F k))) =
        ∑ k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (placeLabel F k))) :=
      Filter.eventually_all.2 fun a => (hEventually15 (Fin r) Finset.univ fun k => B a k * (c₀ i₀ * X'.ι (placeLabel F k))).mono
        fun i h => h.1
    have hIntegralMul : ∀ᶠ i in 𝒮.U, ∀ a k, 𝒮.𝔸.val i (B a k * (c₀ i₀ * X'.ι (placeLabel F k))) =
        𝒮.𝔸.val i (B a k) * 𝒮.𝔸.val i (c₀ i₀ * X'.ι (placeLabel F k)) :=
      Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun k => 𝒮.𝔸.val_mul _ _
    filter_upwards [prod_char_eq_char_sum, hIntegralMul, hValLimit (Fin r) B, hValBound8 _ hSubsetF] with i hs hm hd hn
    refine ⟨fun a => ?_, by rwa [← hd]⟩
    rw [hTheta16]
    show 𝒮.𝔸.val i (∑ k, B a k * (c₀ i₀ * X'.ι (placeLabel F k))) = _
    rw [hs a]
    exact Finset.sum_congr rfl fun k _ => hm a k
  have hRealization : ∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ' ∧ X'.admissibleTermAssignment i w (p.1 k) ∧
      placeNorm w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (p.2 k))) ≤ bound 𝒮 μ i w := by
    filter_upwards [hLatticeNorm, hGrowthAux3] with i hi hl w
    obtain ⟨f, c, hfc, hf, hContAux⟩ := hi w
    let F : Fin r → Φ := fun k => ⟨f k, (hfc k).1⟩
    have hF : F ∈ good := (hGood F).2 hf
    have hcd := eq_of_invertible_matrix_row_sums _ (hl F hF).2 c (fun k => 𝒮.𝔸.val i (c₀ i₀ * X'.ι (placeLabel F k)))
      fun a => (hContAux a).symm.trans ((hl F hF).1 a)
    refine ⟨((fun k => j (f k)), placeLabel F), (hTSpec11 _).2 ⟨F, hF, rfl⟩, fun k => ⟨hMapMem11 _ (hfc k).1, ?_, ?_⟩⟩
    · intro q hq hE
      show placeNorm w (𝒮.𝔸.val i (X'.ι (j (f k)))) = 1
      rw [hj]
      exact (hfc k).2.1 q hq hE
    · show placeNorm w (𝒮.𝔸.val i (c₀ i₀ * X'.ι (placeLabel F k))) ≤ _
      calc _ = placeNorm w (c k) := by rw [hcd]
        _ ≤ _ := (hfc k).2.2
  have hAux5 := auxiliary_structure_of_components 𝒮 X' Φ' r labelIndex cn _ (fun k => j (f₀ k)) g b (fun a => b (e.symm a)) (c₀ i₀) μ 𝒯 hPhiAux
    ⟨fun a => hVanish2 _ (hProdNe3 a), hb⟩ hIndepComp hi₀ (by rw [hSpan, hSpanEq]) (by rw [hSpan]; exact hinv hWitness) hKer hEvalEq6 hMemRadical
    hDetAux4 hEvalAgree hRealization
  have hLinearGrowth := tagCoordMap 𝒮 X X' j Φ Φ' r _ v (fun a => b (e.symm a)) hΦ hPhiAux hMapMem11 hWitness.1 hIndepComp (by rw [hSpanEq]; exact hW)
  refine ⟨X', Φ', labelIndex, fun a => b (.inl (.inl a)), by simpa using hRelation5, hPhiAux, ⟨⟨fun a => hVanish2 _ (hProdNe3 _),
    hb.comp _ (Sum.inl_injective.comp Sum.inl_injective)⟩, fun a a' => hHtShift _ (Submodule.subset_span ⟨a, rfl⟩) _
      (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast (by simpa using hComparison5 : cn + 2 ≤ 2 * r)
  have key : 2 * min μ (r * μ) ≤ (cn + 2) * μ := by
    rcases le_total 0 μ with h | h
    · have := min_le_left μ (r * μ)
      nlinarith [Nat.cast_nonneg (α := ℝ) cn]
    · have := min_le_right μ (r * μ)
      nlinarith
  unfold ScaledEmbedding.symmetricTowerExcess at hLinearGrowth ⊢
  linarith

end ArithmeticCore.V.AbcCriteria.stages2
