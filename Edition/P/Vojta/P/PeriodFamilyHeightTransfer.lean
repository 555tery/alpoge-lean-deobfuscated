/- Reading edition
Combines family, covering, counting and unrestricted degree hypotheses using monotonicity
of bounds for imported models and period representations.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.B.BoundedRelationsFromTowerPlaceSums
public import P.Vojta.S.SelectedPlacePositiveLogBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Module StatementData Height ArithmeticCore.V.AuxiliaryTower
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

private theorem add_one_cube_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : (b + 1) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num
  · calc (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem self_le_growth9 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_succ b).trans ((Nat.le_self_pow (by norm_num) _).trans (add_one_cube_le_growth hG b))

private theorem four_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem growth_iterate_le_lift {G G' : ℕ → ℕ} (h : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ G' b :=
  (Function.monotone_iterate_of_id_le (fun x => self_le_growth9 h.1 x) hi b).trans (h.2 b)

private theorem bounded_mono {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem univariate_coeff_bound_mono {σ : Type} {g g' : ℕ} (h : g ≤ g')
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => bounded_mono h (hq.2 k)⟩

private theorem imported_model_bound_mono3 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : ImportedModel γ s Φ B} {g g' : ℕ} (h : g ≤ g') (hM : ImportedModelSize g 𝓜) : ImportedModelSize g' 𝓜 :=
  ⟨hM.1.trans h, bounded_mono h hM.2.1, univariate_coeff_bound_mono h hM.2.2.1,
    fun f => univariate_coeff_bound_mono h (hM.2.2.2.1 f), fun β => bounded_mono h (hM.2.2.2.2 β)⟩

private theorem complexity_bounded_mono {γ ι ζ φ : Type} {𝒜 : PeriodRepresentation γ ι ζ φ} {g g' : ℕ} (h : g ≤ g')
    (hA : periodRepresentationBound g 𝒜) : periodRepresentationBound g' 𝒜 :=
  ⟨bounded_mono h hA.1, univariate_coeff_bound_mono h hA.2.1, fun f i => univariate_coeff_bound_mono h (hA.2.2.1 f i),
    fun f => univariate_coeff_bound_mono h (hA.2.2.2 f)⟩

private theorem quadratic_sum_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * (b * b) + 3 * b + 1 ≤ G b := by
  refine le_trans ?_ (add_one_cube_le_growth hG b)
  have : 0 ≤ b * b * b := Nat.zero_le _
  nlinarith

theorem transfer_of_family_cover_count_product : labelHeightAlgebraicityStep := by
  intro G G' hG family cover count product γ Φ B _ _ _ s 𝓜 I n k g C fiberSumTensor hcomp hBounded3 hn hnk hC4
  have normSqSum := hG.1
  have mono := normSqSum.1
  have hGrowthLe3 := self_le_growth9 normSqSum
  have hIneq2 := add_one_cube_le_growth normSqSum
  have hAtomCount2 := hBounded3.1
  obtain ⟨D', hOrdLe, hD'⟩ := family γ Φ B s 𝓜 I g fiberSumTensor hcomp hBounded3 n hn
  set scale2 : ℕ := D' * card Φ * g + 1 with hNDef7
  obtain ⟨e, heLeOne, he⟩ := hD' k scale2
  have hgm : g ≤ G (G g) := (hGrowthLe3 g).trans (hGrowthLe3 _)
  have hDLe8 : D' ≤ G (G g) := by
    refine hOrdLe.trans (mono ?_)
    have := quadratic_sum_le_growth normSqSum g
    have : 0 ≤ g * g := Nat.zero_le _
    omega
  have hPowLe21 : scale2 ≤ G (G (G g)) := by
    have h1 : card Φ ≤ G (G g) := by omega
    have h2 := hIneq2 (G (G g))
    have h3 : D' * card Φ * g ≤ G (G g) * G (G g) * G (G g) := by gcongr
    nlinarith
  have hEpsT : e ≤ G (G (G (G (G g)))) := by
    refine heLeOne.trans (mono ?_)
    have h1 := quadratic_sum_le_growth normSqSum (G (G (G g)))
    have h2 : g ≤ G (G (G g)) := hgm.trans (hGrowthLe3 _)
    have : 0 ≤ G (G (G g)) * G (G (G g)) := Nat.zero_le _
    omega
  refine ⟨e, hEpsT.trans (growth_iterate_le_lift hG (by norm_num : 5 ≤ 99) g), ?_⟩
  intro 𝒞 l D p₀ d g' C' r hg' hC' hr hsize hForms
  have hgg' : g ≤ g' := by omega
  obtain ⟨hfin, hcard⟩ := count Φ B s g' (by omega)
  have : Fintype 𝒞 := (hfin.subset fun κ hκ => hsize κ hκ).fintype
  have hCardLe29 : card 𝒞 ≤ G g' := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard (fun κ hκ => hsize κ hκ) hfin).trans hcard
  set b := G (G (G g')) with hbDef2
  have hGPrimeLe3 : g' ≤ b := (hGrowthLe3 g').trans ((hGrowthLe3 _).trans (hGrowthLe3 _))
  have hPowLeB : scale2 ≤ b := hPowLe21.trans (mono (mono (mono hgg')))
  have hDPrimeBound2 : D' ≤ b := hDLe8.trans ((mono (mono hgg')).trans (hGrowthLe3 _))
  have hcb : card 𝒞 ≤ b := hCardLe29.trans (mono ((hGrowthLe3 g').trans (hGrowthLe3 _)))
  have hb1 := hIneq2 b
  have hTotalLe2 : scale2 * l + (scale2 * D + D') + card 𝒞 ≤ G b := by
    have h1 : scale2 * l ≤ b * b := Nat.mul_le_mul hPowLeB (by omega)
    have h2 : scale2 * D ≤ b * b := Nat.mul_le_mul hPowLeB (by omega)
    nlinarith
  have hRel : ∀ f : 𝒞, labelBoundedBy (G b) { f.1 with N := scale2 * f.1.N } := by
    intro f
    obtain ⟨h1, h2⟩ := hsize f.1 f.2
    refine ⟨fun i => (h1 i).trans (hGPrimeLe3.trans (hGrowthLe3 b)), ?_⟩
    have h3 : scale2 * f.1.N ≤ b * b := Nat.mul_le_mul hPowLeB (by omega)
    change f.1.ε + scale2 * f.1.N ≤ G b
    nlinarith
  obtain ⟨𝒜, hCoverCard2, hLimit, formHeight2, hPAux⟩ := cover γ Φ B s 𝓜 𝒞 (fun f => { f.1 with N := scale2 * f.1.N })
    (scale2 * l) (scale2 * D + D') (G b) (imported_model_bound_mono3 (hgg'.trans (hGPrimeLe3.trans (hGrowthLe3 b))) hBounded3) hTotalLe2
    hRel
  have hForms2 : 𝒜.HasBoundedCoordDualDecomposition I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, hQ, hQZeroSpec, hR₀⟩ := hForms p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, hWeight, hQSpec, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ hQ hQZeroSpec
    have hR : ∀ (i : Fin m) (f : 𝒞), ∃ R, R ∈ weightAtMost p _ _ 1 e ∧
        FrameExponentData.CoordDual 𝓜 { f.1 with N := scale2 * f.1.N } (scale2 * l) (scale2 * D + D') p n c (Q i) R := by
      intro i f
      obtain ⟨R₀, hR0Mem, hRZeroRefines⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ hR0Mem hRZeroRefines
    choose R hQMem15 hRDeg using hR
    refine ⟨m, Q, A, R, h, hh, hWeight, hQSpec, fun i => ⟨mem_weight_at_most_of_le12 (hA i).1 ?_,
      fun f => ⟨mem_weight_at_most_of_le12 (hQMem15 i f) ?_, formHeight2 p n c f (Q i) (R i f) (hRDeg i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  set g₂ := G (G b) with hG2_2
  have hbg2 : b ≤ g₂ := (hGrowthLe3 b).trans (hGrowthLe3 _)
  have hELeG2 : e ≤ g₂ := hEpsT.trans (mono (mono (mono (mono (mono hgg')))))
  have hFourLe7 : 4 ≤ g₂ := four_le_growth normSqSum _
  have hGTwoLe2 : g₂ ≤ G g₂ := hGrowthLe3 g₂
  have hSummable4 : n + max e p₀ + e + d + card γ + card (Fin s) + card Bool + card (TowerConstants2 Φ s) +
      card 𝒞 ≤ G g₂ := by
    simp only [TowerConstants2, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    have h1 := quadratic_sum_le_growth normSqSum g₂
    have h2 : max e p₀ ≤ e + p₀ := max_le (by omega) (by omega)
    have h3 : 4 * g₂ ≤ g₂ * g₂ := Nat.mul_le_mul_right g₂ hFourLe7
    omega
  have hgAux : (g : ℝ) ≤ G g₂ := by exact_mod_cast hgg'.trans (hGPrimeLe3.trans (hbg2.trans hGTwoLe2))
  have hGPrime5 : (g' : ℝ) ≤ G g₂ := by exact_mod_cast hGPrimeLe3.trans (hbg2.trans hGTwoLe2)
  have hr0 : 0 < r := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg g')
  obtain ⟨ρ, hρ, hConcavity⟩ := product γ (Fin s) Bool (TowerConstants2 Φ s) 𝒞 𝒜 I n (max e p₀) e d (G g₂) 1
    (max (max C C') 0) r trivial hn (hLimit I fiberSumTensor) hForms2 hSummable4 (complexity_bounded_mono hGTwoLe2 hCoverCard2)
    (by rw [mul_one]; exact_mod_cast (hFourLe7.trans hGTwoLe2).trans' (by norm_num))
    (max_le (max_le (hC4.trans hgAux) (hC'.trans hGPrime5)) (Nat.cast_nonneg _))
    (hr.trans (mul_le_mul_of_nonneg_right hGPrime5 hr0.le))
  have hRhoPos2 : 0 < ρ :=
    pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg (G (G g₂)))
  have hSevenLeG : (G (G g₂) : ℝ) ≤ G' g' := by
    exact_mod_cast growth_iterate_le_lift hG (by norm_num : 7 ≤ 99) g'
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right hSevenLeG hRhoPos2.le), ?_⟩
  intro F _ _ hd J c t ϑ v u a₀ b₀ hdisc hc hcg hComparisonStep hWitness hu hdl hW heAux ha hb horder
  have hJNonneg : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    exact (pos_of_mul_pos_right (by linarith : 0 < ρ * J) hRhoPos2.le).le
  have hDPos : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, hWSpec, -, -⟩ := fiberSumTensor F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW heAux
  have hVNe : ∀ g, v g ≠ 0 := fun g h0 => by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hNonzero : ∀ (κ : FrameExponentData Φ B s) (l₀ D₀ : ℕ), κ.auxiliary_structure_of_components 𝓜 l₀ D₀ v u ≠ 0 := fun κ l₀ D₀ =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hVNe _)) (pow_ne_zero _ (hVNe _))) (Units.ne_zero _)
  obtain ⟨hD0, hHt, hz, hβ⟩ := hPAux F c t ϑ v u hdl hW heAux
  have hle : ∀ x : ℝ, x ≤ max (max C C') 0 → x * J ≤ max (max C C') 0 * J := fun x hx =>
    mul_le_mul_of_nonneg_right hx hJNonneg
  let a' : InfinitePlace F → 𝒞 := fun w => ⟨a₀ w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w => ⟨b₀ w, (hb w).1⟩
  have hRatio : (fun f : 𝒞 => evalCoeffPoly c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      evaluationHom2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) =
      fun f : 𝒞 => f.1.auxiliary_structure_of_components 𝓜 l D v u ^ scale2 * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [FrameExponentData.auxiliary_structure_of_components, Units.val_pow_eq_pow_val]
    ring
  have hsum := negative_local_log_sum_pow_mul_pow (fun f : 𝒞 => f.1.auxiliary_structure_of_components 𝓜 l D v u) (fun f : 𝒞 => v f.1.top)
    (fun f => hNonzero _ _ _) (fun f => hVNe _) scale2 D' a' b'
  have hS : negativeLocalLogSum (fun f : 𝒞 => f.1.auxiliary_structure_of_components 𝓜 l D v u) a' b' =
      negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.auxiliary_structure_of_components 𝓜 l D v u) a₀ b₀ := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ negativeLocalLogSum (fun f : 𝒞 => v f.1.top) a' b' := by
    have := selected_local_log_sum_le_sum_log_height selected_place_height_bound v hVNe (fun w => (a₀ w).top) (fun w => (b₀ w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a₀ w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b₀ w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ card Φ * (d * (max C 0 * J)) := by
    have hg : ∀ g, logHeight₁ (v g) ≤ d * (max C 0 * J) := fun g => by
      have h1 := hWitness g
      rw [StatementData.ht, hd, div_le_iff₀ hDPos] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) hJNonneg
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 hDPos.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ => hg g
      _ = card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hAux3 : (D' : ℝ) * card Φ * max C 0 + 1 ≤ scale2 := by
    have hCBound2 : max C 0 ≤ (g : ℝ) := max_le hC4 (Nat.cast_nonneg g)
    rw [hNDef7]
    push_cast
    gcongr
  have hJLe : 1 * J ≤ negativeLocalLogSum (fun f : 𝒞 => evalCoeffPoly c (Sum.elim t fun j => (u j : F)) ϑ (𝒜.β f) /
      evaluationHom2 c (Sum.elim t fun j => (u j : F)) 𝒜.D) a' b' := by
    rw [hRatio, hsum, hS]
    have hDJNonneg : 0 ≤ (d : ℝ) * J := mul_nonneg hDPos.le hJNonneg
    have h1 : (scale2 : ℝ) * (d * J) ≤ scale2 * negativeLocalLogSum (fun κ : FrameExponentData Φ B s => κ.auxiliary_structure_of_components 𝓜 l D v u) a₀ b₀ :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * negativeLocalLogSum (fun f : 𝒞 => v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * card Φ * max C 0 + 1) * (d * J) ≤ scale2 * (d * J) :=
      mul_le_mul_of_nonneg_right hAux3 hDJNonneg
    have hBasicBound : (1 : ℝ) ≤ d := by
      have : 0 < d := by exact_mod_cast hDPos
      exact_mod_cast this
    have h5 : J ≤ d * J := le_mul_of_one_le_left hJNonneg hBasicBound
    linarith
  have hCSpec9 : C ≤ max (max C C') 0 := (le_max_left C C').trans (le_max_left _ 0)
  exact hConcavity F hd J c (Sum.elim t fun j => (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i => match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← hWSpec i]
        exact (hWitness _).trans (hle _ hCSpec9)
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (hComparisonStep.trans (hle _ hCSpec9)) hD0 hHt
    (fun f h0 => hNonzero _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i => by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i => by rw [hz (a' w) i]; exact (ha w).2 i) hJLe

end ArithmeticCore.V.Vojta.TransferCertificate
