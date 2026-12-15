/- Reading edition
Establishes dimension preservation for polynomial actions on submodules killed by an
endomorphism power and tracks graded Witt shifts through scaled coordinates.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2
import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds
import P.Auxiliary.V.ValuedLatticeDistanceLemmas

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 logT coordinateFamily respectsWeights
    GeometricPoint2 Orthogonal2 coordLevel lowerUnit)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (CoordIndex)

private theorem val_inf_le_of_complement_split {L : Type*} [CompleteValuedLattice L] {V V' Y T E Z : L} (hV : IsCompl V V')
    (hY : Y = Y ⊓ V ⊔ Y ⊓ V') (hE : E ≤ V) (hDataZ : Z ≤ Y ⊔ V' ⊔ T) :
    val (E ⊓ Z) ≤ val (E ⊓ Y) + val T := by
  have cut : V ⊓ (Y ⊔ V') ≤ Y := by
    have h : Y ⊔ V' ≤ Y ⊓ V ⊔ V' :=
      sup_le (hY.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right
    refine (inf_le_inf_left V h).trans ?_
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, hV.symm.inf_eq_bot, sup_bot_eq]
    exact inf_le_left
  have h₁ : val (E ⊓ Z) ≤ val (E ⊓ (Y ⊔ V' ⊔ T)) := ValuedLattice.val_mono (inf_le_inf_left E hDataZ)
  have h₂ := ValuedLattice.val_inf_sub_le_of_le E (le_sup_left : Y ⊔ V' ≤ Y ⊔ V' ⊔ T)
  have h₃ := ValuedLattice.val_sup_add_val_inf2 (Y ⊔ V') T
  have h₄ := CompleteValuedLattice.val_nonneg ((Y ⊔ V') ⊓ T)
  have h₅ : val (E ⊓ (Y ⊔ V')) ≤ val (E ⊓ Y) :=
    ValuedLattice.val_mono (le_inf inf_le_left ((inf_le_inf_right _ hE).trans cut))
  linarith

private theorem measurable_set_finite_forall {B Ω : Type} [Finite B] [MeasurableSpace Ω] {q : B → Ω → Prop}
    (h : ∀ β, MeasurableSet {ω | q β ω}) : MeasurableSet {ω | ∀ β, q β ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

section DimensionTheory3
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem dim_map_aeval_eq {g : M.toSubmoduleModel.endomorphismAlgebra} {f : Polynomial K} (hf : f.coeff 0 = 1) {n : ℕ}
    {A : M.Sub Unit} (hA : A ≤ Sub.comapEnd (g ^ n) ⊥) :
    size2 (A.mapEnd (Polynomial.aeval g f) : M.Sub Unit) = size2 A := by
  have wittAdditionPullback : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have h := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at h
    linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := wittAdditionPullback.pow_right (n := n)
  have one : Polynomial.aeval g a * Polynomial.aeval g f + Polynomial.aeval g b * g ^ n = 1 := by
    simpa using congrArg (Polynomial.aeval g) hab
  have bot : A ⊓ Sub.comapEnd (Polynomial.aeval g f) ⊥ = ⊥ := by
    refine le_bot_iff.1 ((Sub.mapEnd_one _).ge.trans ?_)
    rw [← one]
    refine (Sub.mapEnd_add_le _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mapEnd_mul] <;>
      refine (Sub.map_end_mono _ ((Sub.gc_mapEnd_comapEnd _).l_le ?_)).trans (Sub.endoMap_bot _).le
    exacts [inf_le_right, inf_le_left.trans hA]
  rw [dim_eq_endo_add_ker (Polynomial.aeval g f) A, bot, dim_bot, add_zero]

private theorem map_aeval_le_of_map_pow_le {g : M.toSubmoduleModel.endomorphismAlgebra} (f : Polynomial K) {n : ℕ} {A B : M.Sub Unit}
    (hA : A ≤ Sub.comapEnd (g ^ n) ⊥) (h : ∀ i ≤ n, A.mapEnd (g ^ i) ≤ B) :
    A.mapEnd (Polynomial.aeval g f) ≤ B := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Sub.endoMap_sum_le fun i _ => (Sub.endoMap_smul_le _ _ _).trans ?_
  rcases le_total i n with hi | hi
  · exact h i hi
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, Sub.mapEnd_mul]
    exact ((Sub.map_end_mono _ ((Sub.gc_mapEnd_comapEnd _).l_le hA)).trans (Sub.endoMap_bot _).le).trans bot_le

private theorem aeval_image_le_of_invariant {g : M.toSubmoduleModel.endomorphismAlgebra} (f : Polynomial K) {A : M.Sub Unit}
    (hA : A.mapEnd g ≤ A) : A.mapEnd (Polynomial.aeval g f) ≤ A := by
  have pow : ∀ i : ℕ, A.mapEnd (g ^ i) ≤ A := by
    intro i
    induction i with
    | zero => rw [pow_zero, Sub.mapEnd_one]
    | succ i ih =>
      rw [pow_succ, Sub.mapEnd_mul]
      exact (Sub.map_end_mono _ hA).trans ih
  rw [Polynomial.aeval_eq_sum_range]
  exact Sub.endoMap_sum_le fun i _ => (Sub.endoMap_smul_le _ _ _).trans (pow i)

private theorem map_base_change_le {ι : Type} {G : respectsWeights M ι} {S : M.Sub Unit} (hS : G.weightedCoeffBound S)
    (s : Set ι) : S.mapEnd (G.prob s) ≤ S := by
  classical
  unfold respectsWeights.prob Finsupp.sum
  refine Sub.endoMap_sum_le fun i _ => ?_
  dsimp only
  split_ifs
  · exact hS i
  · exact (Sub.mapEnd_zero S).trans_le bot_le
private theorem dim_projected_aeval_eq {ι : Type} {G : respectsWeights M ι} {H U : Set ι} (hdisj : Disjoint H U)
    {g : M.toSubmoduleModel.endomorphismAlgebra} (hU : (G.sub2 U).mapEnd g ≤ G.sub2 U)
    (hMapEndLe : (G.sub2 (H ∪ U)).mapEnd g ≤ G.sub2 (H ∪ U))
    {f : Polynomial K} (hf : f.coeff 0 = 1) {h : ℕ} {A : M.Sub Unit} (hALeSub : A ≤ G.sub2 H)
    (hA : A ≤ Sub.comapEnd (g ^ h) ⊥) :
    size2 A = size2 ((A.mapEnd (Polynomial.aeval g f)).mapEnd (G.prob H)) := by
  set F := Polynomial.aeval g f with hF
  have hIdem : ∀ s, G.prob s * G.prob s = G.prob s := fun s => by rw [G.setProj_mul_setProj, Set.inter_self]
  set B := A ⊓ Sub.comapEnd (G.prob H * F) ⊥ with hB
  have hMapEndLe2 : B.mapEnd F ≤ G.sub2 U := by
    rw [Sub.endoMap_le_iff]
    intro x hx
    have h₁ := aeval_image_le_of_invariant f hMapEndLe
      ⟨x, (inf_le_left.trans (hALeSub.trans (G.sub_mono_on_support fun t ht _ => Or.inl ht))) hx, rfl⟩
    have h₂ : (G.prob H).1 (F.1 (x ())) = 0 := congrFun (Sub.mem_bot2.1 (Sub.mem_comapEnd.1 hx.2)) ()
    change _ ∈ (Sub.mapEnd (G.prob (H ∪ U)) ⊤).1 at h₁
    change _ ∈ (Sub.mapEnd (G.prob U) ⊤).1
    rw [Sub.mem_endoMap_top_iff_fixed (hIdem _)] at h₁ ⊢
    rintro ⟨⟩
    have h₃ := h₁ ()
    rw [G.setProj_union_of_disjoint hdisj] at h₃
    change (G.prob H).1 (F.1 (x ())) + (G.prob U).1 (F.1 (x ())) = F.1 (x ()) at h₃
    rw [h₂, zero_add] at h₃
    exact h₃
  have wittAdditionPullback : IsCoprime f Polynomial.X := ⟨1, -f.divX, by
    have e₀ := Polynomial.X_mul_divX_add f
    rw [hf, Polynomial.C_1] at e₀
    linear_combination -e₀⟩
  obtain ⟨u, w, huw⟩ := wittAdditionPullback.pow_right (n := h)
  have one : Polynomial.aeval g u * F + Polynomial.aeval g w * g ^ h = 1 := by
    simpa [hF] using congrArg (Polynomial.aeval g) huw
  have hBLeSub : B ≤ G.sub2 U := by
    refine (Sub.mapEnd_one B).ge.trans ?_
    rw [← one]
    refine (Sub.mapEnd_add_le _ _ _).trans (sup_le ?_ ?_) <;> rw [Sub.mapEnd_mul]
    · exact (Sub.map_end_mono _ hMapEndLe2).trans (aeval_image_le_of_invariant u hU)
    · exact (Sub.map_end_mono _ ((Sub.gc_mapEnd_comapEnd _).l_le (inf_le_left.trans hA))).trans
        ((Sub.endoMap_bot _).trans_le bot_le)
  have hB0 : B = ⊥ := by
    have h₁ := le_inf (inf_le_left.trans hALeSub) hBLeSub
    rwa [← G.sub_inter, hdisj.inter_eq, G.sub_empty, le_bot_iff] at h₁
  have h₁ := dim_eq_endo_add_ker (G.prob H * F) A
  rwa [← hB, hB0, dim_bot, add_zero, Sub.mapEnd_mul] at h₁
end DimensionTheory3

section IsEigen
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem scaled_exponent_add_single (t : CoordIndex dep → ℕ) (β β' : CoordIndex dep) (i : ℕ) :
    scaledCoord2 p (t + Pi.single β (p ^ β.1.2 * i)) β' =
      scaledCoord2 p t β' + if β' = β then (i : ℝ) else 0 := by
  unfold scaledCoord2
  rcases eq_or_ne β' β with rfl | h
  · have hp : (p : ℝ) ^ β'.1.2 ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    simp only [Pi.add_apply, Pi.single_eq_same, ite_true]
    push_cast
    field_simp
  · simp [h]

private theorem nu_pow_mul_proj (Z : GradedWittAction p dep) (β : CoordIndex dep) (k : ℕ) (t : CoordIndex dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + Pi.single β k) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.exists_uniform_gram_eq, ← mul_assoc, ih, mul_assoc, ← pow_succ, add_assoc,
      ← Pi.single_add, add_comm 1 k]

private theorem nu_scaled_pow_map_sub_le (Z : GradedWittAction p dep) (β : CoordIndex dep) (i : ℕ)
    {H H' : Set (CoordIndex dep → ℕ)} (h : ∀ t ∈ H, ∀ t' : CoordIndex dep → ℕ,
      (∀ β', scaledCoord2 p t' β' = scaledCoord2 p t β' + if β' = β then (i : ℝ) else 0) → t' ∈ H') :
    (Z.G.sub2 H).mapEnd ((Z.ν β ^ p ^ β.1.2) ^ i) ≤ Z.G.sub2 H' := by
  rw [← pow_mul]
  refine (Z.G.map_sub_le_image_of_proj_shift (φ := (· + Pi.single β (p ^ β.1.2 * i))) (fun t => ?_) H).trans
    (Z.G.sub_mono_on_support ?_)
  · conv_lhs => rw [← Z.G.idem t, ← mul_assoc, nu_pow_mul_proj]
  · rintro _ ⟨t, ht, rfl⟩ -
    exact h t ht _ (scaled_exponent_add_single t β · i)
end IsEigen


theorem coordinateKernelBound : kernelTailReduction := by
  intro scale len p _ ι _ _ dep n a e σ S I β hβ
  set b := Fintype.card (CoordIndex dep)
  set P := gridCorner b n a e σ
  obtain ⟨hEvalBound, hDeltaAux, -, hSigmaPow, -, -, -, -⟩ := scale b n a e σ P S.sizes rfl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast S.sizes.blocks
  have ha : 3 ≤ a := S.sizes.tail.1
  have hA : P.A = n * a * σ := rfl
  set h := ⌈P.N⌉₊
  have hhN : (h : ℝ) < P.N + 1 := Nat.ceil_lt_add_one (by linarith)
  have hhNonneg : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hσ : 0 < σ := by linarith
  have hn : (β.1.2 : ℝ) + 1 ≤ n := by
    have h₁ := β.2
    have h₂ := (S.depth β.1.1).2
    exact_mod_cast (by omega : β.1.2 + 1 ≤ n)
  have hn1 : (1 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) β.1.2]
  set q := p ^ β.1.2
  obtain ⟨f, hfProp, hf⟩ := S.Z.last β
  set g := S.Z.ν β ^ q with hg
  set F := Polynomial.aeval g f
  set H : Set (CoordIndex dep → ℕ) := {t | ∀ β', scaledCoord2 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  set U : Set (CoordIndex dep → ℕ) := {t | (∀ β' ≠ β, scaledCoord2 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Ico (P.Δ + 3) (2 * P.Δ + 3)) ∧ 2 * P.Δ + 3 ≤ scaledCoord2 p t β}
  have hMemIco : ∀ t ∈ H, scaledCoord2 p t β ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3) := fun t ht => by
    simpa [hβ] using ht β
  have hdisj : Disjoint H U :=
    Set.disjoint_left.2 fun t ht hu => by linarith [(hMemIco t ht).2, hu.2]
  set V := S.Z.G.sub2 H ⊓ Sub.comapEnd (S.Z.ν β ^ (q * h)) ⊥
  have hVLePow : V ≤ Sub.comapEnd (g ^ h) ⊥ := by rw [hg, ← pow_mul]; exact inf_le_right
  have hVLeSub : V ≤ S.Z.G.sub2 H := inf_le_left
  have hSubMapLe : (S.Z.G.sub2 U).mapEnd g ≤ S.Z.G.sub2 U := by
    have := nu_scaled_pow_map_sub_le S.Z.toGradedWittAction β 1 (H := U) (H' := U) fun t ht t' ht' => by
      refine ⟨fun β' hNonzero => ?_, ?_⟩
      · simp only [ht' β', hNonzero, ↓reduceIte, add_zero]
        exact ht.1 β' hNonzero
      · simp only [ht' β, ↓reduceIte, Nat.cast_one]
        linarith [ht.2]
    rwa [pow_one] at this
  have hMapEndLe : (S.Z.G.sub2 (H ∪ U)).mapEnd g ≤ S.Z.G.sub2 (H ∪ U) := by
    have := nu_scaled_pow_map_sub_le S.Z.toGradedWittAction β 1 (H := H ∪ U) (H' := H ∪ U) fun t ht t' ht' => by
      have other : ∀ β' ≠ β, scaledCoord2 p t' β' = scaledCoord2 p t β' := fun β' hNonzero => by
        simp only [ht' β', hNonzero, ↓reduceIte, add_zero]
      have top : scaledCoord2 p t' β = scaledCoord2 p t β + 1 := by
        simp only [ht' β, ↓reduceIte, Nat.cast_one]
      rcases ht with ht | ht
      · by_cases hlt : scaledCoord2 p t' β < 2 * P.Δ + 3
        · refine Or.inl fun β' => ?_
          rcases eq_or_ne β' β with rfl | hNonzero
          · simp only [hβ, ↓reduceIte, sub_zero]
            exact ⟨by linarith [(hMemIco t ht).1], hlt⟩
          · rw [other β' hNonzero]
            exact ht β'
        · exact Or.inr ⟨fun β' hNonzero => (other β' hNonzero).symm ▸ ht β', not_lt.1 hlt⟩
      · exact Or.inr ⟨fun β' hNonzero => (other β' hNonzero).symm ▸ ht.1 β' hNonzero, by linarith [ht.2]⟩
    rwa [pow_one] at this
  have step₁ : size2 V = size2 ((V.mapEnd F).mapEnd (S.Z.G.prob H)) :=
    dim_projected_aeval_eq hdisj hSubMapLe hMapEndLe hfProp hVLeSub hVLePow
  set a' := P.A - P.Δ - 9 with ha'
  set a₀ := P.A - P.Δ - h - 6 with ha₀
  set subY := S.X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 a'
  set Ξ := S.X.Ξ β (a₀ + a')
  set E := P.boundedStrip ∩ {ω : logT (CoordIndex dep) | a₀ ≤ (ω β).1}
  set shiftedBox := P.boundedStrip ∩ {ω : logT (CoordIndex dep) | ∀ β', P.y ω β' - (if β' ∈ I then (h : ℝ) else 0) ∈
    Set.Icc P.Δ (2 * P.Δ + 6)}
  set T := {ω : logT (CoordIndex dep) | ∃ β', P.R ≤ (ω β').2} with hT
  have hStripMeas : MeasurableSet (P.boundedStrip : Set (logT (CoordIndex dep))) := P.measurableSet_truncated_strip
  have hAdmissibleMeas : MeasurableSet (P.admissibleRegion : Set (logT (CoordIndex dep))) := P.measurableSet_lower_region
  have hSumStripMeas : MeasurableSet (P.sumStrip : Set (logT (CoordIndex dep))) := P.measurableSet_sum_strip
  have hLowerMeas : MeasurableSet {ω : logT (CoordIndex dep) | a₀ ≤ (ω β).1} :=
    measurableSet_le measurable_const (by fun_prop)
  have hEMeas : MeasurableSet E := hStripMeas.inter hLowerMeas
  have my := P.measurable_y (B := CoordIndex dep)
  have hyMeas : ∀ β', Measurable fun ω : logT (CoordIndex dep) => P.y ω β' :=
    fun β' => (measurable_pi_apply β').comp my
  have hShiftedBoxMeas : MeasurableSet shiftedBox :=
    hStripMeas.inter (measurable_set_finite_forall fun β' => (hyMeas β').sub_const _ measurableSet_Icc)
  have hShiftBallMeas : ∀ τ : CoordIndex dep → ℝ,
      MeasurableSet (P.boundedStrip ∩ {ω : logT (CoordIndex dep) | ∀ β', |P.y ω β' - τ β'| ≤ 3}) :=
    fun τ => hStripMeas.inter (measurable_set_finite_forall fun β' =>
      measurableSet_le (continuous_abs.measurable.comp ((hyMeas β').sub_const _)) measurable_const)
  have hTMeas : MeasurableSet T := by
    rw [hT, Set.ofPred_exists]
    exact MeasurableSet.iUnion fun β' => measurableSet_le measurable_const (by fun_prop)
  have hStripSubset : P.boundedStrip ⊆ (P.admissibleRegion : Set (logT (CoordIndex dep))) := fun ω hω β' => ⟨(hω.1 β').1, (hω.2 β').1⟩
  have hCellELeM : S.X.C.cell E ≤ S.X.M P :=
    S.X.C.cell_mono_ae hEMeas hAdmissibleMeas (LE.le.eventuallySubset (Set.inter_subset_left.trans hStripSubset))
  set W := V.mapEnd F
  set liftXi := S.Z.L.lift Ξ
  have hWY : W ≤ S.Z.L.lift subY := by
    refine (Sub.map_end_mono _ hVLeSub).trans (S.Z.G.endoMap_sub_le_sup fun t ht => hf t a' ?_)
    linarith [(hMemIco t ht).2]
  have hWLeLiftE : W ≤ S.Z.L.lift (S.X.C.cell E) := by
    refine map_aeval_le_of_map_pow_le f hVLePow fun i hi => ?_
    refine (Sub.map_end_mono _ hVLeSub).trans ((nu_scaled_pow_map_sub_le S.Z.toGradedWittAction β i
      (H' := {t' | ∃ t ∈ H, ∀ β',
        scaledCoord2 p t' β' = scaledCoord2 p t β' + if β' = β then (i : ℝ) else 0})
      fun t ht t' ht' => ⟨t, ht, ht'⟩).trans (S.Z.G.scheme_sub_le_sum_pair fun t' ht' => ?_))
    obtain ⟨t, ht, ht'⟩ := ht'
    refine (S.Z.L.le_lift t').trans (S.Z.L.mono (S.X.C.cell_mono_ae (hShiftBallMeas _) hEMeas
      (LE.le.eventuallySubset fun ω hω => ⟨hω.1, ?_⟩)))
    have h₁ := (abs_le.1 (hω.2 β)).2
    simp only [ht' β, ↓reduceIte, Orthogonal2.y] at h₁
    have h₂ := (hMemIco t ht).2
    have h₃ : (i : ℝ) ≤ h := by exact_mod_cast hi
    change a₀ ≤ (ω β).1
    linarith
  have hKernelLe : S.X.baseKernel P ≤ S.X.C.cell P.sumStripᶜ ⊔ S.X.C.cell T := by
    rw [← S.X.C.cellUnion _ _ hSumStripMeas.compl hTMeas]
    refine S.X.C.cell_mono_ae (hAdmissibleMeas.diff hStripMeas) (hSumStripMeas.compl.union hTMeas)
      (LE.le.eventuallySubset fun ω hω => ?_)
    by_contra hEq15
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, hT, Set.mem_ofPred_eq, not_exists,
      not_le] at hEq15
    exact hω.2 ⟨hEq15.1, fun β' => ⟨(hω.1 β').2, hEq15.2 β'⟩⟩
  have keep : subY = subY ⊓ S.X.C.cell P.sumStrip ⊔ subY ⊓ S.X.C.cell P.sumStripᶜ :=
    S.X.shifted_step_split_sum_cell β a' {v | ∀ β', P.A ≤ v β' ∧ v β' < P.A + P.Δ} (measurable_set_finite_forall fun β' =>
      (measurableSet_le measurable_const (measurable_pi_apply β')).inter
        (measurableSet_lt (measurable_pi_apply β') measurable_const))
  set Q := S.X.C.cell E ⊓ (subY ⊓ S.X.M P ⊔ S.X.baseKernel P)
  have hQLeM : Q ≤ S.X.M P := inf_le_left.trans hCellELeM
  have hDimQLe : size2 Q ≤ size2 (S.X.C.cell E ⊓ subY) + size2 (S.X.C.cell T) :=
    val_inf_le_of_complement_split (S.X.C.cell_isCompl hSumStripMeas) keep
      (S.X.C.cell_mono_ae hEMeas hSumStripMeas (LE.le.eventuallySubset fun ω hω => hω.1.1))
      (by rw [sup_assoc]; exact sup_le_sup inf_le_left hKernelLe)
  have hDimCellTEq : size2 (S.X.C.cell T) = (coordinateFamily (coordLevel dep) (σ ^ 2)).real T := by
    rw [← FiniteRankModel.val_eq_dim, S.X.C.valCell T hTMeas, S.X.law]
  have hCellInfLe : S.X.C.cell E ⊓ subY ≤ Q ⊓ Ξ :=
    le_inf (le_inf inf_le_left (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans hCellELeM))))
      ((inf_le_inf_right _
        (S.X.C.cell_mono_ae hEMeas hLowerMeas (LE.le.eventuallySubset Set.inter_subset_right))).trans
          (S.X.inf_le β a₀ a'))
  have hDimDiffLe : size2 W - size2 (W ⊓ liftXi) ≤ (coordinateFamily (coordLevel dep) (σ ^ 2)).real T + 1 / (4 * σ) := by
    have hWLeLiftQ : W ≤ S.Z.L.lift Q := by
      have h₁ := le_inf hWLeLiftE hWY
      rwa [← S.Z.L.liftEq subY, ← S.Z.L.lift_inf _ _ le_sup_right] at h₁
    have m₁ := dim_sup_add_dim_inf W liftXi
    have m₂ := dim_sup_add_dim_inf (S.Z.L.lift Q) liftXi
    have m₃ := dim_mono (sup_le_sup_right hWLeLiftQ liftXi)
    have m₄ := dim_mono (le_inf (S.Z.L.mono inf_le_left) (S.Z.L.mono inf_le_right) :
      S.Z.L.lift (Q ⊓ Ξ) ≤ S.Z.L.lift Q ⊓ liftXi)
    have hLen := (len p (CoordIndex dep) (coordLevel dep) S.Ω S.Z.N (σ ^ 2) (1 / (4 * σ)) 3 S.X.toGeometricPoint2 P S.Z.G
      (scaledCoord2 p) S.Z.L Q (Q ⊓ Ξ) hQLeM).2 inf_le_left
    have hStepBound := dim_mono hCellInfLe
    linarith
  have hDimInfLe : size2 (liftXi ⊓ S.Z.G.sub2 H) ≤
      Real.exp (-(a - 1) ^ 2 / 4) * (coordinateFamily (coordLevel dep) (σ ^ 2)).real shiftedBox + 1 / (4 * σ) := by
    have hSubHLeLift : S.Z.G.sub2 H ≤ S.Z.L.lift (S.X.C.cell shiftedBox) := by
      refine S.Z.G.scheme_sub_le_sum_pair fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono (S.X.C.cell_mono_ae
        (hShiftBallMeas _) hShiftedBoxMeas (LE.le.eventuallySubset fun ω hω => ⟨hω.1, fun β' => ?_⟩)))
      have h₁ := abs_le.1 (hω.2 β')
      have h₂ := ht β'
      exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩
    have hKernelLeCompl : S.X.baseKernel P ≤ S.X.C.cell shiftedBoxᶜ :=
      S.X.C.cell_mono_ae (hAdmissibleMeas.diff hStripMeas) hShiftedBoxMeas.compl (LE.le.eventuallySubset fun ω hω hEq15 => hω.2 hEq15.1)
    set S₂ := S.X.C.cell shiftedBox ⊓ (Ξ ⊓ S.X.M P ⊔ S.X.baseKernel P) with hS₂
    have h₁ : liftXi ⊓ S.Z.G.sub2 H ≤ S.Z.L.lift S₂ := by
      rw [hS₂, S.Z.L.lift_inf _ _ le_sup_right, S.Z.L.liftEq]
      exact le_inf (inf_le_right.trans hSubHLeLift) inf_le_left
    have h₂ := (Set.mem_Icc.1 (S.Z.L.length S₂)).2
    have h₃ : size2 S₂ ≤ size2 (S.X.C.cell shiftedBox ⊓ Ξ) + size2 (⊥ : S.Ω.Sub Unit) :=
      val_inf_le_of_complement_split (S.X.C.cell_isCompl hShiftedBoxMeas) (S.X.eval_pairing_cancels β _ shiftedBox hShiftedBoxMeas) le_rfl
        (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
          (hKernelLeCompl.trans (le_sup_right.trans le_sup_left)))
    rw [dim_bot, add_zero] at h₃
    have h₄ := S.X.tail β shiftedBox (a₀ + a') ((a - 1) * σ) hShiftedBoxMeas (mul_nonneg (by linarith) hσ.le)
      fun ω hω => by
      obtain ⟨hStrip, hy⟩ := hω
      have hyBeta := hy β
      simp only [hβ, ↓reduceIte, sub_zero, Orthogonal2.y, Set.mem_Icc] at hyBeta
      have hStripBeta := (hStrip.1 β).2
      simp only [lowerUnit] at hStripBeta
      have hLevelEq : (coordLevel dep β : ℝ) = β.1.2 := rfl
      rw [hLevelEq]
      have hJNonneg : (0 : ℝ) ≤ β.1.2 := Nat.cast_nonneg _
      have hJ1 : (0 : ℝ) < β.1.2 + 1 := by linarith
      suffices (β.1.2 * (ω β).1 + (ω β).2) / (β.1.2 + 1) ≤ a₀ + a' - (a - 1) * σ - (ω β).1 by
        linarith
      rw [div_le_iff₀ hJ1]
      have hQ : 0 ≤ 2 * P.Δ + h + 15 + (a - 1) * σ := by
        linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) hσ.le]
      have p₁ : 0 ≤ (n - (β.1.2 + 1)) * (2 * P.Δ + h + 15 + (a - 1) * σ) :=
        mul_nonneg (by linarith) hQ
      have p₂ : 0 ≤ (n - 1) * (σ - 2 * P.Δ - h - 15) := mul_nonneg (by linarith) (by linarith)
      have p₃ : 0 ≤ (2 * β.1.2 + 1) * (n * a * σ - (ω β).1) :=
        mul_nonneg (by linarith) (by linarith)
      have lin : (ω β).2 ≤ σ - 2 * P.Δ - h - 15 := by linarith
      rw [ha₀, ha', hA]
      linear_combination p₁ + p₂ + p₃ + lin
    rw [S.X.law] at h₄
    have hExpEq : -((a - 1) * σ) ^ 2 / (4 * σ ^ 2) = -(a - 1) ^ 2 / 4 := by
      have := hσ.ne'
      field_simp
    rw [hExpEq] at h₄
    have h₅ := dim_mono h₁
    have h₆ := dim_nonneg (S₂ ⊓ S.X.baseKernel P)
    have h₇ := dim_mono (inf_le_left : S₂ ⊓ S.X.M P ≤ S₂)
    have h₈ := dim_mono (inf_comm (S.X.C.cell shiftedBox) Ξ ▸ le_rfl : S.X.C.cell shiftedBox ⊓ Ξ ≤ S.X.C.cell shiftedBox ⊓ Ξ)
    linarith
  have hη : 1 / (4 * σ) + 1 / (4 * σ) = 1 / (2 * σ) := by
    have := hσ.ne'
    field_simp
    ring
  have e₁ := dim_eq_endo_add_ker (S.Z.G.prob H) W
  have e₂ := dim_eq_endo_add_ker (S.Z.G.prob H) (W ⊓ liftXi)
  have e₃ := dim_mono (inf_le_inf_right (Sub.comapEnd (S.Z.G.prob H) ⊥) (inf_le_left : W ⊓ liftXi ≤ W))
  have e₄ : (W ⊓ liftXi).mapEnd (S.Z.G.prob H) ≤ liftXi ⊓ S.Z.G.sub2 H :=
    le_inf ((Sub.map_end_mono _ inf_le_right).trans
      (map_base_change_le (S.Z.L.blockOfSubmodules _ (S.X.eval_pairing_cancels β _)) H)) (Sub.map_end_mono _ le_top)
  have e₅ := dim_mono e₄
  have e₆ := dim_nonneg (W ⊓ liftXi ⊓ Sub.comapEnd (S.Z.G.prob H) ⊥)
  rw [step₁]
  linarith

end ArithmeticCore.PrimeBounds
