/- Reading edition
Transfers chains and hyperbolicity through injective coordinate embeddings and preserves
boundary avoidance under rescaling and removal of identically vanishing coordinates.
-/

import P.Hyperbolicity.C.CoordinateRestrictionOfProjectiveVariety

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2

namespace CoordinateRestriction

theorem chain_coordinate_embedding {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' : Set (ComplexVec m)} {S : Set (ComplexVec M)} (hS : ∀ y ∈ S', patchState ι y ∈ S) {L : ℝ}
    {p q : ComplexVec m} (h : ImportedChain S' L p q) :
    ImportedChain S L (patchState ι p) (patchState ι q) := by
  induction h with
  | refl p c hc =>
    rw [patchState_smul hι]
    exact ImportedChain.refl _ c hc
  | step L p X a c hX hSubset52 ha hc _ ih =>
    rw [patchState_smul hι]
    refine ImportedChain.step L (patchState ι p) (fun z => patchState ι (X z)) a c ?_
      (fun z hz => hS _ (hSubset52 z hz)) ha hc ih
    refine differentiableOn_pi.2 fun i => ?_
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      simp only [patchState_apply_embedding hι]
      exact differentiableOn_pi.1 hX j
    · simp only [patchState_apply_of_not_mem _ hi]
      exact differentiableOn_const 0

theorem hyperbolic_modulo_of_embedding {m M : ℕ} {ι : Fin m → Fin M} (hι : Function.Injective ι)
    {S' Δ' : Set (ComplexVec m)} {S Δ : Set (ComplexVec M)} (hS : ∀ y ∈ S', patchState ι y ∈ S)
    (hΔ : ∀ y ∈ S', patchState ι y ∈ Δ → y ∈ Δ') (h : importedHyperbolicModulo S Δ) :
    importedHyperbolicModulo S' Δ' := by
  intro p hp q hq hch
  rcases h _ (hS p hp) _ (hS q hq)
      (fun ε hε => (hch ε hε).imp fun L hL => ⟨hL.1, chain_coordinate_embedding hι hS hL.2⟩) with
    ⟨c, hc⟩ | ⟨hRootAux14, hDeltaNe7⟩
  · exact Or.inl ⟨c, patchState_injective hι (hc.trans (patchState_smul hι c p).symm)⟩
  · exact Or.inr ⟨hΔ p hp hRootAux14, hΔ q hq hDeltaNe7⟩

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem model_point_smul {Y : ImportedModel k K} {y : Fin (Y.M + 1) → L} (hy : ImportedLogarithmicSpecialAck.IsPointOf2 Y y)
    {a : L} (ha : a ≠ 0) : ImportedLogarithmicSpecialAck.IsPointOf2 Y (a • y) := by
  refine ⟨smul_ne_zero ha hy.1, fun G e hG hGAtX => ?_⟩
  rw [InfiniteProjectiveSets.aeval_smul_of_is_homogeneous12 hG, hy.2 G e hG hGAtX, mul_zero]

theorem off_boundary_smul {m s d : ℕ} {g : Fin s → MvPolynomial (Fin (m + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) {y : Fin (m + 1) → L} {O : ValuationSubring L}
    (h : OffBoundary2 g d y O)
    {a : L} (ha : a ≠ 0) : OffBoundary2 g d (a • y) O := by
  intro b hb hCoord14
  have hb' : y b ≠ 0 := fun h0 => hb (by simp [h0])
  obtain ⟨l, hl⟩ := h b hb' fun i => by
    have := hCoord14 i
    simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ha] using this
  refine ⟨l, ?_⟩
  rwa [InfiniteProjectiveSets.aeval_smul_of_is_homogeneous12 (hg l), Pi.smul_apply, smul_eq_mul, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero d ha)]

theorem off_boundary_restrict_coordinates {F : Type} [Field F] [Algebra k F] (V : ImportedProjVariety F) {m s d : ℕ}
    {ι : Fin (m + 1) → Fin (V.M + 1)} (hι : Function.Injective ι)
    (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
    (g : Fin s → MvPolynomial (Fin (V.M + 1)) k) {x : Fin (V.M + 1) → F} (hx : V.IsPoint2 x)
    {O : ValuationSubring F} (h : OffBoundary2 g d x O) :
    OffBoundary2 (fun l => restrictPoly ι (map (algebraMap k F) (g l))) d (x ∘ ι) O := by
  intro b hb hCoord14
  obtain ⟨l, hl⟩ := h (ι b) hb fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact hCoord14 j
    · rw [point_coord_eq_zero_of_not_mem V hS hx hi, zero_div]
      exact zero_mem O
  refine ⟨l, ?_⟩
  rwa [aeval_restrictPoly hι, patchState_comp_point V hS hι hx, aeval_map_algebraMap]

end CoordinateRestriction

open CoordinateRestriction in
theorem coordinate_restriction_finiteness : RightConclusionStep := by
  intro hLocV hC hMLe7 k _ _ _ N s d G H g hk hGH hg hLimitAux2 F _ _ _ T
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, hQSpec, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep P = 0) ↔ P ∈ V.ideal) := by
    intro P e hP
    have h := (hQ P e hP).1
    rwa [ProjectivePointFiniteness2.rename_cast_self] at h
  have hImageLe2 : ∀ x ∈ Q, V.IsPoint2 x.rep := fun x hx =>
    isPoint_of_homogeneous_vanishing V x.rep_nonzero fun P e hP hMem2 => (key P e hP).2 hMem2 x hx
  obtain ⟨m, ι, hι, hS⟩ : ∃ (m : ℕ) (ι : Fin (m + 1) → Fin (V.M + 1)),
      Function.Injective ι ∧ ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι := by
    classical
    obtain ⟨b, hb⟩ := V.relevant
    set S := Finset.univ.filter fun i : Fin (V.M + 1) => X i ∉ V.ideal
    obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 ⟨b, by simp [S, hb]⟩)
    refine ⟨m, S.orderEmbOfFin hm, (S.orderEmbOfFin hm).injective, fun i => ?_⟩
    rw [Finset.range_orderEmbOfFin]
    simp [S]
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have hMapMem2 : ∀ f ∈ G, map (algebraMap k F) f ∈ V.ideal := by
    intro f hf
    obtain ⟨e, he⟩ := hGH f (Or.inl hf)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 f hf
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, hEvalNeZero10⟩ := (hQP hx₀).2.1
  obtain ⟨e, he⟩ := hGH h (Or.inr hH)
  have hRegularH : map (algebraMap k F) h ∉ V.ideal := fun hm => hEvalNeZero10 (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  obtain ⟨l₀, hl₀⟩ : ∃ l, map (algebraMap k F) (g l) ∉ V.ideal := by
    obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact x₀.rep_nonzero (funext hcon)
    obtain ⟨l, hl⟩ := (hQP hx₀).2.2 ⊤ (fun c _ => ValuationSubring.mem_top c) b hb
      fun i => ValuationSubring.mem_top _
    refine ⟨l, fun hm => ?_⟩
    have h0 : aeval x₀.rep (g l) = 0 := by
      rw [← aeval_map_algebraMap F]
      exact (key _ d ((hg l).map _)).2 hm x₀ hx₀
    rw [h0, zero_div, map_zero] at hl
    simp at hl
  let Y := transportModel V hS
  let g' : Fin s → MvPolynomial (Fin (m + 1)) F := fun l =>
    restrictPoly ι (map (algebraMap k F) (g l))
  let G' : MvPolynomial (Fin (m + 1)) F := restrictPoly ι (map (algebraMap k F) h)
  have hg' : ∀ l, (g' l).IsHomogeneous d := fun l => isHomogeneous_restrictPoly hι ((hg l).map _)
  have hHomog3 : G'.IsHomogeneous e := isHomogeneous_restrictPoly hι (he.map _)
  have hgZero : ∃ l, aeval Y.x (g' l) ≠ 0 :=
    ⟨l₀, fun h0 =>
      hl₀ ((aeval_restrictPoly_eq_zero_iff V hS hι ((hg l₀).map _)).1 h0)⟩
  have hGPrimeNonneg : aeval Y.x G' ≠ 0 := fun h0 =>
    hRegularH ((aeval_restrictPoly_eq_zero_iff V hS hι (he.map _)).1 h0)
  have hCongr3 : importedHyperbolicModulo
      {y : ComplexVec (Y.M + 1) | ImportedLogarithmicSpecialAck.IsPointOf2 Y y ∧ ∃ l, aeval y (g' l) ≠ 0}
      {y | aeval y G' = 0} := by
    refine hyperbolic_modulo_of_embedding hι ?_ ?_ hLimitAux2
    · rintro y ⟨hy, l, hl⟩
      have hP := isPoint_patchState V hS hι hy
      refine ⟨hP.1, fun f hf => ?_, l, ?_⟩
      · have := hP.2 _ (hMapMem2 f hf)
        rwa [aeval_map_algebraMap] at this
      · rwa [aeval_restrictPoly hι, aeval_map_algebraMap] at hl
    · rintro y - hΔ
      change aeval y G' = 0
      rw [aeval_restrictPoly hι, aeval_map_algebraMap]
      exact hΔ h hH
  have hG4 := hMLe7 F V.functionField2 Y n s d e g' G' hn hQSpec hg' hgZero hHomog3 hGPrimeNonneg hCongr3
  have hF : (⊤ : IntermediateField ℚ F).FG :=
    ArithmeticFiniteness.fg_top_of_finiteDimensional k F hk
  obtain ⟨G'', e'', hGDoublePrime, hDoublePrimeSpec, hfin⟩ := hLocV F V.functionField2 Y n s d g' hn hF hg' hgZero hG4
  have hFinite := hfin F T (IntermediateField.fg_top F F)
  classical
  let π : Projectivization F (Fin (V.M + 1) → F) → Projectivization F (Fin (m + 1) → F) :=
    fun x => if hx : x.rep ∘ ι = 0 then
      Projectivization.mk F (fun _ => 1) fun h1 => one_ne_zero (congrFun h1 0)
    else Projectivization.mk F (x.rep ∘ ι) hx
  have hFiniteAux : {x ∈ Q | aeval (x.rep ∘ ι) G'' ≠ 0}.Finite := by
    refine Set.Finite.of_injOn (f := π) ?_ ?_ hFinite
    · rintro x ⟨hx, hx0⟩
      have hxp := isPointOf_transportModel_comp V hS hι (hImageLe2 x hx)
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (x.rep ∘ ι) hxp.1
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hxp.1 := by simp [π, hxp.1]
      rw [hπ]
      change _ ∧ _ ∧ _
      rw [← ha, Units.smul_def]
      refine ⟨model_point_smul hxp a.ne_zero, ?_, fun O hO => ?_⟩
      · rw [InfiniteProjectiveSets.aeval_smul_of_is_homogeneous12 hGDoublePrime]
        exact mul_ne_zero (pow_ne_zero _ a.ne_zero) hx0
      · exact off_boundary_smul hg'
          (off_boundary_restrict_coordinates V hι hS g (hImageLe2 x hx) ((hQP hx).2.2 O hO)) a.ne_zero
    · rintro x ⟨hx, -⟩ x' ⟨hx', -⟩ hxx
      have hp := isPointOf_transportModel_comp V hS hι (hImageLe2 x hx)
      have hp' := isPointOf_transportModel_comp V hS hι (hImageLe2 x' hx')
      have hπ : π x = Projectivization.mk F (x.rep ∘ ι) hp.1 := by simp [π, hp.1]
      have hπ' : π x' = Projectivization.mk F (x'.rep ∘ ι) hp'.1 := by simp [π, hp'.1]
      rw [hπ, hπ'] at hxx
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ hp.1 hp'.1).1 hxx
      rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x']
      refine (Projectivization.mk_eq_mk_iff F _ _ x.rep_nonzero x'.rep_nonzero).2 ⟨a, ?_⟩
      calc a • x'.rep = a • patchState ι (x'.rep ∘ ι) := by
            rw [patchState_comp_point V hS hι (hImageLe2 x' hx')]
        _ = patchState ι (a • (x'.rep ∘ ι)) := by
            rw [Units.smul_def, Units.smul_def, patchState_smul hι]
        _ = patchState ι (x.rep ∘ ι) := by rw [ha]
        _ = x.rep := patchState_comp_point V hS hι (hImageLe2 x hx)
  have hInfiniteZeros : {x ∈ Q | aeval x.rep (rename ι G'') = 0}.Infinite := by
    intro hfz
    refine (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2 ((hfz.union hFiniteAux).subset fun x hx => ?_)
    by_cases h0 : aeval (x.rep ∘ ι) G'' = 0
    · exact Or.inl ⟨hx, by rwa [aeval_rename]⟩
    · exact Or.inr ⟨hx, h0⟩
  have imported_bound_spec := (hQ (rename ι G'') e'' hGDoublePrime.rename_isHomogeneous).2.1 hInfiniteZeros
  have hRename := (key _ e'' hGDoublePrime.rename_isHomogeneous).1 imported_bound_spec
  exact hDoublePrimeSpec ((aeval_transport_eq_zero_iff_rename_mem V hS hι hGDoublePrime).2 hRename)

end ArithmeticCore.Hyperbolic2.Log2
