/- Reading edition
Combines an atlas inequality with geometric and local estimates to bound heights outside a
proper closed subset for a finite set of extension degrees.
-/

module
public import P.Arithmetic.M.MaximizingAtlasChartExistence
public import P.Arithmetic.U.UniformAtlasWeilFunctionError
public import P.Arithmetic.C.CommonExceptionalClosedSubset
public import P.Arithmetic.C.CanonicalDivisorFromCoordinateWedge
public import P.Arithmetic.S.SectionLowerBoundForLocalEquationSums
public import P.Arithmetic.T.TruncatedLocalHeightErrorTransfer

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasMainInequalityReduction
open NumberField Module TopologicalSpace ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 Variety2

private theorem algOfSize_mono32 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem exists_common_nat_bound {ι : Type} [Fintype ι] (b : ι → ℕ) (n : ℕ) : ∃ g, n ≤ g ∧ ∀ i, b i ≤ g :=
  ⟨n + Finset.univ.sup b, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (by omega)⟩

private theorem log_bound_le_of_dvd (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

private theorem isUnitAt_of_isEquationOn_not_mem_support {k : Type} [Field k] {V : Variety2 k} {D : V.Divisor2} {U : V.X.affineOpens}
    {f : V.K} (hf : D.IsEquationOn2 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.support2) : IsUnitAt2 x f := by
  have hu : IsUnitAt2 x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.eqn_ne_zero x)] at h

private theorem finite_support_neg_log_unit_values (hL : ProductFormulaProperties) {k : Type} [Field k] {V : Variety2 k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, IsUnitAt2 P.pt (f i))
    (c : IndexSet F → Fin (q + 1)) : (fun w : IndexSet F => -Real.log (w.norm (P.value2 (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i => ((hL F).2.2.1 _ ((P.value_ne_zero_iff_isUnitAt).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ => hw ?_⟩
  simp [h₁]

theorem finite_bddAbove (hL : ProductFormulaProperties) (hAtlasExists : FiniteAtlasExistence) (hBigDivisor : BigDivisorIsBigBy) (hTraceSelection : DualBasisAndAlgebraicRelations)
    (hKaehlerRank : KaehlerRankEqDim) (hDetPairing : DetPairingExists) (hAdjoinBounded : AdjoinBoundedValues) (hWeilBound : LocalWeilEquationBound)
    (hGenericClosed : GenericProperClosedFacts) {G₀ : ℕ → ℕ} (hAtlasBound2 : AtlasCoordinateBound G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (hAB : AtlasHeightInequality e err) (k : Type) [Field k] [NumberField k] (V : Variety2 k) (K A : V.Divisor2) (p : ℕ)
    (D : Fin p → V.Divisor2) (hK : K.IsCanonical2) (hA : A.IsBig2) (hD : ∀ i, (D i).IsNormalCrossings2) (ε : ℝ)
    (hε : 0 < ε) : ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (lK2 hLocPair8 : V.LocalHeight2) (onePlusLogAbsDiscriminant : Fin p → V.LocalHeight2), K.IsWeilFunction2 lK2 → A.IsWeilFunction2 hLocPair8 →
        (∀ i, (D i).IsWeilFunction2 (onePlusLogAbsDiscriminant i)) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
          (P : V.RationalPoint2 F), P.pt ∉ Z → e g (finrank ℚ F) ∈ E → ∀ (T : Finset (IndexSet F)) (j : T → Fin p),
            lK2.height2 P + (∑ w : T, (onePlusLogAbsDiscriminant (j w) F P w - w.1.logNorm2)) / finrank k F ≤
              err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * hLocPair8.height2 P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := hBigDivisor k V A hA
  let familyMap : Option (Option (Fin p)) → V.Divisor2 := fun o => o.elim K fun o' => o'.elim A D
  obtain ⟨q, s, 𝒜, hAtlasSpec, heq⟩ := hAtlasExists k V (Option (Option (Fin p))) familyMap
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := exists_smul_wedge_of_canonical hKaehlerRank hTraceSelection hDetPairing K hK 𝒜.τ 𝒜.independent
  choose sz hAtomCount2 using (hTraceSelection k V 𝒜.τ 𝒜.independent).1
  obtain ⟨g, hg₀, hgb⟩ := exists_common_nat_bound
    (Sum.elim (fun x : Fin (q + 1) × Fin s => sz (𝒜.t x.1 x.2))
      (Sum.elim (fun x : Option (Option (Fin p)) × Fin (q + 1) => sz (f x.1 x.2)) fun l : Fin (V.dim + 1) =>
        sz (σ l))) (q + s + m + sz φ + ⌈1 / ε⌉₊)
  have hAtlasGood : 𝒜.Size2 g := ⟨by omega, fun i j => algOfSize_mono32 (hgb (.inl (i, j))) (hAtomCount2 _)⟩
  have hPhiAlg : AlgOfSize2 g 𝒜.τ φ := algOfSize_mono32 (by omega) (hAtomCount2 φ)
  have hFAlg : ∀ o i, AlgOfSize2 g 𝒜.τ (f o i) := fun o i => algOfSize_mono32 (hgb (.inr (.inl (o, i)))) (hAtomCount2 _)
  have hSigmaAlg : ∀ l, AlgOfSize2 g 𝒜.τ (σ l) := fun l => algOfSize_mono32 (hgb (.inr (.inr l))) (hAtomCount2 _)
  have hMLeG : m ≤ g := by omega
  have hInvLeEps : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  refine ⟨g, fun E => ?_⟩
  obtain ⟨Z, fibreInterpInt, hZNonneg⟩ := exists_equivalent_closed_lattice hGenericClosed 𝒜 hAtlasSpec (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) familyMap
  refine ⟨Z, fibreInterpInt, fun lK2 hLocPair8 onePlusLogAbsDiscriminant hLMem hlAux hLD => ?_⟩
  let N : ℕ+ := factorialPNat (G₀ g)
  obtain ⟨boundK, hBoundK⟩ := uniform_atlas_weil_function_error hL hWeilBound 𝒜 K lK2 (f none) hLMem (hf none) N
  obtain ⟨boundA, hBoundA⟩ := uniform_atlas_weil_function_error hL hWeilBound 𝒜 A hLocPair8 (f (some none)) hlAux (hf (some none)) N
  choose errDenom hErrBound14 using fun i => uniform_atlas_weil_function_error hL hWeilBound 𝒜 (D i) (onePlusLogAbsDiscriminant i) (f (some (some i))) (hLD i)
    (hf (some (some i))) N
  obtain ⟨N'', hNSpec⟩ := local_equation_sum_lower_bound hL hAdjoinBounded 𝒜 A (f (some none)) (hf (some none)) m (σ 0) (hσ.2.2.1 0) N
  let commonDenom : ℕ+ := boundK * boundA * ∏ i, errDenom i
  have hKDvd : boundK ∣ commonDenom := dvd_mul_of_dvd_left (dvd_mul_right boundK boundA) _
  have hADvd : boundA ∣ commonDenom := dvd_mul_of_dvd_left (dvd_mul_left boundA boundK) _
  have hFactorDvd : ∀ i, errDenom i ∣ commonDenom := fun i => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (commonDenom : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P hPGood hE T j => ?_⟩
  obtain ⟨center, hunit, hsupp, hCenterSpec⟩ := hZNonneg F P hPGood
  have hNormBound18 := (hAtlasBound2 g k V q s 𝒜 hAtlasGood F P center).resolve_left
    (hCenterSpec _ (Finset.mem_insert_self _ _))
  choose c hc using fun w => exists_isMaximizingPair2 𝒜 P ⟨0, center 0⟩ w
  have hNormBound : ∀ (w : IndexSet F) j, w.norm (P.value2 (𝒜.t (c w) j)) ≤ w.bound N := fun w => hNormBound18 w (c w) (hc w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f none) (f (some none)) m σ hAtlasGood hφ hPhiAlg
    (fun i => ⟨hf none i, hFAlg none i⟩) hσ hMLeG hSigmaAlg (fun i => ⟨hf (some none) i, hFAlg (some none) i⟩) F P center).resolve_left
    (hCenterSpec _ (Finset.mem_insert_of_mem hE))) c T (fun w => D (j w)) (fun w => f (some (some (j w))) (c w)) hc
    (fun w => ⟨hD (j w), hf (some (some (j w))) (c w), hFAlg _ _⟩)
  obtain ⟨localValK, hLocalValK⟩ : ∃ u : IndexSet F → ℝ, ∀ w (h : w ∈ T), u w = onePlusLogAbsDiscriminant (j ⟨w, h⟩) F P w :=
    ⟨fun w => if h : w ∈ T then onePlusLogAbsDiscriminant (j ⟨w, h⟩) F P w else 0, fun w h => by simp [h]⟩
  obtain ⟨localValA, hLocalValA⟩ : ∃ u : IndexSet F → ℝ, ∀ w (h : w ∈ T),
      u w = -Real.log (w.norm (P.value2 (f (some (some (j ⟨w, h⟩))) (c w)))) :=
    ⟨fun w => if h : w ∈ T then -Real.log (w.norm (P.value2 (f (some (some (j ⟨w, h⟩))) (c w)))) else 0,
      fun w h => by simp [h]⟩
  have hSumEq : ∑ w : T, (onePlusLogAbsDiscriminant (j w) F P w - w.1.logNorm2) = ∑ w ∈ T, (localValK w - w.logNorm2) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [hLocalValK w w.2]
  have hSumLogEq : ∑ w : T, (-Real.log (w.1.norm (P.value2 (f (some (some (j w))) (c w)))) - w.1.logNorm2) =
      ∑ w ∈ T, (localValA w - w.logNorm2) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [hLocalValA w w.2]
  have hKApprox : ∀ w : IndexSet F, |lK2 F P w - -Real.log (w.norm (P.value2 (f none (c w))))| ≤ Real.log (w.bound commonDenom) :=
    fun w => by
      rw [sub_neg_eq_add]
      exact (hBoundK F P w (c w) (hc w).1 (hsupp none) (hNormBound w)).trans (log_bound_le_of_dvd hL w hKDvd)
  have hAApprox : ∀ w : IndexSet F, |hLocPair8 F P w - -Real.log (w.norm (P.value2 (f (some none) (c w))))| ≤
      Real.log (w.bound commonDenom) := fun w => by
    rw [sub_neg_eq_add]
    exact (hBoundA F P w (c w) (hc w).1 (hsupp (some none)) (hNormBound w)).trans (log_bound_le_of_dvd hL w hADvd)
  have hLocalValLe : ∀ w ∈ T, localValK w ≤ localValA w + Real.log (w.bound commonDenom) := fun w hw => by
    rw [hLocalValK w hw, hLocalValA w hw]
    have h₁ := (le_abs_self _).trans
      (hErrBound14 (j ⟨w, hw⟩) F P w (c w) (hc w).1 (hsupp (some (some (j ⟨w, hw⟩)))) (hNormBound w))
    have h₂ := log_bound_le_of_dvd hL w (hFactorDvd (j ⟨w, hw⟩))
    linarith
  have hfK := finite_support_neg_log_unit_values hL P (f none)
    (fun i => isUnitAt_of_isEquationOn_not_mem_support (hf none i) (center i) (hsupp none)) c
  have hAuxBound := hNSpec F P c (fun w => (hc w).1) (hsupp (some none)) (hunit _ (Finset.mem_singleton_self _)) hNormBound
  have hest := truncated_height_sum_le hL commonDenom N'' (fun w => lK2 F P w) (fun w => hLocPair8 F P w)
    (fun w => -Real.log (w.norm (P.value2 (f none (c w)))))
    (fun w => -Real.log (w.norm (P.value2 (f (some none) (c w))))) localValK localValA T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 hInvLeEps hfK hAuxBound.1 hKApprox hAApprox hLocalValLe
    (by rw [← hSumLogEq]; exact hineq) hAuxBound.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hFinrankMul : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [hSumEq] at ⊢
  unfold LocalHeight2.height2
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [hFinrankMul] at hest
  linarith [hest]

end ArithmeticCore.Complete2.AtlasMainInequalityReduction
