/- Reading edition
Proves invariance of constrained expansions, kernel series, and rational row estimates
under linear transforms, establishes nonsingular submatrix extraction and ultraproduct
dot-product preservation, and assembles the compatibility reduction.
-/

module
public import P.Vojta.S.SharpDiscriminantHeightCompatibility
public import P.Roth.H.HeightUnderExtensionsAndAutomorphisms

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.AbcCriteria.Compatibility.CounterexampleExclusionReduction
open NumberField Module StatementData Filter Matrix Height

theorem ht_rat_cast {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) = ht q := by
  have thetaLevel : (fun k => algebraMap ℚ F (![q, 1] k)) = ![(q : F), 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (q : F) = mulHeight₁ q ^ finrank ℚ F := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← thetaLevel, ArithmeticCore.Roth2.Subspace2.mul_height_algebra_map2]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  simp only [ht, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow, finrank_self, Nat.cast_one, div_one]
  field_simp

theorem constrained_linear_combination_row_transform {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : HasConstrainedLinearCombination ℓ m Q) (E : τ → σ → F) {pointPairs : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, pointPairs a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : HasConstrainedLinearCombination pointPairs m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem local_representation_bounds_row_transform {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : LocalCoefficientRepresentationBounds N x ℓ f m) (E : τ → σ → F) {pointPairs : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, pointPairs a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    LocalCoefficientRepresentationBounds N x pointPairs f m' :=
  ⟨fun v => constrained_linear_combination_row_transform (h.1 v) E hℓ hm, fun w => constrained_linear_combination_row_transform (h.2 w) E hℓ hm⟩

theorem rational_row_valuation_bounds_reindex {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : RationalRowValuationBounds E Λ f m) (I : τ → σ) : RationalRowValuationBounds E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, hMapSpec7, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => hMapSpec7 (I a), fun φ a => hm φ (I a)⟩

theorem exists_nonsingular_row_minor_of_ker_eq_bot {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
    (hM : ∀ g, M *ᵥ g = 0 → g = 0) : ∃ I : Fin n → Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcols : LinearIndependent L M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hZeroTerm : M *ᵥ g = 0 := by
      rw [← hg]
      ext b
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    exact congrFun (hM g hZeroTerm)
  have hrank : M.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  obtain ⟨κ, a, ha, hSpan, hind⟩ := exists_linearIndependent' L M.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hind, hSpan, ← Matrix.rank_eq_finrank_span_row, hrank]
  let σ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hli : LinearIndependent L (M.submatrix (a ∘ σ) id).row := hind.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

theorem eq_zero_of_mul_vec_eq_zero_of_det_minor_ne {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

theorem eq_zero_of_mul_vec_eq_zero_of_indep_cols {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem val_sum_mul_eventually (values : Assumptions2.PlaceResidueProperties) {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (𝔸 : BoundedUltraproduct U J F) {σ : Type} [Fintype σ] (x y : σ → 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i (∑ b, x b * y b) = ∑ b, 𝔸.val i (x b) * 𝔸.val i (y b) := by
  have hs := ((values U J F 𝔸).2.2.2.2.2.1 σ Finset.univ fun b => x b * y b)
  have hm : ∀ᶠ i in U, ∀ b, 𝔸.val i (x b * y b) = 𝔸.val i (x b) * 𝔸.val i (y b) :=
    eventually_all.2 fun b => 𝔸.val_mul (x b) (y b)
  filter_upwards [hs, hm] with i hi hmi
  rw [hi.1]
  exact Finset.sum_congr rfl fun b _ => hmi b

end ArithmeticCore.V.AbcCriteria.Compatibility.CounterexampleExclusionReduction

namespace ArithmeticCore.V.AbcCriteria.Compatibility
open NumberField Module StatementData Filter Matrix CounterexampleExclusionReduction

set_option maxHeartbeats 1000000 in
theorem compatibility_reduction_of_packages : CounterexampleExclusionReduction := by
  classical
  intro ambient2 values points hAlgebraic2 expTower residue2 expansion free sum P 𝒰 d ε hε
  refine ⟨fun V => ?_⟩
  obtain ⟨valuationData6⟩ := ambient2 V.U V.J (fun _ => ℚ) V.tendsto
  let 𝒮 : ProductCompatibility := ⟨V.U, V.J, V.tendsto, valuationData6, fun _ => ∅, 0, by simp⟩
  obtain ⟨j, hj, halg⟩ := hAlgebraic2 V.U V.J V.F d valuationData6 V.𝔸 V.tendsto V.degree
  have hfg : (⊤ : IntermediateField ℚ P.K).FG :=
    ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact P.auxProof⟩
  obtain ⟨X, K₁, _, _, _, 𝒯, ι₀, ι₁, hκ, hι, hj₁, hD⟩ := expTower 𝒮 V.𝔸.L j P.K V.ι hfg halg
  obtain ⟨n, B, _, t, u, A, S, G₁, N₁, hli, hA, hS, hbound⟩ := residue2 P 𝒰 X.K K₁ X.s 𝒯 ι₀
  obtain ⟨Φ, G₂, N₂, hN₂, hΦ, hExp⟩ :=
    expansion X.K K₁ X.s 𝒯 (Finset.univ.image fun p : B × Fin n => u p.1 p.2)
  obtain ⟨C, hC⟩ := sum n N₂ Φ.card hN₂
  set η : ℝ := ε / (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) with hEtaDef2
  have hη : 0 < η := by positivity
  have hEightEq : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) = ε := by rw [hEtaDef2]; field_simp
  set ε' : ℝ := ε / (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) with hEpsDef3
  have hε' : 0 < ε' := by positivity
  have hEpsMul4 : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) = ε := by rw [hEpsDef3]; field_simp
  set M₀ : ℝ := 2 * ((d : ℝ) * |C| + d * N₁) / ε + 1 with hRewrite30
  have hMZeroNonneg : 0 ≤ M₀ := by positivity
  let E : Finset Nat.Primes := N₂.primeFactors.subtype Nat.Prime
  have hE : ∀ q : Nat.Primes, (q : ℕ) ∣ N₂ → q ∈ E := fun q hq =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨q.2, hq, hN₂.ne'⟩)
  have hMass : ∀ᶠ i in 𝒮.U, ∑ q ∈ E, Real.log (q : ℕ) ≤ η * 𝒮.J i := by
    show ∀ᶠ i in (V.U : Filter ℕ), ∑ q ∈ E, Real.log (q : ℕ) ≤ η * V.J i
    filter_upwards [V.tendsto.eventually_ge_atTop ((∑ q ∈ E, Real.log (q : ℕ)) / η)] with i hi
    rw [div_le_iff₀ hη] at hi
    linarith
  obtain ⟨e, he, hUpperEstimate⟩ := free 𝒮 X Φ (fun _ => E) η hΦ hη hMass
  let derivMatrix : Matrix (Fin X.s) (Fin n) K₁ := fun b l => 𝒯.D b (t l)
  obtain ⟨I₀, hI₀⟩ := exists_nonsingular_row_minor_of_ker_eq_bot derivMatrix (eq_zero_of_mul_vec_eq_zero_of_indep_cols hli)
  let M : Matrix (Fin X.s) (Fin n) V.𝔸.L := e.map j * derivMatrix.map ι₁
  have hM : ∀ g, M *ᵥ g = 0 → g = 0 := by
    intro g hg
    have heBound2 : (e.map j).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero j).2 he
    have h1 : derivMatrix.map ι₁ *ᵥ g = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero heBound2 (by rw [Matrix.mulVec_mulVec]; exact hg)
    refine eq_zero_of_mul_vec_eq_zero_of_det_minor_ne (I := I₀) ?_ g h1
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero ι₁).2 hI₀
  obtain ⟨I, hI⟩ := exists_nonsingular_row_minor_of_ker_eq_bot M hM
  set c : V.𝔸.L := (M.submatrix I id).det with hcDef
  let transformedMatrix : B → Matrix (Fin n) (Fin n) V.𝔸.L := fun β => M.submatrix I id * (A β).map ι₁
  have hExpand : ∀ β a k, transformedMatrix β a k = ∑ b, j (e (I a) b) * ι₁ (𝒯.D b (u β k) / u β k) := by
    intro β a k
    simp only [transformedMatrix, M, derivMatrix, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, ((hA β).2 k).2,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hDetAux4 : ∀ β, (transformedMatrix β).det = c * ι₁ (A β).det := fun β => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact Matrix.det_mul _ _
  have hEmbeddingCompat : ∀ y : X.K, j (X.ι y) = ι₁ (algebraMap X.K K₁ y) := fun y => (RingHom.congr_fun hj₁ y).symm
  have hLogQLe : ∀ (φ : X.K) (b' : Fin X.s), j ((e *ᵥ X.logDerivVector X.D φ) b') =
      ∑ b, j (e b' b) * ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ) := by
    intro φ b'
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, ScaledEmbedding.logDerivVector, hEmbeddingCompat, map_div₀, hD]
  let generators5 : Finset K₁ := G₁ ∪ G₂ ∪ (Finset.univ.image fun β => ι₀ (P.logJacobian2 (𝒰.u β))) ∪
    (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∪ (Finset.univ.image fun β => (A β).det) ∪
    (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∪
    (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∪
    (Φ.image (algebraMap X.K K₁)) ∪
    (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∪
    S.image (algebraMap X.K K₁)
  have hBounds2 : ∀ g, (g ∈ G₁ ∨ g ∈ G₂ ∨ g ∈ (Finset.univ.image fun β => ι₀ (P.logJacobian2 (𝒰.u β))) ∨
      g ∈ (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∨
      g ∈ (Finset.univ.image fun β => (A β).det) ∨ g ∈ (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∨
      g ∈ (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∨
      g ∈ (Φ.image (algebraMap X.K K₁)) ∨
      g ∈ (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∨
      g ∈ S.image (algebraMap X.K K₁)) → g ∈ generators5 := by
    intro g hg
    simp only [generators5, Finset.mem_union, or_assoc]
    exact hg
  have evalCoeffs := values V.U V.J V.F V.𝔸
  have hValues2 := values V.U V.J (fun _ => ℚ) valuationData6
  have e0 := points V.U V.J V.F V.𝔸 K₁ ι₁ generators5
  have e2 : ∀ᶠ i in V.U, V.𝔸.val i c ≠ 0 := evalCoeffs.2.2.2.1 c hI
  have e3 : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (ι₁ (A β).det) ≠ 0 ∧ ∀ k, V.𝔸.val i (ι₁ (u β k)) ≠ 0 :=
    eventually_all.2 fun β => (evalCoeffs.2.2.2.1 _ ((map_ne_zero ι₁).2 (hA β).1)).and
      (eventually_all.2 fun k => evalCoeffs.2.2.2.1 _ ((map_ne_zero ι₁).2 ((hA β).2 k).1))
  have hEstimate12 : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (transformedMatrix β).det = ((transformedMatrix β).map (V.𝔸.val i)).det ∧
      V.𝔸.val i (c * ι₁ (A β).det) = V.𝔸.val i c * V.𝔸.val i (ι₁ (A β).det) :=
    eventually_all.2 fun β => (evalCoeffs.2.2.2.2.2.2.2 (Fin n) (transformedMatrix β)).and (V.𝔸.val_mul _ _)
  have hRelBound : ∀ᶠ i in V.U, ∀ φ : Φ, valuationData6.val i (X.ι φ) ≠ 0 ∧
      ((valuationData6.val i (X.ι φ) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => (hValues2.2.2.2.1 _ ((map_ne_zero X.ι).2 (hΦ φ φ.2))).and
      ((hj (X.ι φ)).mono fun i hi => by rw [← hi, hEmbeddingCompat])
  have hSeven : ∀ᶠ i in V.U, ∀ β a k, V.𝔸.val i (transformedMatrix β a k) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) * V.𝔸.val i (ι₁ (𝒯.D b (u β k) / u β k)) :=
    eventually_all.2 fun β => eventually_all.2 fun a => eventually_all.2 fun k => by
      rw [hExpand]
      exact val_sum_mul_eventually values V.𝔸 (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (u β k) / u β k)
  have hProduct4 : ∀ᶠ i in V.U, ∀ (φ : Φ) a, ((valuationData6.val i ((e *ᵥ X.logDerivVector X.D (φ : X.K)) (I a)) : ℚ) : V.F i) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) *
        V.𝔸.val i (ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => eventually_all.2 fun a => by
      filter_upwards [hj ((e *ᵥ X.logDerivVector X.D (φ : X.K)) (I a)), val_sum_mul_eventually values V.𝔸
        (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)] with i h1 h2
      rw [← h1, hLogQLe, h2]
  have hScaleEstimate2 : ∀ᶠ i in V.U, ∀ c ∈ S, ht (valuationData6.val i (X.ι c)) ≤ ε' * V.J i ∧
      ((valuationData6.val i (X.ι c) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ c)) :=
    (eventually_all_finset S).2 fun c hc =>
      (((X.mem_iff c).1 (by rw [← hκ]; exact hS c hc)) ε' hε').and
        ((hj (X.ι c)).mono fun i hi => by rw [← hi, hEmbeddingCompat])
  have hEntry2 : ∀ᶠ i in V.U, M₀ ≤ V.J i := V.tendsto.eventually_ge_atTop M₀
  obtain ⟨i, ⟨z, hz⟩, ⟨a, b, hEstimate4⟩, h2, h3, h4, h5, h6, h7, hAuxBound, hGrowth, hAux2⟩ :=
    (e0.and (V.hEventuallyLt2.and (e2.and (e3.and (hEstimate12.and (hRelBound.and (hUpperEstimate.and (hSeven.and (hProduct4.and (hScaleEstimate2.and hEntry2)))))))))).exists
  have hG : ∀ g ∈ generators5, z.val g = V.𝔸.val i (ι₁ g) := fun g hg => (hz g hg).2
  have hMapAux2 : placeLogSum (fun β => V.𝔸.val i (V.ι (P.logJacobian2 (𝒰.u β))))
      (fun β k => V.𝔸.val i (V.ι (𝒰.u β k))) a b =
      placeLogSum (fun β => z.val (ι₀ (P.logJacobian2 (𝒰.u β)))) (fun β k => z.val (ι₀ (𝒰.u β k))) a b := by
    congr 1
    · funext β
      rw [hG _ (hBounds2 _ (.inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun β => ι₀ (P.logJacobian2 (𝒰.u β))) (Finset.mem_univ β))), ← hι,
        RingHom.comp_apply]
    · funext β k
      rw [hG _ (hBounds2 _ (.inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) (Finset.mem_univ (β, k)))), ← hι,
        RingHom.comp_apply]
  obtain ⟨a', b', hFrameEstimate⟩ := hbound (V.F i) z
    (fun g hg => (hz g (hBounds2 g (.inl hg))).1) a b
  have hu : ∀ β k, u β k ∈ generators5 := fun β k => hBounds2 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
    Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
  have hβ : ∀ β, z.val (A β).det ≠ 0 ∧ (∀ k, z.val (u β k) ≠ 0) ∧
      V.𝔸.val i c * z.val (A β).det = ((transformedMatrix β).map (V.𝔸.val i)).det := fun β => by
    have hdBound : z.val (A β).det = V.𝔸.val i (ι₁ (A β).det) := hG _ (hBounds2 _ (.inr <| .inr <| .inr <| .inr <| .inl <|
      Finset.mem_image_of_mem (fun β => (A β).det) (Finset.mem_univ β)))
    refine ⟨by rw [hdBound]; exact (h3 β).1, fun k => by rw [hG _ (hu β k)]; exact (h3 β).2 k, ?_⟩
    rw [hdBound, ← (h4 β).2, ← hDetAux4, (h4 β).1]
  have hNotDvd3 : ∀ β k, LocalCoefficientRepresentationBounds N₂ (z.val (u β k)) (fun a => (transformedMatrix β).map (V.𝔸.val i) a k)
      (fun φ : Φ => ((valuationData6.val i (X.ι φ) : ℚ) : V.F i))
      (fun φ a => ((valuationData6.val i ((e *ᵥ X.logDerivVector X.D (φ : X.K)) (I a)) : ℚ) : V.F i)) := by
    intro β k
    have hx := hExp (V.F i) z (fun g hg => (hz g (hBounds2 g (.inr <| .inl hg))).1) (u β k)
      (Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((valuationData6.val i (X.ι φ) : ℚ) : V.F i) := by
      funext φ
      rw [(h5 φ).2, hG _ (hBounds2 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (algebraMap X.K K₁) φ.2))]
    rw [hf] at hx
    refine local_representation_bounds_row_transform hx (fun a b => V.𝔸.val i (j (e (I a) b))) (fun a => ?_) (fun φ a => ?_)
    · rw [Matrix.map_apply, h7 β a k]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (hBounds2 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1)
          (Finset.mem_univ (β, k, b))))]
    · rw [hAuxBound φ a]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (hBounds2 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1)
          (Finset.mem_univ (φ, b))))]
  have hsum := hC (V.F i) B Φ (fun β => z.val (A β).det) (fun β k => z.val (u β k))
    (fun β => (transformedMatrix β).map (V.𝔸.val i)) (V.𝔸.val i c) (fun φ => valuationData6.val i (X.ι φ))
    (fun φ a => valuationData6.val i ((e *ᵥ X.logDerivVector X.D (φ : X.K)) (I a))) E (2 * η * V.J i) (by simp) h2 hβ
    (fun φ => (h5 φ).1) hE (rational_row_valuation_bounds_reindex h6 I) hNotDvd3 a' b'
  have hHeight : ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ S.card * (ε' * V.J i) := by
    calc ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ ∑ _c ∈ S, ε' * V.J i := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [hG _ (hBounds2 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
            Finset.mem_image_of_mem (algebraMap X.K K₁) hc)), ← (hGrowth c hc).2, ht_rat_cast]
          exact (hGrowth c hc).1
      _ = S.card * (ε' * V.J i) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hMapAux2] at hEstimate4
  rw [V.degree i] at hFrameEstimate hsum
  have hJNonneg : 0 ≤ V.J i := hMZeroNonneg.trans hAux2
  have k1_2 : (d : ℝ) * (n * (2 * η * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hη.le (by positivity : (0 : ℝ) ≤ d + n + 1)) hJNonneg
    have h' : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) * V.J i = ε * V.J i := by rw [hEightEq]
    linarith
  have k2 : (d : ℝ) * (S.card * (ε' * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hε'.le (by positivity : (0 : ℝ) ≤ d + S.card + 1)) hJNonneg
    have h' : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) * V.J i = ε * V.J i := by rw [hEpsMul4]
    linarith
  have hM5 : ε / 2 * M₀ = d * |C| + d * N₁ + ε / 2 := by
    rw [hRewrite30]
    field_simp
  have hLower8 : ε / 2 * M₀ ≤ ε / 2 * V.J i := mul_le_mul_of_nonneg_left hAux2 (by positivity)
  have hNeZero2 : (d : ℝ) * C ≤ d * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg d)
  have hDLe4 := mul_le_mul_of_nonneg_left hHeight (Nat.cast_nonneg (α := ℝ) d)
  linarith [hEstimate4, hFrameEstimate, hsum, k1_2, k2, hM5, hLower8, hNeZero2, hDLe4]

end ArithmeticCore.V.AbcCriteria.Compatibility
