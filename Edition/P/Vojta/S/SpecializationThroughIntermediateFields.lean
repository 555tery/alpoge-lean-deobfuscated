/- Reading edition
Restricts points to intermediate fields, combines algebraically independent families, and
derives local realizability over a bounded range of specialization parameters.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.J.JacobianDefectTransferToParameters
public import P.Vojta.R.RationalFinitePlaceSumReindexing
public import P.Vojta.N.NumberFieldHeightArithmetic
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.L.LocalPointEvaluationArithmetic

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData Module MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.TensorValuationExtension
open ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound.TransferCertificate
open Fintype (card)

private theorem bounded_mono58 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, bounded_mono58 hb hg, he⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : QuotOfSize2 g w x)
    (hg : g ≤ g') : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, bounded_mono58 ha hg, bounded_mono58 hb hg, h0, he⟩

private theorem exceptional_map_iff {σ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (e : ℕ) (t : σ → A) : Exceptional2 e (fun i => f (t i)) ↔ Exceptional2 e t := by
  have key : ∀ H : MvPolynomial σ ℤ, aeval (fun i => f (t i)) H = f (aeval t H) := fun H => by
    induction H using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp]
  constructor
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, hf (by rw [← key, he, map_zero])⟩
  · rintro ⟨H, h0, hb, he⟩
    exact ⟨H, h0, hb, by rw [key, he, map_zero]⟩

private theorem alg_of_size_map_iff_of_injective {τ A K : Type} [CommRing A] [CommRing K] (f : A →+* K)
    (hf : Function.Injective f) (g : ℕ) (y : τ → A) (x : A) :
    AlgOfSize2 g (fun i => f (y i)) (f x) ↔ AlgOfSize2 g y x := by
  unfold AlgOfSize2
  rw [← exceptional_map_iff f hf]
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [this]

private theorem algebraicIndependent_sum_of_tower {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι ι' : Type} {u : ι → K}
    {v : ι' → K} (hu : AlgebraicIndependent ℚ u) (hULower6 : ∀ i, u i ∈ κ) (hWitness : AlgebraicIndependent κ v) :
    AlgebraicIndependent ℚ (Sum.elim u v) := by
  have h := hu.sumElim_of_tower (S := κ) (y := v) (by rintro _ ⟨i, rfl⟩; exact ⟨⟨u i, hULower6 i⟩, rfl⟩) hWitness
  have h' := h.comp (Equiv.sumComm ι ι') (Equiv.injective _)
  convert h' using 1
  funext i
  cases i <;> rfl

private def restrictPoint2 {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : RationalPoint2 K ℚ) : RationalPoint2 A ℚ where
  A := z.A.comap (A.val : A →+* K)
  φ := z.φ.comp (((A.val : A →+* K).comp (z.A.comap (A.val : A →+* K)).subtype).codRestrict z.A fun x => x.2)

private theorem restrict_point_val2 {K : Type} [Field K] [CharZero K] (A : IntermediateField ℚ K) (z : RationalPoint2 K ℚ) (x : A) :
    (restrictPoint2 A z).val x = z.val x := by
  classical
  unfold RationalPoint2.val
  by_cases h : (x : K) ∈ z.A
  · have h' : x ∈ (restrictPoint2 A z).A := h
    simp only [h, h', ↓reduceDIte]
    rfl
  · have h' : x ∉ (restrictPoint2 A z).A := h
    simp only [h, h', ↓reduceDIte]

private theorem finite_primes_place_norm_ne_one (primeDivisors : RationalFinitePlacePrimeEquivalence) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | placeNorm (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := primeDivisors
  have h : (Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x).Finite :=
    NumberField.FinitePlace.hasFiniteMulSupport hx
  have hLevelSet : {q : Nat.Primes | placeNorm (some q) x ≠ 1} =
      e.symm ⁻¹' Function.mulSupport fun w : NumberField.FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [hLevelSet]
  exact h.preimage e.symm.injective.injOn

private theorem size_mono21 {X : GaussianRayAgreement} {g g' : ℕ} (h : X.Size2 g) (hg : g ≤ g') : X.Size2 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_of_size_mono2 (h.size.1 j) hg,
    fun l => alg_of_size_mono2 (h.size.2.1 l) hg, fun i => alg_of_size_mono2 (h.size.2.2 i) hg⟩

private theorem has_small_aux_polynomial_mono3 {σ : Type} {e e' : ℕ} {r r' : ℝ} {t : σ → ℚ} (h : HasBoundedRelation e r t) (he : e ≤ e')
    (hr : r ≤ r') : HasBoundedRelation e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem le_growth_iterate_of_le4 {G : ℕ → ℕ} (hG : Good G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans ((growth_closure_properties_hold G hG).2.2.2.1 i j b b hij le_rfl)

private theorem add_le_growth_iterate_succ {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  ((growth_closure_properties_hold G hG).2.2.2.2.1 i b x y hx hy).1

private theorem mul_le_growth_iterate_succ {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  ((growth_closure_properties_hold G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem pow_le_next_iterate {G : ℕ → ℕ} (hG : Good G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  ((growth_closure_properties_hold G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem locally_realizable_of_admissible {G G' : ℕ → ℕ} (hDAux6 : AdmissibleSpecializationTransfer) (hV : ArithmeticCore.V.Main7.PlaceResidueProperties G) (hL : Lift G G')
    {X : GaussianRayAgreement} {g : ℕ} {J : ℝ} (hd : X.StronglyAdmissible G' g J) {k scaleMatReal : ℕ} (hk : k ≤ 95) (hg : g ≤ scaleMatReal)
    (hgAux : scaleMatReal ≤ G^[k] g) : X.Admissible4 scaleMatReal (G scaleMatReal) J := by
  have hG := hL.1
  have hB2 := growth_closure_properties_hold G hG
  have hd' : X.StronglyAdmissible G (G scaleMatReal) J := by
    refine hDAux6 G G' X g (G scaleMatReal) (k + 1) J hG ?_ ?_ ?_ hd
    · exact hg.trans (hB2.1 scaleMatReal).le
    · rw [Function.iterate_succ_apply']
      exact hG.1 hgAux
    · intro b _
      exact (hB2.2.2.2.1 (k + 1 + 3) 99 b b (by omega) le_rfl).trans (hL.2 b)
  obtain ⟨-, -, hPolyBound, hgen⟩ := (hV X (G scaleMatReal) J).1 hd'
  obtain ⟨hsize, hLowerBound16, -⟩ := hd
  have hIndexJ : 0 ≤ J := le_trans (Nat.cast_nonneg _) hPolyBound.1
  refine ⟨size_mono21 hsize hg, ⟨fun l => ?_, fun i => ?_⟩, hPolyBound, hgen⟩
  · exact (hLowerBound16.1 l).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hIndexJ)
  · exact (hLowerBound16.2 i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hIndexJ)

private theorem option_sum_reassociate_injective (m s : ℕ) : Function.Injective
    (fun o : Option (Fin m ⊕ Fin s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr) :
      Option (Fin m ⊕ Fin s) → Option (Fin m) ⊕ Fin s) := by
  rintro (_ | (i | i)) (_ | (i' | i')) h <;> simp_all

private theorem scaled_error_le_div {a S M J p g₂ γ : ℝ} (ha : 0 ≤ a) (hp1 : 1 ≤ p) (hJNonneg : 0 ≤ J)
    (hNLeReal : 3 * p * p * a ≤ M) (hG2Lower : 3 * p * a ≤ g₂) (hG2Pos : 0 < g₂) (hSM : S * M ≤ γ * J) (hγ : γ ≤ p)
    (hMPos : 0 < M) (hLeJ : M ≤ J) : a * (1 + 1 / g₂ * J + S) ≤ J / p := by
  have hp : 0 < p := by linarith
  have t1 : a * p * 3 ≤ J := by nlinarith [mul_nonneg ha hp.le]
  have t2 : a * (1 / g₂ * J) * p * 3 ≤ J := by
    have e : a * (1 / g₂ * J) * p * 3 = (3 * p * a) / g₂ * J := by field_simp
    rw [e]
    exact mul_le_of_le_one_left hJNonneg ((div_le_one hG2Pos).2 hG2Lower)
  have hEstimate13 : a * S * p * 3 ≤ J := by
    have k1_2 : 3 * a * p * (S * M) ≤ 3 * a * p * (γ * J) :=
      mul_le_mul_of_nonneg_left hSM (by positivity)
    have k2 : 3 * a * p * (γ * J) ≤ 3 * a * p * (p * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hγ hJNonneg) (by positivity)
    have hLower8 : 3 * a * p * (p * J) ≤ M * J := by nlinarith
    have : a * S * p * 3 * M ≤ J * M := by nlinarith
    exact le_of_mul_le_mul_right this hMPos
  rw [le_div_iff₀ hp]
  nlinarith

theorem specialization_bound_of_field_transfer : JacobianDefectSumStep := by
  intro hDAux6 hDE hDAux8 hP4 G G' hL hS hV hC hAction hGinW X b g t D J τ hEvent hind hKSize hD hτ
  classical
  have hG : Good G := hL.1
  have hB2 := growth_closure_properties_hold G hG
  obtain ⟨hsize, hLowerBound16, g', hg', hPolyBound, hExit⟩ := id hEvent
  have hJNonneg : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hPolyBound.1
  have hTauNeZero2 : ∀ w k, τ w k ≠ 0 := by
    intro w k h
    apply (hτ w).1
    unfold logJacobianDet
    exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [h]
  rcases Nat.eq_zero_or_pos b with rfl | hNonneg6
  · have h0 : ∀ w, placeJacobianDefect X D (τ w) w = 0 := by
      intro w
      have h1 : logJacobianDet D (τ w) = 1 := by
        unfold logJacobianDet
        exact Matrix.det_isEmpty
      cases w <;> simp [placeJacobianDefect, h1, ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_one2, placeNorm]
    simp only [h0]
    refine ⟨by simp, ?_⟩
    rw [finsum_zero]
    positivity
  have hcBound3 : X.m + X.s + card X.γ + card X.ι + X.s ≤ g := by simpa [Fintype.card_sum] using hsize.card_le
  have hbs : b ≤ X.s := by
    have h1 := hind.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h1
    simpa using h1
  have hgg' : g ≤ g' := hg'
  let hCastNonneg2 : IndependentParameterField := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hsize.indep }
  have hCardFun2 : ∀ k, X.c k ∈ X.κ := fun k => by
    rw [hsize.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
  let hKLe5 : Fin X.m ⊕ Fin b → X.K := Sum.elim (X.c ∘ X.j) t
  have hyAux : AlgebraicIndependent ℚ hKLe5 :=
    algebraicIndependent_sum_of_tower X.κ (by exact hsize.indep.comp Sum.inl Sum.inl_injective) (fun i => hCardFun2 _) hind
  let hKPow : IndependentParameterField := { K := X.K, τ := Fin X.m ⊕ Fin b, y := hKLe5, indep := hyAux }
  have hOptElim : ∀ x : X.K, AlgOfSize2 g X.y x → hCastNonneg2.StructuralData g (fun o : Option (Fin X.m ⊕ Fin b) => o.elim x hKLe5) := by
    intro x hx
    refine ⟨?_, ?_, ?_⟩
    · show card (Fin X.m ⊕ Fin X.s) ≤ g
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (_ | (i | i))
      · exact hx
      · exact hsize.size.1 _
      · exact hKSize i
  have hCastC : ∀ k, AlgOfSize2 (G g) hKLe5 (X.c k) := by
    intro k
    apply hS.2.2.1 hCastNonneg2 g (Option (Fin X.m ⊕ Fin b)) _ (hOptElim _ (hsize.size.1 k))
    intro hz
    have hu : AlgebraicIndependent ℚ (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) := by
      have := hz.comp (fun o : Option (Fin X.m) => o.map Sum.inl) (Option.map_injective Sum.inl_injective)
      convert this using 1
      funext o
      cases o <;> rfl
    have imported_bound_spec := algebraicIndependent_sum_of_tower X.κ hu (by rintro (_ | i) <;> exact hCardFun2 _) X.basis.1
    obtain ⟨H, h0, -, he⟩ := hsize.size.1 k
    have hVanish5 := imported_bound_spec.comp _ (option_sum_reassociate_injective X.m X.s)
    have hcomp : (Sum.elim (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) X.T) ∘
        (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (Sum.inl none) (Sum.elim (fun i => Sum.inl (some i)) Sum.inr)) =
        fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y := by
      funext o
      rcases o with _ | (i | i) <;> rfl
    rw [hcomp] at hVanish5
    have hDataZ : AlgebraicIndependent ℤ (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) :=
      hVanish5.restrictScalars (R := ℤ) (by exact Int.cast_injective)
    exact h0 ((algebraicIndependent_iff.1 hDataZ) H he)
  have weightedDegreeBudget : ∀ k, AlgOfSize2 (G g) hKLe5 (t k) := by
    intro k
    apply hS.2.2.1 hCastNonneg2 g (Option (Fin X.m ⊕ Fin b)) _ (hOptElim _ (hKSize k))
    intro hz
    exact absurd (hz.injective (a₁ := none) (a₂ := some (Sum.inr k)) rfl) (by simp)

  have hGenSpec5 : gen (Sum.elim X.c t) = adjoinParameters X.κ t := by
    unfold gen adjoinParameters
    rw [Set.Sum.elim_range, IntermediateField.adjoin_union, hsize.base]
  have hEntryBound : ∀ x : X.K, x ∈ adjoinParameters X.κ t → AlgOfSize2 g X.y x → AlgOfSize2 (G (G g)) hKLe5 x := by
    intro x hxA hx
    have hq := hS.2.2.2.2.1 hCastNonneg2 g (X.γ ⊕ Fin b) (Sum.elim X.c t) x
      ⟨by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [hsize.size.1 k, hKSize k]⟩ hx (hGenSpec5 ▸ hxA)
    exact (hS.2.1 hKPow (G g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) x
      (by rintro (k | k); exacts [hCastC k, weightedDegreeBudget k]) hq
  let A := adjoinParameters X.κ t
  have : CharZero A := (A.val : A →+* X.K).charZero
  let κ' := X.κ.comap A.val
  let t' : Fin b → A := fun k => ⟨t k, parameter_mem_adjoin_parameters X.κ t k⟩
  have htop : IntermediateField.adjoin κ' (Set.range t') = ⊤ := adjoin_lifted_parameters_eq_top X.κ t
  have hIndep2 : AlgebraicIndependent κ' t' := algebraic_independent_lifted_params X.κ t hind
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ' (Set.range t')) A := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  have hbasis : IsTranscendenceBasis κ' t' := (hIndep2.isTranscendenceBasis_iff_isAlgebraic).2 halg
  obtain ⟨D', hRestrict2, hDual⟩ := hDE A κ' b t' hbasis
  have hres : ∀ a (x : A), ((D' a x : A) : X.K) = D a (x : X.K) :=
    hDAux8 A X.K (A.val : A →+* X.K) κ' X.κ b t' D' D hbasis (fun _ hx => hx) ⟨hRestrict2, hDual⟩ hD
  have hlog : ∀ u : Fin b → A, ((logJacobianDet D' u : A) : X.K) = logJacobianDet D fun k => (u k : X.K) := by
    intro u
    unfold logJacobianDet
    rw [show ((Matrix.det (Matrix.of fun a i => D' a (u i) / u i) : A) : X.K) =
      (A.val : A →+* X.K) (Matrix.det (Matrix.of fun a i => D' a (u i) / u i)) from rfl, RingHom.map_det]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
    exact congrArg₂ (· / ·) (hres a (u i)) rfl
  have hGenIff : ∀ {ι : Type} (u : ι → A) (x : A), x ∈ gen u ↔ (x : X.K) ∈ gen (fun i => (u i : X.K)) := by
    intro ι u x
    have hMapEq12 : (gen u).map A.val = gen (fun i => (u i : X.K)) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
    rw [← hMapEq12, IntermediateField.mem_map]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rwa [← Subtype.ext hyx]
  let c' : X.γ → A := fun k => ⟨X.c k, (le_sup_left : X.κ ≤ A) (hCardFun2 k)⟩
  have hbase : κ' = gen c' := by
    ext x
    rw [hGenIff]
    change (x : X.K) ∈ X.κ ↔ _
    rw [hsize.base]
  let Y : DerivationFrame :=
    { K := A, κ := κ'
      finiteSet := ⟨Finset.univ.image c', by rw [hbase, Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
      fg := ⟨Finset.univ.image t', by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, htop]⟩
      s := b, T := t', basis := hbasis, D := D', vertical := hRestrict2, dual := hDual }
  let y' : Fin X.m ⊕ Fin b → A := Sum.elim (c' ∘ X.j) t'
  have hAtomCount2 : ∀ n (x : A), AlgOfSize2 n y' x ↔ AlgOfSize2 n hKLe5 (x : X.K) := by
    intro n x
    rw [← alg_of_size_map_iff_of_injective (A.val : A →+* X.K) (A.val : A →+* X.K).injective n y' x]
    have hy : (fun i => (A.val : A →+* X.K) (y' i)) = hKLe5 := by
      funext i
      rcases i with i | i <;> rfl
    rw [hy]
    rfl
  have hLBound2 : g ≤ G g := (hB2.1 g).le
  have h2g : g + g ≤ G^[2] g := le_growth_iterate_of_le4 hG (add_le_growth_iterate_succ hG (i := 0) le_rfl le_rfl) (by norm_num)
  have hIterLe9 : G g ≤ G^[2] g := le_growth_iterate_of_le4 hG (i := 1) le_rfl (by norm_num)
  have hIndepData : Sized2 (G^[2] g) Y y' c' t' :=
    { indep := by
        apply AlgebraicIndependent.of_comp A.val
        convert hyAux using 1
        funext i
        rcases i with i | i <;> rfl
      base := hbase
      top := by
        refine eq_top_iff.2 fun x _ => (hGenIff _ x).2 ?_
        have h1 : (fun i => ((Sum.elim c' t' i : A) : X.K)) = Sum.elim X.c t := by
          funext i
          rcases i with i | i <;> rfl
        rw [h1, hGenSpec5]
        exact x.2
      card_le := by
        show card (Fin X.m ⊕ Fin b) + card X.γ + card (Fin b) + b ≤ G^[2] g
        simp only [Fintype.card_sum, Fintype.card_fin]
        omega
      size := ⟨fun k => (hAtomCount2 _ _).2 (alg_of_size_mono2 (hCastC k) hIterLe9),
        fun l => (hAtomCount2 _ _).2 (alg_of_size_mono2 (weightedDegreeBudget l) hIterLe9), fun i => (hAtomCount2 _ _).2 (alg_of_size_mono2 (weightedDegreeBudget i) hIterLe9)⟩ }

  have hg3 : g ≤ G^[3] g := le_growth_iterate_of_le4 hG (i := 0) le_rfl (by norm_num)
  have hIterBound2 : g ≤ G^[4] g := le_growth_iterate_of_le4 hG (i := 0) le_rfl (by norm_num)
  have hGThirteenBound : G g ≤ G^[3] g := le_growth_iterate_of_le4 hG (i := 1) le_rfl (by norm_num)
  have hInvSmul : ∀ x : A, AlgOfSize2 (G^[3] g) hKLe5 (x : X.K) → AlgOfSize2 (G^[5] g) X.y (x : X.K) := by
    intro x hx
    have hq := hS.2.2.2.2.1 hKPow (G^[3] g) (X.γ ⊕ Fin b) (Sum.elim X.c t) (x : X.K)
      ⟨by show card (Fin X.m ⊕ Fin b) ≤ G^[3] g; simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by simp only [Fintype.card_sum, Fintype.card_fin]; omega,
        by rintro (k | k); exacts [alg_of_size_mono2 (hCastC k) hGThirteenBound, alg_of_size_mono2 (weightedDegreeBudget k) hGThirteenBound]⟩ hx
        (by rw [hGenSpec5]; exact x.2)
    exact (hS.2.1 hCastNonneg2 (G^[4] g) (X.γ ⊕ Fin b)).1 (Sum.elim X.c t) (x : X.K)
      (by rintro (k | k); exacts [alg_of_size_mono2 (hsize.size.1 k) hIterBound2, alg_of_size_mono2 (hKSize k) hIterBound2]) hq
  let BoxColumn := Set.range τ
  have hSFinite := hC hCastNonneg2 g (by show card (Fin X.m ⊕ Fin X.s) ≤ g; simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have hFinite6 : BoxColumn.Finite := by
    refine (Set.Finite.pi (t := fun _ : Fin b => {f | AlgOfSize2 g hCastNonneg2.y f}) fun _ => hSFinite.1).subset ?_
    rintro _ ⟨w, rfl⟩ k -
    exact ((hτ w).2 k).2
  have : Fintype BoxColumn := hFinite6.fintype
  have hCard9 : card BoxColumn ≤ G^[2] g := by
    have : Finite {f | AlgOfSize2 g hCastNonneg2.y f} := hSFinite.1.to_subtype
    have h1 : Nat.card BoxColumn ≤ Nat.card (Fin b → {f | AlgOfSize2 g hCastNonneg2.y f}) := by
      refine Nat.card_le_card_of_injective (fun β k => ⟨β.1 k, ?_⟩) ?_
      · obtain ⟨w, hw⟩ := β.2
        rw [← hw]
        exact ((hτ w).2 k).2
      · intro β β' h
        apply Subtype.ext
        funext k
        exact congrArg Subtype.val (congrFun h k)
    have e1 : Nat.card (Fin b → {f | AlgOfSize2 g hCastNonneg2.y f}) = {f | AlgOfSize2 g hCastNonneg2.y f}.ncard ^ b := by
      rw [Nat.card_fun, Nat.card_coe_set_eq]
      simp
    have e2 : Nat.card BoxColumn = card BoxColumn := Nat.card_eq_fintype_card
    rw [e1, e2] at h1
    calc card BoxColumn ≤ {f | AlgOfSize2 g hCastNonneg2.y f}.ncard ^ b := h1
      _ ≤ G g ^ b := Nat.pow_le_pow_left hSFinite.2 b
      _ ≤ G^[2] g := pow_le_next_iterate hG (i := 1) le_rfl (by show b ≤ G g; omega)
  let ξ : BoxColumn → Fin b → A := fun β k => ⟨β.1 k, by obtain ⟨w, hw⟩ := β.2; rw [← hw]; exact ((hτ w).2 k).1⟩
  have hXiSize : ∀ β i, AlgOfSize2 (G^[2] g) y' (ξ β i) := by
    intro β i
    obtain ⟨w, hw⟩ := β.2
    rw [hAtomCount2]
    show AlgOfSize2 (G^[2] g) hKLe5 (β.1 i)
    rw [← hw]
    exact hEntryBound _ ((hτ w).2 i).1 ((hτ w).2 i).2
  have hDEq7 : ∀ β, ((logJacobianDet Y.D (ξ β) : A) : X.K) = logJacobianDet D β.1 := fun β => hlog (ξ β)
  have hXiNonzero2 : ∀ β, logJacobianDet Y.D (ξ β) ≠ 0 := by
    intro β h
    obtain ⟨w, hw⟩ := β.2
    apply (hτ w).1
    have := hDEq7 β
    rw [h] at this
    simpa [hw] using this.symm
  obtain ⟨𝒢, h𝒢, hgate⟩ := hGinW (G^[2] g) Y (Fin X.m ⊕ Fin b) X.γ (Fin b) y' c' t' hIndepData hNonneg6 BoxColumn ξ hCard9
    hXiSize hXiNonzero2
  let z' := restrictPoint2 A X.z
  have hValAgree : ∀ x : A, z'.val x = X.z.val x := restrict_point_val2 A X.z
  have hR1 : X.Admissible4 (G^[5] g) (G (G^[5] g)) J :=
    locally_realizable_of_admissible hDAux6 hV hL hEvent (k := 5) (by norm_num) (le_growth_iterate_of_le4 hG (i := 0) le_rfl (by norm_num)) le_rfl
  have hRAux3 : X.Admissible4 (G^[7] g) (G (G^[7] g)) J :=
    locally_realizable_of_admissible hDAux6 hV hL hEvent (k := 7) (by norm_num) (le_growth_iterate_of_le4 hG (i := 0) le_rfl (by norm_num)) le_rfl
  have hGSize2 : ∀ f ∈ 𝒢, AlgOfSize2 (G^[5] g) X.y (f : X.K) := fun f hf => hInvSmul f ((hAtomCount2 _ _).1 (h𝒢.2 f hf))
  have hHtNonneg : ∀ x : ℚ, 0 ≤ ht x := fun x => ((degree_estimates.1 ℚ).2.2 x x).1
  set g2 : ℕ := 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) + 1 with hG2Def
  have hEightBound3 : G (G^[7] g) ≤ G^[8] g' := hB2.2.2.2.1 8 8 g g' le_rfl hgg'
  have h1 : g' + 1 ≤ G^[8] g' := le_growth_iterate_of_le4 hG (i := 1) (hB2.1 g') (by norm_num)
  have h3 : 3 ≤ G^[8] g' := le_growth_iterate_of_le4 hG (i := 3) (le_trans (by norm_num) (hB2.2.2.2.2.2.1 g')) (by norm_num)
  have hAuxBound3 : 3 * (g' + 1) ≤ G^[9] g' := mul_le_growth_iterate_succ hG h3 h1
  have hProbBound : 3 * (g' + 1) * (g' + 1) ≤ G^[10] g' := mul_le_growth_iterate_succ hG hAuxBound3 (le_growth_iterate_of_le4 hG h1 (by norm_num))
  have hCLe : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G^[11] g' :=
    mul_le_growth_iterate_succ hG hProbBound (le_growth_iterate_of_le4 hG hEightBound3 (by norm_num))
  have hDLower : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) + G (G^[5] g) ≤ G^[12] g' :=
    add_le_growth_iterate_succ hG hCLe (show G^[6] g ≤ G^[11] g' from hB2.2.2.2.1 6 11 g g' (by norm_num) hgg')
  have hEThree : g2 ≤ G^[13] g' := add_le_growth_iterate_succ hG hDLower (le_growth_iterate_of_le4 hG (le_trans (by omega) h1) (by norm_num))
  have hGrowthLe6 : G g2 ≤ G' g' :=
    (show G g2 ≤ G^[14] g' from (hG.1 hEThree).trans_eq (Function.iterate_succ_apply' G 13 g').symm).trans
      ((hB2.2.2.2.1 14 99 g' g' (by norm_num) le_rfl).trans (hL.2 g'))
  have hN : 3 * (g' + 1) * (g' + 1) * G (G^[7] g) ≤ G' g' :=
    (le_growth_iterate_of_le4 hG hCLe (by norm_num : 11 ≤ 99)).trans (hL.2 g')
  have hGEight : G (G^[7] g) ≤ G' g := (show G^[8] g ≤ G^[99] g from hB2.2.2.2.1 8 99 g g (by norm_num) le_rfl).trans (hL.2 g)
  have hIterSix : G^[2] g ≤ G (G^[5] g) := show G^[2] g ≤ G^[6] g from le_growth_iterate_of_le4 hG le_rfl (by norm_num)
  have hδ : (1 : ℝ) ≤ (G (G^[5] g) : ℝ) * (1 / ((g : ℝ) + 1)) := by
    have : g + 1 ≤ G (G^[5] g) :=
      show g + 1 ≤ G^[6] g from le_growth_iterate_of_le4 hG (i := 1) (hB2.1 g) (by norm_num)
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast this
  have hG2Pos : (0 : ℝ) < g2 := by positivity
  have hr : (1 : ℝ) ≤ g2 * (1 / (g2 : ℝ)) := by rw [mul_one_div_cancel hG2Pos.ne']
  have hG2Ge : G (G^[5] g) + finrank ℚ ℚ ≤ g2 := by rw [Module.finrank_self]; omega
  have hFamilyMem4 : ∀ f ∈ 𝒢, f ∈ z'.A := fun f hf =>
    show (f : X.K) ∈ X.z.A from hR1.2.2.2 (f : X.K) (alg_of_size_mono2 (hGSize2 f hf) (hB2.1 _).le)
  have hdisc : (G g2 : ℝ) * (1 + Real.log |((NumberField.discr ℚ : ℤ) : ℝ)|) ≤ J := by
    rw [NumberField.discr_rat]
    simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one]
    exact (Nat.cast_le.2 hGrowthLe6).trans hPolyBound.1
  have hconst : ∀ j, (G g2 : ℝ) * ht (z'.val (c' j)) ≤ J := fun j => by
    rw [hValAgree]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hGrowthLe6) (hHtNonneg _)).trans (hPolyBound.2 j)
  have hHtBound3 : ∀ f ∈ 𝒢, ht (z'.val f) ≤ (G (G^[5] g) : ℝ) * J := fun f hf => by
    rw [hValAgree]
    exact ((hV X _ J).2 hR1 _ (hGSize2 f hf)).2.1
  have hgate' := hgate (G (G^[5] g)) (1 / ((g : ℝ) + 1)) (G (G^[5] g)) hIterSix hδ le_rfl ℚ g2 (1 / (g2 : ℝ)) hG2Ge
    hr z' J hFamilyMem4 hdisc hconst hHtBound3

  have hNotSmall : ¬ HasBoundedRelation (G (G (G^[5] g))) (1 / (g2 : ℝ) * J) fun i => z'.val (Y.T i) := by
    intro hrel
    have hSumZero3 : HasBoundedRelation (G^[7] g) (1 / (g2 : ℝ) * J) (X.z.val ∘ t) := by
      have : (fun i => z'.val (Y.T i)) = X.z.val ∘ t := funext fun i => hValAgree (t' i)
      rw [this] at hrel
      exact hrel
    have hProj3 := hAction X (G^[7] g) b t (1 / (g2 : ℝ) * J) J hRAux3 hind
      (fun k => alg_of_size_mono2 (hKSize k) (le_growth_iterate_of_le4 hG (i := 0) le_rfl (by norm_num))) hSumZero3
    apply hExit
    right
    refine has_small_aux_polynomial_mono3 hProj3 hGEight ?_
    have ha : (0 : ℝ) ≤ (G (G^[7] g) : ℝ) := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ ∑ k, ht (X.z.val (X.c k)) := Finset.sum_nonneg fun k _ => hHtNonneg _
    have hp : (0 : ℝ) < (g' : ℝ) + 1 := by positivity
    have hp1 : (1 : ℝ) ≤ (g' : ℝ) + 1 := by simp
    have hNLeReal : 3 * ((g' : ℝ) + 1) * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ (G' g' : ℝ) := by exact_mod_cast hN
    have hG2Lower : 3 * ((g' : ℝ) + 1) * (G (G^[7] g) : ℝ) ≤ g2 := by
      have : 3 * (g' + 1) * G (G^[7] g) ≤ g2 := by
        rw [hG2Def]
        nlinarith [Nat.zero_le (G (G^[7] g)), Nat.zero_le g']
      exact_mod_cast this
    have hSM : (∑ k, ht (X.z.val (X.c k))) * (G' g' : ℝ) ≤ card X.γ * J := by
      rw [Finset.sum_mul]
      calc ∑ k, ht (X.z.val (X.c k)) * (G' g' : ℝ) ≤ ∑ _k : X.γ, J :=
            Finset.sum_le_sum fun k _ => by rw [mul_comm]; exact hPolyBound.2 k
        _ = card X.γ * J := by simp
    have hγ : (card X.γ : ℝ) ≤ (g' : ℝ) + 1 := by exact_mod_cast (by omega : card X.γ ≤ g' + 1)
    have hMPos : (0 : ℝ) < (G' g' : ℝ) := by
      have : 0 < G' g' := lt_of_le_of_lt (Nat.zero_le g') ((hB2.1 g').trans_le
        (((hB2.2.2.2.1 1 99 g' g' (by norm_num) le_rfl)).trans (hL.2 g')))
      exact_mod_cast this
    have hLeJ : (G' g' : ℝ) ≤ J := hPolyBound.1
    exact scaled_error_le_div ha hp1 hJNonneg hNLeReal hG2Lower hG2Pos hSM hγ hMPos hLeJ
  let coordLevel : BoxColumn → ℚ := fun β => z'.val (logJacobianDet Y.D (ξ β))
  let u : BoxColumn → Fin b → ℚ := fun β i => z'.val (ξ β i)
  let cidx : Option Nat.Primes → BoxColumn := fun w => ⟨τ w, w, rfl⟩
  have hu0 : ∀ β k, u β k ≠ 0 := by
    intro β k
    obtain ⟨w, hw⟩ := β.2
    show z'.val (ξ β k) ≠ 0
    rw [hValAgree]
    show X.z.val (β.1 k) ≠ 0
    rw [← hw]
    exact ((hV X _ J).2 hR1 _ (alg_of_size_mono2 ((hτ w).2 k).2
      (le_growth_iterate_of_le4 hG (i := 0) le_rfl (by norm_num)))).1 (hTauNeZero2 w k)
  have hjNe : ∀ w, coordLevel (cidx w) = X.z.val (logJacobianDet D (τ w)) := fun w => by
    show z'.val _ = _
    rw [hValAgree, hDEq7]
  have hu : ∀ w k, u (cidx w) k = X.z.val (τ w k) := fun w k => hValAgree _
  have hPointwise : ∀ w, placeJacobianDefect X D (τ w) w = Real.log (placeNorm w (coordLevel (cidx w))) -
      w.elim 0 fun q => if ∃ k, placeNorm w (u (cidx w) k) ≠ 1 then Real.log (q : ℕ) else 0 := by
    intro w
    simp only [placeJacobianDefect, hjNe, hu]
  obtain ⟨a, b', hsum⟩ := place_sum_of_prime_equivalence hP4 BoxColumn (Fin b) coordLevel u hu0 cidx
  refine ⟨?_, ?_⟩
  · let pairedRowProduct : BoxColumn → Set Nat.Primes := fun β => {q | coordLevel β ≠ 0 ∧ placeNorm (some q) (coordLevel β) ≠ 1}
    have hOneLeF : ∀ β, (pairedRowProduct β).Finite := by
      intro β
      by_cases h : coordLevel β = 0
      · exact Set.finite_empty.subset fun q hq => hq.1 h
      · exact (finite_primes_place_norm_ne_one hP4 h).subset fun q hq => hq.2
    have hF : (⋃ β, (pairedRowProduct β ∪ ⋃ k, {q : Nat.Primes | placeNorm (some q) (u β k) ≠ 1})).Finite :=
      Set.finite_iUnion fun β => (hOneLeF β).union (Set.finite_iUnion fun k => finite_primes_place_norm_ne_one hP4 (hu0 β k))
    refine ((hF.image some).insert none).subset ?_
    intro w hw
    rw [Function.mem_support] at hw
    rcases w with _ | q
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨q, ?_, rfl⟩
      by_contra hq
      apply hw
      simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or, Set.mem_ofPred_eq] at hq
      obtain ⟨h1, h2⟩ := hq (cidx (some q))
      have hk : ¬ ∃ k, placeNorm (some q) (u (cidx (some q)) k) ≠ 1 := fun ⟨k, hk⟩ => h2 k hk
      rw [hPointwise]
      simp only [Option.elim, hk, ite_false, sub_zero]
      by_cases h0 : coordLevel (cidx (some q)) = 0
      · rw [h0]
        simp [placeNorm]
      · have h3 : placeNorm (some q) (coordLevel (cidx (some q))) = 1 := by
          by_contra h3
          exact h1 ⟨h0, h3⟩
        rw [h3, Real.log_one]
  · rw [finsum_congr hPointwise]
    by_contra hlt
    have hlt' := lt_of_not_ge hlt
    apply hNotSmall
    apply hgate' a b'
    rw [Module.finrank_self, Nat.cast_one, mul_one]
    have : 1 / ((g : ℝ) + 1) * J = J / (g + 1) := by ring
    rw [this]
    refine le_trans hlt'.le (le_of_eq (Eq.trans ?_ hsum.symm))
    congr 1
    funext w
    congr
    funext q
    by_cases h : ∃ k, placeNorm w (u (cidx w) k) ≠ 1 <;> simp only [h, ↓reduceIte]

end ArithmeticCore.V.Main7.Main9
