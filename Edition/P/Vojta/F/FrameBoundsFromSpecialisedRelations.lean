/- Reading edition
Combines algebraic size estimates, specialised polynomial relations, and weighted height
inequalities to derive a frame bound for a lifted growth function.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta.Field
open Fintype (card)

private lemma bounded_mono112 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono112 h hb, hz⟩

private lemma exceptional_mono {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bounded_mono112 h hb, hz⟩

private lemma bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma bounded_rename_of_injective17 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {f : σ → τ}
    (hf : Function.Injective f) (hP : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private lemma bounded_pderiv_two_mul {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ)
    (hP : Bounded2 g P) : Bounded2 (2 * g) (pderiv i P) := by
  classical
  have hmem : ∀ m ∈ (pderiv i P).support, m + Finsupp.single i 1 ∈ P.support := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    exact MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
  have hdeg : ∀ m ∈ (pderiv i P).support, m i + 1 ≤ g := fun m hm ↦ by
    have h := (monomial_le_degreeOf i (hmem m hm)).trans
      ((degreeOf_le_totalDegree P i).trans hP.1)
    simpa using h
  refine ⟨Finset.sup_le fun m hm ↦ ?_, ?_⟩
  · have h := le_totalDegree (hmem m hm)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl] at h
    have := hP.1
    change (m.sum fun _ e ↦ e) ≤ 2 * g
    omega
  · calc ∑ m ∈ (pderiv i P).support, ((pderiv i P).coeff m).natAbs
        ≤ ∑ m ∈ (pderiv i P).support, g * (P.coeff (m + Finsupp.single i 1)).natAbs := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hc : ((m i : ℤ) + 1).natAbs = m i + 1 := by omega
          rw [coeff_pderiv, Int.natAbs_mul, hc, mul_comm]
          exact Nat.mul_le_mul_right _ (hdeg m hm)
      _ = g * ∑ m ∈ (pderiv i P).support.image (· + Finsupp.single i 1), (P.coeff m).natAbs := by
          rw [Finset.mul_sum, Finset.sum_image fun a _ b _ h ↦ add_right_cancel h]
      _ ≤ g * 2 ^ g := by
          refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset fun m hm ↦ ?_).trans hP.2)
          obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hm
          exact hmem m' hm'
      _ ≤ 2 ^ (2 * g) := by
          rw [two_mul, pow_add]
          exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

private lemma le_growth12 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma growth_iterate_mono12 {G : ℕ → ℕ} (hG : Good G) {i j a b : ℕ} (hij : i ≤ j) (hab : a ≤ b) :
    G^[i] a ≤ G^[j] b :=
  (Function.monotone_iterate_of_id_le (le_growth12 hG) hij a).trans (hG.1.iterate j hab)

private lemma add_mul_le_later_iterate {G : ℕ → ℕ} (hG : Good G) {i j b x y : ℕ} (hij : i < j)
    (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[j] b ∧ x * y ≤ G^[j] b := by
  suffices h : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b from
    ⟨h.1.trans (growth_iterate_mono12 hG hij le_rfl), h.2.trans (growth_iterate_mono12 hG hij le_rfl)⟩
  rw [Function.iterate_succ_apply']
  have h1 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 (G^[i] b)
  have h3 := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

private lemma few_optimal_union {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {a b : ℕ}
    {s t : Finset K} (hs : IsAdmissible8 a y s) (ht : IsAdmissible8 b y t) : IsAdmissible8 (a + b) y (s ∪ t) :=
  ⟨(Finset.card_union_le s t).trans (Nat.add_le_add hs.1 ht.1), fun x hx ↦
    (Finset.mem_union.1 hx).elim (fun h ↦ alg_of_size_mono2 (Nat.le_add_right a b) (hs.2 x h))
      fun h ↦ alg_of_size_mono2 (Nat.le_add_left b a) (ht.2 x h)⟩

private lemma few_optimal_image_of_alg_of_size {τ ι K : Type} [Field K] [DecidableEq K] [Fintype ι] {y : τ → K} {a : ℕ}
    (f : ι → K) (hf : ∀ i, AlgOfSize2 a y (f i)) (hc : card ι ≤ a) :
    IsAdmissible8 a y (Finset.univ.image f) :=
  ⟨Finset.card_image_le.trans (by simpa using hc), by simpa using hf⟩

private lemma few_optimal_mono {τ K : Type} [Field K] {y : τ → K} {a b : ℕ} {s : Finset K} (h : a ≤ b)
    (hs : IsAdmissible8 a y s) : IsAdmissible8 b y s :=
  ⟨hs.1.trans h, fun x hx ↦ alg_of_size_mono2 h (hs.2 x hx)⟩

private lemma val_eq_phi_of_mem11 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : K}
    (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [RationalPoint2.val, h]

private lemma val_one2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem11 z (one_mem z.A)]
  exact map_one z.φ

private lemma val_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem11 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma val_mul_of_mem4 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_phi_of_mem11 z (mul_mem hx hy), val_eq_phi_of_mem11 z hx, val_eq_phi_of_mem11 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma val_ne_zero_and_val_inv_of_mem {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : K} (hy : y ∈ z.A)
    (hi : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := val_mul_of_mem4 z hy hi
  rw [mul_inv_cancel₀ h0, val_one2] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

private lemma val_sum_of_mem5 {K F ι : Type} [Field K] [Field F] [Fintype ι] (z : RationalPoint2 K F) (f : ι → K)
    (hf : ∀ i, f i ∈ z.A) : z.val (∑ i, f i) = ∑ i, z.val (f i) := by
  rw [val_eq_phi_of_mem11 z (sum_mem fun i _ ↦ hf i)]
  have h : (⟨∑ i, f i, sum_mem fun i _ ↦ hf i⟩ : z.A) = ∑ i, ⟨f i, hf i⟩ := Subtype.ext (by simp)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (val_eq_phi_of_mem11 z (hf i)).symm

private lemma aeval_mem_and_val_aeval23 {ι K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set wSub : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval wSub P : K) = aeval w P := comp_aeval_apply wSub z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval wSub P) = aeval (fun l ↦ z.φ (wSub l)) P :=
    comp_aeval_apply wSub z.φ.toIntAlgHom P
  refine ⟨h1 ▸ (aeval wSub P).2, ?_⟩
  rw [← h1, val_eq_phi_of_mem11 z (aeval wSub P).2]
  exact h2.trans (congrArg (aeval · P) (funext fun l ↦ (val_eq_phi_of_mem11 z (hw l)).symm))

private lemma val_det_of_mem2 {K F ι : Type} [Field K] [Field F] [Fintype ι] [DecidableEq ι]
    (z : RationalPoint2 K F) (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  set matSub : Matrix ι ι z.A := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have h1 : (matSub.det : K) = M.det :=
    (RingHom.map_det z.A.subtype matSub).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ rfl))
  rw [← h1, val_eq_phi_of_mem11 z matSub.det.2]
  refine (RingHom.map_det z.φ matSub).trans ?_
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (val_eq_phi_of_mem11 z (hM i j)).symm)

private lemma derivation_aeval_eq_sum_pderiv20 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) =
        aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) =
        Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

private lemma frame_bound_of_specialised_relations {e : ℕ → ℕ} {constantLift : ℕ → ℕ → ℕ} (hF : TangentMinorHeightBound e constantLift) (P : Pair)
    (T : Fin P.n → Fin (P.M + 1)) (hD : IsAdmissiblePair2 P T) {B : Type} [Fintype B]
    (u : B → Fin P.n → P.K) (ArithmeticCompatibleForms : B × Fin P.n → MvPolynomial (Option (Fin P.n)) ℤ) (equalityExponent : ℕ)
    (hcard : P.n + card B * P.n ≤ equalityExponent) (hb : ∀ p, Bounded2 equalityExponent (ArithmeticCompatibleForms p))
    (h0 : ∀ p, aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (ArithmeticCompatibleForms p) = 0)
    {F : Type} [Field F] [NumberField F] (z : RationalPoint2 P.K F) (hxA : ∀ t, P.x (T t) ∈ z.A)
    (hUAux : ∀ β i, u β i ∈ z.A) (hInvUMem : ∀ β i, (u β i)⁻¹ ∈ z.A)
    (hdBound : ∀ s β i, P.shiftDerivation s (u β i) ∈ z.A) (hIndexJ : ∀ β, z.val (P.logJacobian2 (u β)) ≠ 0)
    (hq : ∀ p, z.val (aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (ArithmeticCompatibleForms p))) ≠ 0) :
    Exceptional2 (e equalityExponent) (fun i ↦ z.val (P.x (T i))) ∨ ∀ a b,
      placeLogSum (fun β ↦ z.val (P.logJacobian2 (u β))) (fun β i ↦ z.val (u β i)) a b ≤
        (1 / (equalityExponent + 1) : ℝ) * (∑ t, logHeight₁ (z.val (P.x (T t))) +
          ∑ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2))) +
        constantLift equalityExponent (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h ↦ hIndexJ β (by
    have h' : P.logJacobian2 (u β) = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h]
    rw [h', val_zero2])
  set Y : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t ↦ P.x (T t)) fun p ↦ u p.1 p.2 with hY
  have hYMem : ∀ l, Y l ∈ z.A := fun l ↦ by
    cases l with
    | inl t => exact hxA _
    | inr p => exact hUAux _ _
  have hShiftYMem : ∀ s l, P.shiftDerivation s (Y l) ∈ z.A := fun s l ↦ by
    cases l with
    | inl t =>
      change P.shiftDerivation s (P.x (T t)) ∈ z.A
      rw [hD t s]
      split_ifs
      exacts [one_mem _, zero_mem _]
    | inr p => exact hdBound s p.1 p.2
  let emb : B × Fin P.n → Option (Fin P.n) → Fin P.n ⊕ B × Fin P.n := fun p o ↦
    o.elim (.inr p) .inl
  have hEmbedding : ∀ p, Function.Injective (emb p) := by
    intro p a b h
    cases a <;> cases b <;> simp_all [emb]
  have hAction2 : ∀ p, Y ∘ emb p = fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T) := fun p ↦
    funext fun o ↦ by cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p ↦ rename (emb p) (ArithmeticCompatibleForms p)
  have hRhoPos : ∀ p, aeval Y (ρ p) = 0 := fun p ↦ by
    change aeval Y (rename (emb p) (ArithmeticCompatibleForms p)) = 0
    rw [aeval_rename, hAction2]
    exact h0 p
  let X : Fin P.n ⊕ B × Fin P.n → F := fun l ↦ z.val (Y l)
  let v : Fin P.n → Fin P.n ⊕ B × Fin P.n → F := fun s l ↦ z.val (P.shiftDerivation s (Y l))
  have htan : IsTangentData ρ X v := by
    refine ⟨fun p ↦ ?_, ?_, fun s t ↦ ?_, fun s p ↦ ?_⟩
    · exact (aeval_mem_and_val_aeval23 z Y hYMem (ρ p)).2.symm.trans (by rw [hRhoPos, val_zero2])
    · have hdiag : (Matrix.of fun p p' ↦ aeval X (pderiv (Sum.inr p') (ρ p))) =
          Matrix.diagonal fun p ↦
            z.val (aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (ArithmeticCompatibleForms p))) := by
        ext p p'
        rw [Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h
        · subst h
          change aeval X (pderiv (emb p none) (rename (emb p) (ArithmeticCompatibleForms p))) = _
          rw [pderiv_rename (hEmbedding p)]
          exact (aeval_mem_and_val_aeval23 z Y hYMem _).2.symm.trans (congrArg z.val (by rw [aeval_rename, hAction2]))
        · have h' : Sum.inr p' ∉ (rename (emb p) (ArithmeticCompatibleForms p)).vars := fun hWitness ↦ by
            obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hWitness)
            cases o with
            | none => exact h (Sum.inr_injective ho)
            | some t => exact Sum.inl_ne_inr ho
          change aeval X (pderiv (Sum.inr p') (rename (emb p) (ArithmeticCompatibleForms p))) = 0
          rw [pderiv_eq_zero_of_notMem_vars h', map_zero]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun p _ ↦ hq p
    · change z.val (P.shiftDerivation s (P.x (T t))) = _
      rw [hD t s]
      by_cases h : s = t
      · subst h
        simp [val_one2]
      · simp [h, Ne.symm h, val_zero2]
    · have hch := derivation_aeval_eq_sum_pderiv20 (P.shiftDerivation s) Y (ρ p)
      rw [hRhoPos, map_zero] at hch
      rw [← val_zero2 z, hch, val_sum_of_mem5 z _ fun l ↦ mul_mem (aeval_mem_and_val_aeval23 z Y hYMem _).1 (hShiftYMem s l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [val_mul_of_mem4 z (aeval_mem_and_val_aeval23 z Y hYMem _).1 (hShiftYMem s l), (aeval_mem_and_val_aeval23 z Y hYMem _).2]
      exact mul_comm _ _
  have hJac : ∀ β, tangentLogMinor X v (fun s ↦ Sum.inr (β, s)) = z.val (P.logJacobian2 (u β)) := by
    intro β
    change (Matrix.of fun s t ↦ z.val (P.shiftDerivation s (u β t)) / z.val (u β t)).det = _
    rw [Pair.logJacobian2, val_det_of_mem2 z _ fun i j ↦ ?_]
    · conv_rhs => rw [← Matrix.det_transpose]
      congr 1
      ext s t
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, val_mul_of_mem4 z (hdBound s β t) (hInvUMem β t),
        (val_ne_zero_and_val_inv_of_mem z (hUAux β t) (hInvUMem β t) (hu0 β t)).2]
    · rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (hdBound j β i) (hInvUMem β i)
  have hsum : ∑ l, logHeight₁ (X l) = ∑ t, logHeight₁ (z.val (P.x (T t))) +
      ∑ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2)) := Fintype.sum_sum_type _
  rcases hF equalityExponent (Fin P.n) (B × Fin P.n) ρ (by simpa using hcard)
    (fun p ↦ bounded_rename_of_injective17 (hEmbedding p) (hb p)) F X v htan with hex | hBounds2
  · exact Or.inl hex
  · refine Or.inr fun a b ↦ ?_
    have h := hBounds2 (fun w s ↦ Sum.inr (a w, s)) (fun w s ↦ Sum.inr (b w, s))
      (fun w ↦ by rw [hJac]; exact hIndexJ _) (fun w ↦ by rw [hJac]; exact hIndexJ _)
    have hFrameEstimate : placeLogSum (tangentLogMinor X v) (fun I s ↦ X (I s)) (fun w s ↦ Sum.inr (a w, s))
        (fun w s ↦ Sum.inr (b w, s)) =
        placeLogSum (fun β ↦ z.val (P.logJacobian2 (u β))) (fun β i ↦ z.val (u β i)) a b := by
      simp only [placeLogSum, hJac]
      rfl
    rw [← hFrameEstimate, ← hsum]
    exact h

private lemma scaled_sum_add_error_le {σ ι : Type} [Fintype σ] [Fintype ι] (a : σ → ℝ) (b : ι → ℝ)
    {H d c m L C D : ℝ} {g equalityExponent : ℕ} (ha : ∀ t, a t ≤ H) (hb : ∀ p, b p ≤ c * (d + m * H))
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hc : 0 ≤ c) (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hK : (card σ + card ι * c * m) * (g + 1) ≤ equalityExponent + 1) (hC : d + C ≤ D) :
    (1 / (equalityExponent + 1) : ℝ) * (∑ t, a t + ∑ p, b p) + C * (1 + L) ≤
      (1 / (g + 1) : ℝ) * H + D * (1 + L) := by
  have h1 : ∑ t, a t ≤ card σ * H := by
    calc ∑ t, a t ≤ ∑ _t : σ, H := Finset.sum_le_sum fun t _ ↦ ha t
      _ = card σ * H := by simp
  have h2 : ∑ p, b p ≤ card ι * (c * m * (d + H)) := by
    calc ∑ p, b p ≤ ∑ _p : ι, c * m * (d + H) := Finset.sum_le_sum fun p _ ↦ (hb p).trans
          (by nlinarith [mul_le_mul_of_nonneg_left hm (mul_nonneg hc hd),
            mul_le_mul_of_nonneg_left hm (mul_nonneg hc hH)])
      _ = card ι * (c * m * (d + H)) := by simp
  have hS : ∑ t, a t + ∑ p, b p ≤ (card σ + card ι * c * m) * (d + H) := by
    have : (card σ : ℝ) * H ≤ card σ * (d + H) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    nlinarith
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hgs : (0 : ℝ) < equalityExponent + 1 := by positivity
  have h3 : (1 / (equalityExponent + 1) : ℝ) * (∑ t, a t + ∑ p, b p) ≤ (1 / (g + 1) : ℝ) * (d + H) := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hgs hg]
    have hHLe : 0 ≤ d + H := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hK hHLe]
  have h4 : (1 / (g + 1) : ℝ) * d ≤ d * (1 + L) := by
    rw [one_div_mul_eq_div]
    exact (div_le_self hd (by linarith)).trans (by nlinarith)
  have h5 : (d + C) * (1 + L) ≤ D * (1 + L) := mul_le_mul_of_nonneg_right hC (by linarith)
  nlinarith

theorem specialised_frame_bound_of_estimates : SpecializedJacobianOfTangentBound := by
  classical
  intro G G' hL hS hR hF g P T B _ u hP hD hB hu hIndexJ
  obtain ⟨hMAux8, hBallMem, -, -, -, -, hInvLe, hScoreEq, -⟩ := hS
  have hG := hL.1
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have hgLe : g + 1 ≤ G g := by
    have h1 : (g + 2) ^ 1 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    simp only [pow_one] at h1
    omega
  have hM : P.M + 1 ≤ G^[1] g := by have := hP.1; change _ ≤ G g; omega
  have hn1 : P.n ≤ G^[1] g := hn.trans hM
  have hB1 : card B ≤ G^[1] g := hB.trans (le_growth12 hG g)
  have hg1 : g + 1 ≤ G^[1] g := hgLe
  have lv : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h ↦ growth_iterate_mono12 hG h le_rfl
  have hx : ∀ b, AlgOfSize2 g E.y (P.x b) := hP.2.2.1
  obtain ⟨-, -, -, -, -, hcBound⟩ := hMAux8 E g (P.x 0) (P.x 0) (hx 0) (hx 0)
  have hu1 : ∀ β i, AlgOfSize2 (G g) E.y (u β i) := fun β i ↦
    (hBallMem E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hdy : ∀ s t, AlgOfSize2 (G g) E.y (P.shiftDerivation s (E.y t)) := fun s t ↦ by
    change AlgOfSize2 (G g) E.y (P.shiftDerivation s (P.x (T t)))
    rw [hD t s]
    split_ifs
    · simpa using hcBound 1 (by simpa using Nat.one_le_two_pow)
    · simpa using hcBound 0 (by simp)
  have hdu : ∀ s β i, AlgOfSize2 (G (G g)) E.y (P.shiftDerivation s (u β i)) := fun s β i ↦
    hScoreEq E (G g) (P.shiftDerivation s) (u β i) ⟨by change card (Fin P.n) ≤ G g; simpa using hn1,
      by change card (Fin P.n) ≤ G g; simpa using hn1, hdy s⟩ (hu1 β i)
  have hui : ∀ β i, AlgOfSize2 (G (G g)) E.y (u β i)⁻¹ := fun β i ↦
    (hMAux8 E (G g) _ _ (hu1 β i) (hu1 β i)).2.2.2.1
  have hEntryBound : ∀ β i s, AlgOfSize2 (G (G (G g))) E.y (P.shiftDerivation s (u β i) / u β i) := fun β i s ↦ by
    rw [div_eq_mul_inv]
    exact (hMAux8 E (G (G g)) _ _ (hdu s β i) (hui β i)).2.1
  have hJs : ∀ β, AlgOfSize2 (G (G (G (G g)))) E.y (P.logJacobian2 (u β)) := fun β ↦
    (hBallMem E (G (G (G g))) (Fin P.n)).2 _ (by simpa using hn1.trans (lv (by norm_num : 1 ≤ 3)))
      fun i s ↦ hEntryBound β i s
  have hJi : ∀ β, AlgOfSize2 (G (G (G (G (G g))))) E.y (P.logJacobian2 (u β))⁻¹ := fun β ↦
    (hMAux8 E _ _ _ (hJs β) (hJs β)).2.2.2.1
  choose ArithmeticCompatibleForms hPb hP0 hPrimeBound using fun p : B × Fin P.n ↦ hInvLe E (G g) (u p.1 p.2) (hu1 p.1 p.2)
  set q : B × Fin P.n → P.K := fun p ↦
    aeval (fun o : Option (Fin P.n) ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (ArithmeticCompatibleForms p)) with hq
  have hqs : ∀ p, AlgOfSize2 (G (G (G (G g)))) E.y (q p) := by
    intro p
    have hw : ∀ o : Option (Fin P.n),
        AlgOfSize2 (G (G (G g))) E.y (o.elim (u p.1 p.2) (P.x ∘ T)) := by
      intro o
      have h13 := growth_iterate_mono12 hG (by norm_num : 1 ≤ 3) (le_refl g)
      cases o with
      | none => exact alg_of_size_mono2 h13 (hu1 p.1 p.2)
      | some t =>
        exact alg_of_size_mono2 h13 ((hMAux8 E g (P.x 0) (P.x 0) (hx 0) (hx 0)).2.2.2.2.1 t)
    refine (hBallMem E _ (Option (Fin P.n))).1 _ (q p) hw ⟨pderiv none (ArithmeticCompatibleForms p), 1, ?_, bounded_one _,
      by simp, by simp [hq]⟩
    refine bounded_mono112 ?_ (bounded_pderiv_two_mul none (hPb p))
    have h := (add_mul_le_later_iterate hG (i := 2) (j := 3) (b := g) (by norm_num) le_rfl le_rfl).1
    change 2 * G^[2] g ≤ G^[3] g
    omega
  have hq5 : ∀ p, AlgOfSize2 (G (G (G (G (G g))))) E.y (q p)⁻¹ := fun p ↦
    (hMAux8 E _ _ _ (hqs p) (hqs p)).2.2.2.1
  have hB3 : card B * P.n ≤ G^[1] g := by
    change _ ≤ G g
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 g
    have h3 := Nat.mul_le_mul hB (hn.trans (show P.M + 1 ≤ g + 1 by have := hP.1; omega))
    nlinarith
  obtain ⟨mappedFamily, hMappedMem, hH⟩ := hR E (G g) (Fin (P.M + 1)) P.x
    (Finset.univ.image fun p : B × Fin P.n ↦ u p.1 p.2)
    ⟨by change card (Fin P.n) ≤ G g; simpa using hn1, by simpa using hM,
      fun l ↦ alg_of_size_mono2 (le_growth12 hG g) (hx l)⟩
    (few_optimal_image_of_alg_of_size _ (fun p ↦ hu1 p.1 p.2) (by simpa using hB3))
    (fun f _ ↦ by rw [show gen P.x = ⊤ from P.auxProof]; exact IntermediateField.mem_top)
  let extra : Fin (P.M + 1) ⊕ (B × Fin P.n) ⊕ (B × Fin P.n) ⊕ (Fin P.n × B × Fin P.n) ⊕ B ⊕ B ⊕
      (B × Fin P.n) ⊕ (B × Fin P.n) → P.K :=
    Sum.elim P.x <| Sum.elim (fun p ↦ u p.1 p.2) <| Sum.elim (fun p ↦ (u p.1 p.2)⁻¹) <|
      Sum.elim (fun p ↦ P.shiftDerivation p.1 (u p.2.1 p.2.2)) <| Sum.elim (fun β ↦ P.logJacobian2 (u β)) <|
      Sum.elim (fun β ↦ (P.logJacobian2 (u β))⁻¹) <| Sum.elim q fun p ↦ (q p)⁻¹
  have hN : ∀ k ≤ 5, G^[k] g ≤ G^[5] g := fun k hk ↦ lv hk
  have hLimit4 : ∀ k, AlgOfSize2 (G^[5] g) E.y (extra k) := by
    rintro (b | p | p | p | β | β | p | p)
    · exact alg_of_size_mono2 ((le_growth12 hG g).trans (hN 1 (by norm_num))) (hx b)
    · exact alg_of_size_mono2 (hN 1 (by norm_num)) (hu1 p.1 p.2)
    · exact alg_of_size_mono2 (hN 2 (by norm_num)) (hui p.1 p.2)
    · exact alg_of_size_mono2 (hN 2 (by norm_num)) (hdu p.1 p.2.1 p.2.2)
    · exact alg_of_size_mono2 (hN 4 (by norm_num)) (hJs β)
    · exact hJi β
    · exact alg_of_size_mono2 (hN 4 (by norm_num)) (hqs p)
    · exact hq5 p
  have hcard : card (Fin (P.M + 1) ⊕ (B × Fin P.n) ⊕ (B × Fin P.n) ⊕ (Fin P.n × B × Fin P.n) ⊕ B ⊕
      B ⊕ (B × Fin P.n) ⊕ (B × Fin P.n)) ≤ G^[5] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hAuxBound : 8 ≤ G^[2] g := by
      have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := hG.2 (G g)
      change 8 ≤ G (G g)
      nlinarith
    have h2 : card B * P.n ≤ G^[2] g := hB3.trans (lv (i := 1) (j := 2) (by norm_num))
    have h3 : P.n * (card B * P.n) ≤ G^[2] g :=
      (add_mul_le_later_iterate hG (i := 1) (j := 2) (by norm_num) hn1 hB3).2
    have h4 := (add_mul_le_later_iterate hG (i := 2) (j := 3) (by norm_num) hAuxBound (le_refl (G^[2] g))).2
    have h5 : P.M + 1 ≤ G^[2] g := hM.trans (lv (by norm_num))
    have h6 : card B ≤ G^[2] g := hB1.trans (lv (by norm_num))
    have h7 := hN 3 (by norm_num)
    omega
  refine ⟨mappedFamily ∪ Finset.univ.image extra, few_optimal_mono ?_ (few_optimal_union (few_optimal_mono (hN 2 (by norm_num)) hMappedMem)
    (few_optimal_image_of_alg_of_size extra hLimit4 hcard)), ?_⟩
  · exact (add_mul_le_later_iterate hG (i := 5) (j := 6) (by norm_num) le_rfl le_rfl).1.trans
      ((lv (by norm_num : 6 ≤ 99)).trans (hL.2 g))
  intro F _ _ z hz
  have hE : ∀ k, extra k ∈ z.A := fun k ↦
    hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hxA : ∀ b, P.x b ∈ z.A := fun b ↦ hE (.inl b)
  have hExists5 : ∀ β, P.logJacobian2 (u β) ∈ z.A := fun β ↦ hE (.inr (.inr (.inr (.inr (.inl β)))))
  have hJacobianInvMem2 : ∀ β, (P.logJacobian2 (u β))⁻¹ ∈ z.A := fun β ↦
    hE (.inr (.inr (.inr (.inr (.inr (.inl β))))))
  have hProduct : ∀ p, q p ∈ z.A := fun p ↦ hE (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))
  have hQInvMem : ∀ p, (q p)⁻¹ ∈ z.A := fun p ↦
    hE (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))
  have hx1 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ logHeight fun i ↦ z.val (P.x i) := by
    intro b
    have h : ![z.val (P.x b), 1] = (fun i ↦ z.val (P.x i)) ∘ ![b, 0] := by
      ext k
      fin_cases k
      · rfl
      · simp [P.x_zero, val_one2]
    rw [logHeight₁_eq_logHeight, h]
    exact logHeight_comp_le _ _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hu2 : ∀ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2)) ≤
      G (G g) * (finrank ℚ F + ((P.M + 1 : ℕ) : ℝ) * logHeight fun i ↦ z.val (P.x i)) := by
    intro p
    have h := hH F z (fun f hf ↦ hz f (Finset.mem_union_left _ hf)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have hs : ∑ l, ht (z.val (P.x l)) ≤
        ((P.M + 1 : ℕ) : ℝ) * ((logHeight fun i ↦ z.val (P.x i)) / finrank ℚ F) := by
      calc ∑ l, ht (z.val (P.x l))
          ≤ ∑ _l : Fin (P.M + 1), (logHeight fun i ↦ z.val (P.x i)) / finrank ℚ F :=
            Finset.sum_le_sum fun l _ ↦ div_le_div_of_nonneg_right (hx1 l) hd.le
        _ = _ := by simp
    have e1 : logHeight₁ (z.val (u p.1 p.2)) = ht (z.val (u p.1 p.2)) * finrank ℚ F := by
      rw [ht, div_mul_cancel₀ _ hd.ne']
    rw [e1]
    calc ht (z.val (u p.1 p.2)) * finrank ℚ F
        ≤ G (G g) * (1 + ((P.M + 1 : ℕ) : ℝ) * ((logHeight fun i ↦ z.val (P.x i)) /
            finrank ℚ F)) * finrank ℚ F :=
          mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left (by linarith)
            (Nat.cast_nonneg _))) hd.le
      _ = _ := by field_simp
  have hLBound : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hK : (P.n + card B * P.n * G (G g) * (P.M + 1)) * (g + 1) ≤ G^[6] g := by
    have h1 := (add_mul_le_later_iterate hG (i := 2) (j := 3) (by norm_num)
      (hB3.trans (lv (by norm_num : 1 ≤ 2))) (le_refl (G^[2] g))).2
    have h2 := (add_mul_le_later_iterate hG (i := 3) (j := 4) (by norm_num) h1
      (hM.trans (lv (by norm_num : 1 ≤ 3)))).2
    have h3 := (add_mul_le_later_iterate hG (i := 4) (j := 5) (by norm_num)
      (hn1.trans (lv (by norm_num : 1 ≤ 4))) h2).1
    have h4 := (add_mul_le_later_iterate hG (i := 5) (j := 6) (by norm_num) h3
      (hg1.trans (lv (by norm_num : 1 ≤ 5)))).2
    exact h4
  have hcs : P.n + card B * P.n ≤ G^[6] g := by
    have := (add_mul_le_later_iterate hG (i := 1) (j := 6) (by norm_num) hn1 hB3).1
    exact this
  have hC : ∀ d, d + growthValue G (G^[6] g) d ≤ G' (g + d) := by
    intro d
    have h1 : G^[6] g + d ≤ G^[7] (g + d) := (add_mul_le_later_iterate hG (i := 6) (j := 7) (by norm_num)
      (growth_iterate_mono12 hG le_rfl (by omega)) (growth_iterate_mono12 hG (Nat.zero_le 6) (by omega))).1
    have h2 : G (G^[6] g + d) ≤ G^[8] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 h1
    have h3 := (add_mul_le_later_iterate hG (i := 8) (j := 9) (by norm_num)
      (growth_iterate_mono12 hG (a := d) (Nat.zero_le 8) (by omega)) h2).1
    exact h3.trans ((growth_iterate_mono12 hG (by norm_num : 9 ≤ 99) le_rfl).trans (hL.2 _))
  rcases frame_bound_of_specialised_relations hF P T hD u ArithmeticCompatibleForms (G^[6] g) hcs
    (fun p ↦ bounded_mono112 (lv (by norm_num : 2 ≤ 6)) (hPb p)) hP0 z (fun t ↦ hxA _)
    (fun β i ↦ hE (.inr (.inl (β, i)))) (fun β i ↦ hE (.inr (.inr (.inl (β, i)))))
    (fun s β i ↦ hE (.inr (.inr (.inr (.inl (s, β, i))))))
    (fun β ↦ (val_ne_zero_and_val_inv_of_mem z (hExists5 β) (hJacobianInvMem2 β) (hIndexJ β)).1)
    (fun p ↦ (val_ne_zero_and_val_inv_of_mem z (hProduct p) (hQInvMem p) (hPrimeBound p)).1) with hex | hBounds2
  · refine Or.inl (exceptional_mono ?_ hex)
    rw [← Function.iterate_succ_apply' G 6 g]
    exact (lv (by norm_num : 7 ≤ 99)).trans (hL.2 g)
  · refine Or.inr fun a b ↦ (hBounds2 a b).trans ?_
    refine scaled_sum_add_error_le _ _ (fun t ↦ hx1 _) hu2 (logHeight_nonneg _) hd.le (Nat.cast_nonneg _)
      (by norm_num) hLBound ?_ (by exact_mod_cast hC (finrank ℚ F))
    simp only [Fintype.card_fin, Fintype.card_prod]
    exact_mod_cast hK.trans (Nat.le_succ _)

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
