/- Reading edition
Uses the weighted perturbation chain rule and a restricted Jacobian right inverse to
improve approximate Witt solutions by one weight at each step.
-/

module
public import P.Vojta.W.WeightedWittPerturbationHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement)

variable {p : ℕ} {m : ℕ}

section RationalPairAbove

private lemma rational_pair_above_zero {ι S : Type} [CommRing S] (w : ℕ) :
    RationalPairAbove p m w (0 : CoordPolynomial S fun _ : ι => m + 1) := by
  intro a ha; simp at ha

private lemma rational_pair_above_of_le {ι S : Type} [CommRing S] {w w' : ℕ} (h : w' ≤ w)
    {P : CoordPolynomial S fun _ : ι => m + 1} (hP : RationalPairAbove p m w P) : RationalPairAbove p m w' P :=
  fun a ha => h.trans (hP a ha)

private lemma rational_pair_above_add {ι S : Type} [CommRing S] {w : ℕ} {P Q : CoordPolynomial S fun _ : ι => m + 1}
    (hP : RationalPairAbove p m w P) (hQ : RationalPairAbove p m w Q) : RationalPairAbove p m w (P + Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h | h
  exacts [hP a h, hQ a h]

private lemma rational_pair_above_neg {ι S : Type} [CommRing S] {w : ℕ} {P : CoordPolynomial S fun _ : ι => m + 1}
    (hP : RationalPairAbove p m w P) : RationalPairAbove p m w (-P) := by
  intro a ha; rw [support_neg] at ha; exact hP a ha

private lemma rational_pair_above_sub {ι S : Type} [CommRing S] {w : ℕ} {P Q : CoordPolynomial S fun _ : ι => m + 1}
    (hP : RationalPairAbove p m w P) (hQ : RationalPairAbove p m w Q) : RationalPairAbove p m w (P - Q) := by
  rw [sub_eq_add_neg]; exact rational_pair_above_add hP (rational_pair_above_neg hQ)

private lemma rational_pair_above_mul {ι S : Type} [CommRing S] {w w' : ℕ} {P Q : CoordPolynomial S fun _ : ι => m + 1}
    (hP : RationalPairAbove p m w P) (hQ : RationalPairAbove p m w' Q) : RationalPairAbove p m (w + w') (P * Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact Nat.add_le_add (hP b hb) (hQ c hc)

private lemma rational_pair_above_mul_left {ι S : Type} [CommRing S] {w : ℕ} (P : CoordPolynomial S fun _ : ι => m + 1)
    {Q : CoordPolynomial S fun _ : ι => m + 1} (hQ : RationalPairAbove p m w Q) : RationalPairAbove p m w (P * Q) := by
  simpa using rational_pair_above_mul (w := 0) (fun a _ => Nat.zero_le _) hQ

private lemma rational_pair_above_sum {ι S γ : Type} [CommRing S] {w : ℕ} (s : Finset γ)
    (f : γ → CoordPolynomial S fun _ : ι => m + 1) (h : ∀ k ∈ s, RationalPairAbove p m w (f k)) :
    RationalPairAbove p m w (∑ k ∈ s, f k) :=
  Finset.sum_induction f (RationalPairAbove p m w) (fun _ _ => rational_pair_above_add) (rational_pair_above_zero w) h

private lemma rational_pair_above_pow {ι S : Type} [CommRing S] {w : ℕ} {P : CoordPolynomial S fun _ : ι => m + 1}
    (hP : RationalPairAbove p m w P) (k : ℕ) : RationalPairAbove p m (k * w) (P ^ k) := by
  induction k with
  | zero => intro a _; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact rational_pair_above_mul ih hP

private lemma rational_pair_above_prod {ι S γ : Type} [CommRing S] (s : Finset γ) (w : γ → ℕ)
    (f : γ → CoordPolynomial S fun _ : ι => m + 1) (h : ∀ k ∈ s, RationalPairAbove p m (w k) (f k)) :
    RationalPairAbove p m (∑ k ∈ s, w k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro a _; simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    exact rational_pair_above_mul (h k (Finset.mem_insert_self k s))
      (ih fun k' hk' => h k' (Finset.mem_insert_of_mem hk'))

private lemma perturbation_weight_eq_sum_support {ι : Type} (a : CoordIndex (fun _ : ι => m + 1) →₀ ℕ) :
    Finsupp.weight (fun v : CoordIndex (fun _ : ι => m + 1) => wittLevelWeight p m v.1.2) a =
      ∑ v ∈ a.support, a v * wittLevelWeight p m v.1.2 := by
  rw [Finsupp.weight_apply, Finsupp.sum]; rfl

private lemma perturbation_weight_pos [Fact p.Prime] {j : ℕ} (hj : j < m + 1) : 0 < wittLevelWeight p m j :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by omega)

private lemma rational_pair_above_X {ι S : Type} [CommRing S] (v : CoordIndex fun _ : ι => m + 1) :
    RationalPairAbove p m (wittLevelWeight p m v.1.2) (X v : CoordPolynomial S fun _ : ι => m + 1) := by
  classical
  intro a ha
  have ha' := support_monomial_subset (s := Finsupp.single v 1) (a := (1 : S)) ha
  rw [Finset.mem_singleton] at ha'
  subst ha'
  simp [perturbation_weight_eq_sum_support]

private lemma rational_pair_above_one_of_constant_zero [Fact p.Prime] {ι S : Type} [CommRing S] {P : CoordPolynomial S fun _ : ι => m + 1}
    (h : constantCoeff P = 0) : RationalPairAbove p m 1 P := by
  classical
  intro a ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_support_iff] at ha
    exact ha (by rw [← h, constantCoeff_eq])
  obtain ⟨v, hWitness⟩ := Finsupp.ne_iff.mp ha0
  have hv' : v ∈ a.support := Finsupp.mem_support_iff.mpr hWitness
  rw [perturbation_weight_eq_sum_support]
  refine le_trans ?_ (Finset.single_le_sum (f := fun v => a v * wittLevelWeight p m v.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hWitness (perturbation_weight_pos v.2).ne')

private lemma rational_pair_above_linear_subst_X {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : CoordIndex fun _ : ι => m + 1) : RationalPairAbove p m (wittLevelWeight p m v.1.2) (ratio_scalar_descends p m J (X v)) := by
  rw [ratio_scalar_descends, aeval_X]
  exact rational_pair_above_sum _ _ fun k _ => rational_pair_above_mul_left _ (rational_pair_above_X (S := S) ⟨(k, v.1.2), v.2⟩)

private lemma rational_pair_above_eval_two_of_pos {κ₁ ι S A : Type} [CommRing S] [CommRing A]
    (φ : A →+* CoordPolynomial S fun _ : ι => m + 1) (g : CoordIndex (fun _ : κ₁ => m + 1) → CoordPolynomial S fun _ : ι => m + 1)
    (s : ℕ) (hg : ∀ v, RationalPairAbove p m (wittLevelWeight p m v.1.2 + s) (g v)) {w : ℕ} (hw : 0 < w)
    {P : CoordPolynomial A fun _ : κ₁ => m + 1} (hP : RationalPairAbove p m w P) : RationalPairAbove p m (w + s) (eval₂ φ g P) := by
  classical
  rw [P.as_sum, eval₂_sum]
  refine rational_pair_above_sum _ _ fun d hd => ?_
  rw [eval₂_monomial]
  refine rational_pair_above_mul_left _ ?_
  have hDegreeSpec := hP d hd
  have hDNeZero : d ≠ 0 := by rintro rfl; simp at hDegreeSpec; omega
  obtain ⟨v0, hMemSupport⟩ := Finsupp.support_nonempty_iff.mpr hDNeZero
  rw [Finsupp.prod]
  refine rational_pair_above_of_le ?_ (rational_pair_above_prod d.support (fun v => d v * (wittLevelWeight p m v.1.2 + s))
    (fun v => g v ^ d v) fun v _ => rational_pair_above_pow (hg v) (d v))
  have h1 : s ≤ ∑ v ∈ d.support, d v * s :=
    le_trans (Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hMemSupport)))
      (Finset.single_le_sum (f := fun v => d v * s) (fun _ _ => Nat.zero_le _) hMemSupport)
  rw [perturbation_weight_eq_sum_support] at hDegreeSpec
  simp only [mul_add, Finset.sum_add_distrib]
  omega

end RationalPairAbove

section Witt
variable [Fact p.Prime]

private lemma truncate_succ_eq_of_coeff_eq {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : ∀ i ≤ j, a.coeff i = a'.coeff i) :
    WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a' := by
  ext i; simp only [WittVector.coeff_truncate]; exact h i (by omega)

private lemma coeff_eq_of_truncate_succ_eq {R : Type} [CommRing R] {a a' : WittVector p R} {j : ℕ}
    (h : WittVector.truncate (j + 1) a = WittVector.truncate (j + 1) a') :
    a.coeff j = a'.coeff j := by
  have := congrArg (fun z => TruncatedWittVector.coeff ⟨j, Nat.lt_succ_self j⟩ z) h
  simpa [WittVector.coeff_truncate] using this

private lemma sub_coeff_eq_of_coeff_eq_zero {R : Type} [CommRing R] (a b : WittVector p R) {j : ℕ}
    (h : ∀ i ≤ j, b.coeff i = 0) : (a - b).coeff j = a.coeff j := by
  apply coeff_eq_of_truncate_succ_eq
  have hb : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) 0 :=
    truncate_succ_eq_of_coeff_eq fun i hi => by rw [h i hi, WittVector.zero_coeff]
  rw [map_sub, hb, map_zero, sub_zero]

omit [Fact p.Prime] in
private lemma witt_variables_coeff_eq_X2 {ι S : Type} [CommRing S] (k : ι) {j : ℕ} (hj : j < m + 1) :
    (wittVariables p (fun _ : ι => m + 1) S k).coeff j = X ⟨(k, j), hj⟩ := by
  simp [wittVariables, WittVector.coeff_mk, show j ≤ m by omega]

private lemma eval_coeff_zero_eq_eval_two {ι S : Type} [CommRing S] (x : ι → WittVector p S)
    (f : MvPolynomial ι (WittVector p S)) :
    (eval x f).coeff 0 = eval₂ WittVector.constantCoeff (fun l => (x l).coeff 0) f := by
  change WittVector.constantCoeff (eval₂ (RingHom.id _) x f) = _
  rw [eval₂_comp_left]; rfl

end Witt

section Newton
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

omit [Fact p.Prime] in
private lemma constant_coeff_eq_zero_of_pos_weight {ι S : Type} [CommRing S] {w : ℕ} (hw : 0 < w)
    {P : CoordPolynomial S fun _ : ι => m + 1} (h : RationalPairAbove p m w P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra h'
  have := h 0 (mem_support_iff.mpr h')
  simp at this
  omega

private lemma rational_pair_above_add_coeff_error (hPrime11 : PerturbationStabilityStatement) {κ : Type} (s : ℕ)
    (a b : WittVector p (CoordPolynomial Ω fun _ : κ => m + 1))
    (ha : ∀ j ≤ m, RationalPairAbove p m (wittLevelWeight p m j + s) (a.coeff j))
    (hb : ∀ j ≤ m, RationalPairAbove p m (wittLevelWeight p m j + s) (b.coeff j)) (j : ℕ) (hj : j ≤ m) :
    RationalPairAbove p m (wittLevelWeight p m j + 1 + s) ((a + b).coeff j - a.coeff j - b.coeff j) := by
  classical
  have hj1 : j < m + 1 := by omega
  obtain ⟨h1, h2⟩ := hPrime11 p m Ω (Fin 2) (Fin 2) 0 fun l k => if l = k then 1 else 0
  have hz : (fun l => WittVector.map (C : Ω →+* CoordPolynomial Ω fun _ : Fin 2 => m + 1)
      ((0 : CoordinateFamily p (Fin 2) Ω) l) + ∑ k, WittVector.teichmuller p
        (C (if l = k then (1 : Ω) else 0)) * wittVariables p (fun _ : Fin 2 => m + 1) Ω k) =
      wittVariables p (fun _ : Fin 2 => m + 1) Ω := by
    funext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  rw [hz] at h1
  have h3 : RationalPairAbove p m (wittLevelWeight p m j + 1)
      ((eval₂ (WittVector.map C) (wittVariables p (fun _ : Fin 2 => m + 1) Ω) (X 0 + X 1) -
        WittVector.map C (eval (0 : CoordinateFamily p (Fin 2) Ω) (X 0 + X 1))).coeff j -
        ratio_scalar_descends p m (fun (_ : Unit) k => ∑ l,
          (eval (0 : CoordinateFamily p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
            (if l = k then (1 : Ω) else 0)) (X ⟨((), j), hj1⟩)) :=
    h2 _ h1 Unit (fun _ => X 0 + X 1) ⟨((), j), hj1⟩
  have h4 : RationalPairAbove p m (wittLevelWeight p m j + 1)
      ((wittVariables p (fun _ : Fin 2 => m + 1) Ω 0 + wittVariables p (fun _ : Fin 2 => m + 1) Ω 1).coeff j -
        (X ⟨(0, j), hj1⟩ + X ⟨(1, j), hj1⟩)) := by
    have hcol : ∀ k : Fin 2, (∑ l, (eval (0 : CoordinateFamily p (Fin 2) Ω) (pderiv l (X 0 + X 1))).coeff 0 *
        (if l = k then (1 : Ω) else 0)) = 1 := by
      intro k; fin_cases k <;> simp [pderiv_X]
    convert h3 using 2
    · simp
    · rw [ratio_scalar_descends]
      refine Eq.symm ((aeval_X _ _).trans ?_)
      simp only [hcol, one_pow, map_one, one_mul, Fin.sum_univ_two]
  set g : CoordIndex (fun _ : Fin 2 => m + 1) → CoordPolynomial Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 = 0 then a.coeff v.1.2 else b.coeff v.1.2 with hg
  have hgA : ∀ v, RationalPairAbove p m (wittLevelWeight p m v.1.2 + s) (g v) := fun v => by
    have : v.1.2 < m + 1 := v.2
    simp only [hg]
    split_ifs
    · exact ha _ (by omega)
    · exact hb _ (by omega)
  have h5 := rational_pair_above_eval_two_of_pos C g s hgA (by omega) h4
  have hu : ∀ (k : Fin 2) (c : WittVector p (CoordPolynomial Ω fun _ : κ => m + 1)),
      (∀ i (hi : i < m + 1), g ⟨(k, i), hi⟩ = c.coeff i) →
      WittVector.truncate (j + 1) (WittVector.map (eval₂Hom C g)
        (wittVariables p (fun _ : Fin 2 => m + 1) Ω k)) = WittVector.truncate (j + 1) c := by
    intro k c hc
    apply truncate_succ_eq_of_coeff_eq
    intro i hi
    rw [WittVector.map_coeff, witt_variables_coeff_eq_X2 k (by omega), coe_eval₂Hom]
    exact (eval₂_X _ _ _).trans (hc i (by omega))
  have hsum : eval₂ C g ((wittVariables p (fun _ : Fin 2 => m + 1) Ω 0 +
      wittVariables p (fun _ : Fin 2 => m + 1) Ω 1).coeff j) = (a + b).coeff j := by
    rw [← coe_eval₂Hom, ← WittVector.map_coeff]
    apply coeff_eq_of_truncate_succ_eq
    rw [map_add, map_add, map_add, hu 0 a (fun i hi => by simp [hg]),
      hu 1 b (fun i hi => by simp [hg])]
  have e0 : eval₂ C g (X ⟨(0, j), hj1⟩) = a.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  have e1 : eval₂ C g (X ⟨(1, j), hj1⟩) = b.coeff j := (eval₂_X _ _ _).trans (by simp [hg])
  convert h5 using 1
  simp only [eval₂_sub, eval₂_add, e0, e1, hsum]
  ring

omit [CharP Ω p] in
private lemma constant_coeff_eval_map_coeff_zero {ι κ : Type} (x : CoordinateFamily p ι Ω)
    (x' : CoordinateFamily p ι (CoordPolynomial Ω fun _ : κ => m + 1))
    (hx : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0)
    (f : MvPolynomial ι (WittVector p Ω)) :
    constantCoeff ((eval x' (f.map (WittVector.map C))).coeff 0) = (eval x f).coeff 0 := by
  rw [eval_coeff_zero_eq_eval_two, eval_coeff_zero_eq_eval_two, eval₂_map, eval₂_comp_left]
  congr 1
  · exact RingHom.ext fun a => by simp [WittVector.map_coeff]
  · funext l; simp [hx]

omit [CharP Ω p] in
private lemma constant_coeff_zero_of_weighted_perturbation {ι κ : Type} [Fintype κ] {x : CoordinateFamily p ι Ω} {J : ι → κ → Ω}
    {x' : CoordinateFamily p ι (CoordPolynomial Ω fun _ : κ => m + 1)} (h : ControlledApproximation p m x J x') (l : ι) :
    constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
  have h0 : RationalPairAbove p m (wittLevelWeight p m 0 + 1)
      ((x' l - WittVector.map C (x l)).coeff 0 - ratio_scalar_descends p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) :=
    h ⟨(l, 0), Nat.succ_pos m⟩
  have e0 := constant_coeff_eq_zero_of_pos_weight (by omega) h0
  have e1 := constant_coeff_eq_zero_of_pos_weight (perturbation_weight_pos (p := p) (m := m) (j := 0) (Nat.succ_pos m))
    (rational_pair_above_linear_subst_X (S := Ω) J ⟨(l, 0), Nat.succ_pos m⟩)
  have e2 : (x' l - WittVector.map C (x l)).coeff 0 = (x' l).coeff 0 - C ((x l).coeff 0) := by
    simpa [WittVector.map_coeff] using
      map_sub WittVector.constantCoeff (x' l) (WittVector.map C (x l))
  rw [map_sub, e1, sub_zero, e2, map_sub, constantCoeff_C] at e0
  exact sub_eq_zero.mp e0

private lemma exists_right_inverse_on_complement {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (T : Finset ι)
    (D : ι → ι → F)
    (h : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * D i l = 0) → v = 0) :
    ∃ M : ι → ι → F, (∀ l k, k ∈ T → M l k = 0) ∧
      ∀ i ∉ T, ∀ k ∉ T, ∑ l, D i l * M l k = if i = k then 1 else 0 := by
  classical
  let A : Matrix ι ι F := Matrix.of fun i l => if i ∈ T then (if i = l then 1 else 0) else D i l
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hWitness
    have hv' : ∀ i, (A.mulVec v) i = 0 := fun i => congrFun hWitness i
    apply h v
    · intro l hl; have := hv' l; simpa [A, Matrix.mulVec, dotProduct, hl] using this
    · intro i hi; have := hv' i; simpa [A, Matrix.mulVec, dotProduct, hi, mul_comm] using this
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  choose w hw using fun k : ι => hsurj (fun i => if i = k then (1 : F) else 0)
  refine ⟨fun l k => if k ∈ T then 0 else w k l, fun l k hk => by simp [hk],
    fun i hi k hk => ?_⟩
  have := congrFun (hw k) i
  simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hi, hk] using this

end Newton

section Step
variable [Fact p.Prime] {Ω : Type} [Field Ω] [CharP Ω p]

private lemma exists_initial_weighted_perturbation (hPrime11 : PerturbationStabilityStatement) {ι κ : Type}
    [Fintype ι] [Fintype κ] (T : Finset ι)
    (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : CoordinateFamily p ι Ω) (J : ι → κ → Ω)
    (hz : ∀ i ∉ T, WittCoeffAgreement (m + 1) (eval x (ρ i)) 0)
    (hIndexJ : ∀ i ∉ T, ∀ k, ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k = 0) :
    ∃ x' : CoordinateFamily p ι (CoordPolynomial Ω fun _ : κ => m + 1), ControlledApproximation p m x J x' ∧ ∀ i ∉ T, ∀ j ≤ m,
      RationalPairAbove p m (wittLevelWeight p m j + 1) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
  obtain ⟨h1, h2⟩ := hPrime11 p m Ω ι κ x J
  refine ⟨_, h1, fun i hi j hj => ?_⟩
  have hj1 : j < m + 1 := by omega
  have h : RationalPairAbove p m (wittLevelWeight p m j + 1)
      ((eval₂ (WittVector.map C) _ (ρ i) - WittVector.map C (eval x (ρ i))).coeff j -
        ratio_scalar_descends p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
          (X ⟨(i, j), hj1⟩)) := h2 _ h1 ι ρ ⟨(i, j), hj1⟩
  have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hJacobianSpec : ratio_scalar_descends p m (fun i k => ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * J l k)
      (X ⟨(i, j), hj1⟩) = 0 := by
    rw [ratio_scalar_descends]
    refine (aeval_X _ _).trans ?_
    simp [hIndexJ i hi, zero_pow hp0]
  rw [hJacobianSpec, sub_zero, sub_coeff_eq_of_coeff_eq_zero] at h
  · exact h
  · intro i' hi'
    rw [WittVector.map_coeff, hz i hi i' (by omega), WittVector.zero_coeff, map_zero]

private lemma exists_weighted_perturbation_succ (hPrime11 : PerturbationStabilityStatement) {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : Finset ι) (ρ : ι → MvPolynomial ι (WittVector p Ω)) (x : CoordinateFamily p ι Ω) (J : ι → κ → Ω)
    (M : ι → ι → Ω) (hZeroCols : ∀ l k, k ∈ T → M l k = 0)
    (hM : ∀ i ∉ T, ∀ k ∉ T,
      ∑ l, (eval x (pderiv l (ρ i))).coeff 0 * M l k = if i = k then 1 else 0)
    (s : ℕ) (hs : 1 ≤ s) (x' : CoordinateFamily p ι (CoordPolynomial Ω fun _ : κ => m + 1)) (hx' : ControlledApproximation p m x J x')
    (hE : ∀ i ∉ T, ∀ j ≤ m,
      RationalPairAbove p m (wittLevelWeight p m j + s) ((eval₂ (WittVector.map C) x' (ρ i)).coeff j)) :
    ∃ x'' : CoordinateFamily p ι (CoordPolynomial Ω fun _ : κ => m + 1), ControlledApproximation p m x J x'' ∧ ∀ i ∉ T, ∀ j ≤ m,
      RationalPairAbove p m (wittLevelWeight p m j + (s + 1))
        ((eval₂ (WittVector.map C) x'' (ρ i)).coeff j) := by
  set E : ι → WittVector p (CoordPolynomial Ω fun _ : κ => m + 1) :=
    fun i => eval₂ (WittVector.map C) x' (ρ i) with hEDef7
  have hECoeffBound : ∀ i ∉ T, ∀ j ≤ m, RationalPairAbove p m (wittLevelWeight p m j + s) ((E i).coeff j) := hE
  set c : CoordIndex (fun _ : ι => m + 1) → CoordPolynomial Ω fun _ : κ => m + 1 :=
    fun v => if v.1.1 ∈ T then 0 else -(E v.1.1).coeff v.1.2 with hc
  have hCoeffBound : ∀ v, RationalPairAbove p m (wittLevelWeight p m v.1.2 + s) (c v) := by
    intro v
    have hWitness : v.1.2 < m + 1 := v.2
    simp only [hc]
    split_ifs with h
    · exact rational_pair_above_zero _
    · exact rational_pair_above_neg (hECoeffBound _ h _ (by omega))
  have hIndexedCoeffBound : ∀ k j (hj1 : j < m + 1), RationalPairAbove p m (wittLevelWeight p m j + s) (c ⟨(k, j), hj1⟩) :=
    fun k j hj1 => hCoeffBound _
  set σ : (CoordPolynomial (CoordPolynomial Ω fun _ : κ => m + 1) fun _ : ι => m + 1) →+* CoordPolynomial Ω fun _ : κ => m + 1 :=
    eval₂Hom (RingHom.id _) c with hσ
  have hNestedPolyBound : ∀ {w : ℕ} (_ : 0 < w) {P : CoordPolynomial (CoordPolynomial Ω fun _ : κ => m + 1) fun _ : ι => m + 1},
      RationalPairAbove p m w P → RationalPairAbove p m (w + s) (σ P) :=
    fun hw _ hP => rational_pair_above_eval_two_of_pos (RingHom.id _) c s hCoeffBound hw hP
  have hWittVectorSpec : ∀ y : WittVector p (CoordPolynomial Ω fun _ : κ => m + 1),
      WittVector.map σ (WittVector.map C y) = y := fun y =>
    WittVector.ext fun n => by simp [WittVector.map_coeff, hσ]
  have hMatrixCoeffSpec : ∀ (K : ι → ι → CoordPolynomial Ω fun _ : κ => m + 1) (l : ι) (j : ℕ) (hj : j < m + 1),
      σ (ratio_scalar_descends p m K (X ⟨(l, j), hj⟩)) = ∑ k, K l k ^ p ^ j * c ⟨(k, j), hj⟩ := by
    intro K l j hj
    rw [ratio_scalar_descends]
    refine (congrArg σ (aeval_X _ _)).trans ?_
    simp only [hσ, map_sum, map_mul, coe_eval₂Hom, eval₂_C, RingHom.id_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (eval₂_X _ _ _)
  set J' : ι → ι → CoordPolynomial Ω fun _ : κ => m + 1 := fun l k => C (M l k) with hJ'
  set mappedPolynomials : ι → MvPolynomial ι (WittVector p (CoordPolynomial Ω fun _ : κ => m + 1)) :=
    fun i => (ρ i).map (WittVector.map C) with hPolyDef3
  obtain ⟨h3, hY⟩ := hPrime11 p m (CoordPolynomial Ω fun _ : κ => m + 1) ι ι x' J'
  set nestedWittFamily : CoordinateFamily p ι (CoordPolynomial (CoordPolynomial Ω fun _ : κ => m + 1) fun _ : ι => m + 1) :=
    fun l => WittVector.map C (x' l) + ∑ k, WittVector.teichmuller p (C (J' l k)) *
      wittVariables p (fun _ : ι => m + 1) (CoordPolynomial Ω fun _ : κ => m + 1) k with hx3
  set G : ι → ι → CoordPolynomial Ω fun _ : κ => m + 1 :=
    fun i k => ∑ l, (eval x' (pderiv l (mappedPolynomials i))).coeff 0 * J' l k with hG
  have hY' : ControlledApproximation p m (fun i => eval x' (mappedPolynomials i)) G
      (fun i => eval₂ (WittVector.map C) nestedWittFamily (mappedPolynomials i)) := hY nestedWittFamily h3 ι mappedPolynomials
  have hx0 := constant_coeff_zero_of_weighted_perturbation hx'
  refine ⟨fun l => WittVector.map σ (nestedWittFamily l), ?_, ?_⟩
  ·
    have hδ : ∀ l, ∀ j ≤ m,
        RationalPairAbove p m (wittLevelWeight p m j + s) ((WittVector.map σ (nestedWittFamily l) - x' l).coeff j) := by
      intro l j hj
      have hj1 : j < m + 1 := by omega
      have h : RationalPairAbove p m (wittLevelWeight p m j + 1)
          ((nestedWittFamily l - WittVector.map C (x' l)).coeff j - ratio_scalar_descends p m J' (X ⟨(l, j), hj1⟩)) :=
        h3 ⟨(l, j), hj1⟩
      have e1 : (WittVector.map σ (nestedWittFamily l) - x' l).coeff j =
          σ ((nestedWittFamily l - WittVector.map C (x' l)).coeff j - ratio_scalar_descends p m J' (X ⟨(l, j), hj1⟩)) +
            σ (ratio_scalar_descends p m J' (X ⟨(l, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, hWittVectorSpec]
      rw [e1, hMatrixCoeffSpec]
      refine rational_pair_above_add (rational_pair_above_of_le (by omega) (hNestedPolyBound (by omega) h)) ?_
      exact rational_pair_above_sum _ _ fun k _ => rational_pair_above_mul_left _ (hIndexedCoeffBound _ _ _)
    intro v
    obtain ⟨⟨l, j⟩, hj1⟩ := v
    have hJLtSucc : j < m + 1 := hj1
    have hj : j ≤ m := by omega
    change RationalPairAbove p m (wittLevelWeight p m j + 1)
      ((WittVector.map σ (nestedWittFamily l) - WittVector.map C (x l)).coeff j -
        ratio_scalar_descends p m J (X ⟨(l, j), hj1⟩))
    have ha : ∀ j ≤ m, RationalPairAbove p m (wittLevelWeight p m j + 0)
        ((x' l - WittVector.map C (x l)).coeff j) := fun j hj => by
      have hj2 : j < m + 1 := by omega
      have h : RationalPairAbove p m (wittLevelWeight p m j + 1)
          ((x' l - WittVector.map C (x l)).coeff j - ratio_scalar_descends p m J (X ⟨(l, j), hj2⟩)) :=
        hx' ⟨(l, j), hj2⟩
      have h' : RationalPairAbove p m (wittLevelWeight p m j) (ratio_scalar_descends p m J (X ⟨(l, j), hj2⟩)) :=
          rational_pair_above_linear_subst_X J _
      simpa using rational_pair_above_add (rational_pair_above_of_le (by omega) h) h'
    have hsum := rational_pair_above_add_coeff_error hPrime11 0 (x' l - WittVector.map C (x l))
      (WittVector.map σ (nestedWittFamily l) - x' l) ha (fun j hj => rational_pair_above_of_le (by omega) (hδ l j hj)) j hj
    have e2 : WittVector.map σ (nestedWittFamily l) - WittVector.map C (x l) =
        (x' l - WittVector.map C (x l)) + (WittVector.map σ (nestedWittFamily l) - x' l) := by ring
    have h : RationalPairAbove p m (wittLevelWeight p m j + 1)
        ((x' l - WittVector.map C (x l)).coeff j - ratio_scalar_descends p m J (X ⟨(l, j), hj1⟩)) :=
      hx' ⟨(l, j), hj1⟩
    rw [e2]
    have hCoeffEq21 : ((x' l - WittVector.map C (x l)) + (WittVector.map σ (nestedWittFamily l) - x' l)).coeff j -
        ratio_scalar_descends p m J (X ⟨(l, j), hj1⟩) =
        ((((x' l - WittVector.map C (x l)) + (WittVector.map σ (nestedWittFamily l) - x' l)).coeff j -
          (x' l - WittVector.map C (x l)).coeff j - (WittVector.map σ (nestedWittFamily l) - x' l).coeff j) +
          ((x' l - WittVector.map C (x l)).coeff j - ratio_scalar_descends p m J (X ⟨(l, j), hj1⟩))) +
          (WittVector.map σ (nestedWittFamily l) - x' l).coeff j := by ring
    rw [hCoeffEq21]
    exact rational_pair_above_add (rational_pair_above_add (by simpa using hsum) h) (rational_pair_above_of_le (by omega) (hδ l j hj))
  ·
    intro i hi
    have hMapCompEq : ((WittVector.map σ).comp (WittVector.map C)).comp
        (WittVector.map (C : Ω →+* CoordPolynomial Ω fun _ : κ => m + 1)) = WittVector.map C :=
      RingHom.ext fun (a : WittVector p Ω) => WittVector.ext fun n => by
        simp [WittVector.map_coeff, hσ]
    have hEvalMappedEq : eval₂ (WittVector.map C) (fun l => WittVector.map σ (nestedWittFamily l)) (ρ i) =
        WittVector.map σ (eval₂ (WittVector.map C) nestedWittFamily (mappedPolynomials i)) := by
      rw [eval₂_comp_left, hPolyDef3]
      simp only
      rw [eval₂_map, hMapCompEq]
      rfl
    set Y := eval₂ (WittVector.map C) nestedWittFamily (mappedPolynomials i) with hYDef
    have hEvalEqE : eval x' (mappedPolynomials i) = E i := by simp only [hPolyDef3, hEDef7]; rw [eval_map]
    have hcc : ∀ k, constantCoeff (G i k) = if k ∈ T then 0 else if i = k then 1 else 0 := by
      intro k
      have hD : ∀ l, constantCoeff ((eval x' (pderiv l (mappedPolynomials i))).coeff 0) =
          (eval x (pderiv l (ρ i))).coeff 0 := by
        intro l
        simp only [hPolyDef3]
        rw [pderiv_map]
        exact constant_coeff_eval_map_coeff_zero x x' hx0 _
      simp only [hG, hJ', map_sum, map_mul, constantCoeff_C, hD]
      by_cases hk : k ∈ T
      · simp [hk, hZeroCols _ _ hk]
      · simpa [hk] using hM i hi k hk
    have hd : ∀ j (hj1 : j < m + 1), RationalPairAbove p m (wittLevelWeight p m j + (s + 1))
        ((E i).coeff j + (WittVector.map σ Y - E i).coeff j) := by
      intro j hj1
      have hp0 : p ^ j ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      have h : RationalPairAbove p m (wittLevelWeight p m j + 1)
          ((Y - WittVector.map C (eval x' (mappedPolynomials i))).coeff j - ratio_scalar_descends p m G (X ⟨(i, j), hj1⟩)) :=
        hY' ⟨(i, j), hj1⟩
      rw [hEvalEqE] at h
      have e1 : (WittVector.map σ Y - E i).coeff j =
          σ ((Y - WittVector.map C (E i)).coeff j - ratio_scalar_descends p m G (X ⟨(i, j), hj1⟩)) +
            σ (ratio_scalar_descends p m G (X ⟨(i, j), hj1⟩)) := by
        rw [← map_add, sub_add_cancel, ← WittVector.map_coeff, map_sub, hWittVectorSpec]
      have hFrobeniusSplit : ∀ k, G i k ^ p ^ j = C (constantCoeff (G i k)) ^ p ^ j +
          (G i k - C (constantCoeff (G i k))) ^ p ^ j := by
        intro k; rw [← add_pow_char_pow]; congr 1; ring
      have hConstantSumEq : ∑ k, C (constantCoeff (G i k)) ^ p ^ j * c ⟨(k, j), hj1⟩ =
          -(E i).coeff j := by
        rw [Finset.sum_eq_single i]
        · rw [hcc]; simp [hi, hc]
        · intro k _ hk
          rw [hcc]
          by_cases hkMem5 : k ∈ T
          · simp [hkMem5, hc]
          · simp [hkMem5, Ne.symm hk, zero_pow hp0]
        · intro h'; exact absurd (Finset.mem_univ i) h'
      have hRemainderSumBound : RationalPairAbove p m (wittLevelWeight p m j + (s + 1))
          (∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩) := by
        refine rational_pair_above_sum _ _ fun k _ => ?_
        have hn : RationalPairAbove p m 1 (G i k - C (constantCoeff (G i k))) := rational_pair_above_one_of_constant_zero (by simp)
        obtain ⟨e, he⟩ : ∃ e, p ^ j = e + 1 :=
          ⟨p ^ j - 1, by have := Nat.pos_of_ne_zero hp0; omega⟩
        have hRemainderPowBound : RationalPairAbove p m 1 ((G i k - C (constantCoeff (G i k))) ^ p ^ j) := by
          rw [he, pow_succ]; exact rational_pair_above_mul_left _ hn
        exact rational_pair_above_of_le (by omega) (rational_pair_above_mul hRemainderPowBound (hIndexedCoeffBound k j hj1))
      have hCoeffEq21 : ∑ k, G i k ^ p ^ j * c ⟨(k, j), hj1⟩ = -(E i).coeff j +
          ∑ k, (G i k - C (constantCoeff (G i k))) ^ p ^ j * c ⟨(k, j), hj1⟩ := by
        rw [← hConstantSumEq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hFrobeniusSplit, add_mul]
      rw [e1, hMatrixCoeffSpec, hCoeffEq21]
      have hQ := rational_pair_above_of_le
        (show wittLevelWeight p m j + (s + 1) ≤ wittLevelWeight p m j + 1 + s by omega) (hNestedPolyBound (by omega) h)
      convert rational_pair_above_add hQ hRemainderSumBound using 1
      ring
    intro j hj
    have hj1 : j < m + 1 := by omega
    have hDiffCoeffBound : ∀ j ≤ m, RationalPairAbove p m (wittLevelWeight p m j + s)
        ((WittVector.map σ Y - E i).coeff j) := fun j hj => by
      have := rational_pair_above_sub (rational_pair_above_of_le (by omega) (hd j (by omega))) (hECoeffBound i hi j hj)
      simpa using this
    have hAddCoeffEstimate := rational_pair_above_add_coeff_error hPrime11 s (E i) (WittVector.map σ Y - E i)
        (hECoeffBound i hi) hDiffCoeffBound j hj
    rw [hEvalMappedEq]
    have hMapYDecomp : WittVector.map σ Y = E i + (WittVector.map σ Y - E i) := by ring
    rw [hMapYDecomp]
    convert rational_pair_above_add (rational_pair_above_of_le (by omega) hAddCoeffEstimate) (hd j hj1) using 1
    ring

end Step

theorem regular_lifting_from_chain_rule : WittApproximationFromChainRule := by
  intro hPrime11 p _ m t Ω ι κ _ _ _ _ T ρ x J hz hJacobian hIndexJ
  classical
  have hD : ∀ i l, aeval (fun l => (x l).coeff 0)
      (pderiv l ((ρ i).map WittVector.constantCoeff)) = (eval x (pderiv l (ρ i))).coeff 0 := by
    intro i l
    rw [pderiv_map, eval_coeff_zero_eq_eval_two, aeval_def, eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp]
  obtain ⟨M, hZeroCols, hM⟩ := exists_right_inverse_on_complement T (fun i l => (eval x (pderiv l (ρ i))).coeff 0)
    fun v hVCondition hWitness => hJacobian.2 v hVCondition fun i hi => by simpa only [hD] using hWitness i hi
  have key : ∀ s, 1 ≤ s → ∃ x' : CoordinateFamily p ι (CoordPolynomial Ω fun _ : κ => m + 1), ControlledApproximation p m x J x' ∧
      ∀ i ∉ T, ∀ j ≤ m, RationalPairAbove p m (wittLevelWeight p m j + s)
        ((eval₂ (WittVector.map C) x' (ρ i)).coeff j) := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact exists_initial_weighted_perturbation hPrime11 T ρ x J hz hIndexJ
    | succ s hs ih =>
      obtain ⟨x', h1, h2⟩ := ih
      exact exists_weighted_perturbation_succ hPrime11 T ρ x J M hZeroCols hM s hs x' h1 h2
  obtain ⟨x', h1, h2⟩ := key (t + 1) (by omega)
  exact ⟨x', h1, fun i hi j hj => rational_pair_above_of_le (by omega) (h2 i hi j hj)⟩

end ArithmeticCore.V.FourPointHypotheses
