/- Reading edition
Constructs lifts of derivations across differential field extensions and supplements them
with coordinate derivations corresponding to the new transcendence basis elements.
-/

module
public import P.Vojta.E.ExplicitIntermediateStatements
public import P.Arithmetic.L.LocalPointEvaluationArithmetic
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.D.DerivationBasisVolumeTransfer

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.AbcCriteria.Assumptions2
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly
open ArithmeticCore.V.AbcCriteria.stages2 (stageFactor)
open Fintype (card)

private theorem bounded_mono51 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem algOfSize_mono7 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, bounded_mono51 hb hg, he⟩

private theorem algOfSize_zero5 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize2 g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]
    exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X_same]
    simpa using Nat.one_le_two_pow

private theorem algOfSize_one2 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize2 g y 1 := by
  classical
  have hNonzero : (Finsupp.single (none : Option τ) 1) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  set P : MvPolynomial (Option τ) ℤ := MvPolynomial.X none - 1 with hP
  have hc : ∀ a, P.coeff a = (if Finsupp.single none 1 = a then 1 else 0) - if 0 = a then 1 else 0 :=
    fun a => by rw [hP, MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
  refine ⟨P, fun h => ?_, ⟨?_, ?_⟩, by simp [hP]⟩
  · have h0 := hc 0
    rw [h, if_neg hNonzero, if_pos rfl] at h0
    simp at h0
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_one]
    simpa using hg
  · calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ a ∈ {Finsupp.single none 1, 0}, (P.coeff a).natAbs := by
          refine Finset.sum_le_sum_of_subset fun a ha => ?_
          rw [MvPolynomial.mem_support_iff, hc] at ha
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra h
          push_neg at h
          rw [if_neg (Ne.symm h.1), if_neg (Ne.symm h.2)] at ha
          exact ha (sub_self 0)
      _ = 2 := by
          rw [Finset.sum_pair hNonzero, hc, hc, if_pos rfl, if_neg hNonzero.symm, if_neg hNonzero, if_pos rfl]
          norm_num
      _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem algOfSize_ite_one_zero {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) (p : Prop)
    [Decidable p] : AlgOfSize2 g y (if p then 1 else 0) := by
  split_ifs
  exacts [algOfSize_one2 y hg, algOfSize_zero5 y hg]

private theorem dimension_le_size {X : GaussianRayAgreement} {g : ℕ} (h : X.Size2 g) : X.s ≤ g :=
  le_trans (Nat.le_add_left _ _) h.card_le

private theorem one_le_size_of_coordinate {X : GaussianRayAgreement} {g : ℕ} (h : X.Size2 g) (i : Fin X.s) : 1 ≤ g :=
  (Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne').trans (dimension_le_size h)

private theorem mem_span_of_vanishes_on_constants (expansion : DerivationBasisExpansion) (X : GaussianRayAgreement) {E : Derivation ℚ X.K X.K}
    (hE : ∀ x ∈ X.κ, E x = 0) : E ∈ Submodule.span X.K (Set.range X.D) := by
  rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ E hE]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem linearIndependent_derivations2 (X : GaussianRayAgreement) : LinearIndependent X.K X.D := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (fun E : Derivation ℚ X.K X.K => E (X.T i)) hc
  simpa [derivation_finset_sum_apply2, X.dual] using h

private theorem coordinate_derivations_bounded (X : GaussianRayAgreement) {g : ℕ} (hX : X.Size2 g) : X.IndependentVerticalDerivations g X.D :=
  ⟨X.vertical, linearIndependent_derivations2 X, fun a i => by
    rw [X.dual]
    exact algOfSize_ite_one_zero _ (one_le_size_of_coordinate hX i) _⟩

private theorem exists_complement_basis_derivations (expansion : DerivationBasisExpansion) (X : GaussianRayAgreement) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hKappaVal3 : ∀ a, ∀ x ∈ X.κ, v a x = 0) (hWitness : LinearIndependent X.K v) :
    ∃ (μ : Type) (_ : Fintype μ) (ι : μ → Fin X.s), LinearIndependent X.K (Sum.elim v (X.D ∘ ι)) ∧
      Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) = Submodule.span X.K (Set.range X.D) := by
  classical
  have hs : LinearIndepOn X.K id (Set.range v) := hWitness.linearIndepOn_id
  have hst : Set.range v ⊆ Set.range v ∪ Set.range X.D := Set.subset_union_left
  have hbt := hs.extend_subset hst
  have hvb := hs.subset_extend hst
  have htBound5 := hs.subset_span_extend hst
  have hLinearIndependent3 := hs.linearIndepOn_extend hst
  set b := hs.extend hst
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range X.D)).subset (Set.sdiff_subset.trans hbt)
  have hTPow3 : Set.range v ∪ Set.range X.D ⊆ Submodule.span X.K (Set.range X.D) := by
    rintro _ (⟨a, rfl⟩ | ⟨l, rfl⟩)
    · exact mem_span_of_vanishes_on_constants expansion X (hKappaVal3 a)
    · exact Submodule.subset_span ⟨l, rfl⟩
  let d : ↥(b \ Set.range v) → Derivation ℚ X.K X.K := fun x => x.1
  have hDLeMul : ∀ x : ↥(b \ Set.range v), ∃ l, X.D l = x.1 := fun x => by
    rcases hbt x.2.1 with h | h
    · exact absurd h x.2.2
    · exact h
  choose ι hι using hDLeMul
  have hDEq8 : X.D ∘ ι = d := funext hι
  have hrange : b ⊆ Set.range (Sum.elim v d) := by
    intro y hy
    by_cases h : y ∈ Set.range v
    · obtain ⟨a, rfl⟩ := h
      exact ⟨.inl a, rfl⟩
    · exact ⟨.inr ⟨y, hy, h⟩, rfl⟩
  have hsub : Set.range (Sum.elim v d) ⊆ b := by
    rintro _ ⟨k | x, rfl⟩
    · exact hvb ⟨k, rfl⟩
    · exact x.2.1
  have hinj : Function.Injective (Sum.elim v d) := by
    rintro (a | x) (a' | x') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg _ (hWitness.injective h)
    · exact absurd ⟨a, h⟩ x'.2.2
    · exact absurd ⟨a', h.symm⟩ x.2.2
    · exact congrArg _ (Subtype.ext h)
  have hli : LinearIndependent X.K (Sum.elim v d) :=
    hLinearIndependent3.comp (fun k => (⟨Sum.elim v d k, hsub ⟨k, rfl⟩⟩ : b)) fun k k' h => hinj (congrArg Subtype.val h)
  have hmem : ∀ k, Sum.elim v d k ∈ Submodule.span X.K (Set.range X.D) := fun k => hTPow3 (hbt (hsub ⟨k, rfl⟩))
  refine ⟨↥(b \ Set.range v), hfin.fintype, ι, ?_, ?_⟩ <;> rw [hDEq8]
  · exact hli
  · refine le_antisymm ?_ ?_
    · exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hmem k)
    · rw [Submodule.span_le]
      intro y hy
      exact Submodule.span_mono hrange (htBound5 (Or.inr hy))

private theorem mapped_derivation_coeffs_eq_zero (expansion : DerivationBasisExpansion) (X : GaussianRayAgreement) {K' : Type} [Field K']
    (j : X.K →+* K') {κ : Type} [Fintype κ] [DecidableEq κ] (u : κ → Derivation ℚ X.K X.K)
    (hu : LinearIndependent X.K u) (hκ : ∀ k, ∀ x ∈ X.κ, u k x = 0)
    (hSpan : Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range X.D)) (g : κ → K')
    (hg : ∀ x, ∑ k, g k * j (u k x) = 0) : g = 0 := by
  have hD : ∀ l, ∃ c : κ → X.K, ∑ k, c k • u k = X.D l := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun, hSpan]
    exact Submodule.subset_span ⟨l, rfl⟩
  choose F hF using hD
  have hExp : ∀ k, u k = ∑ m, u k (X.T m) • X.D m := fun k =>
    expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (u k) (hκ k)
  have key : ∀ k i, ∑ m, u k (X.T m) * F m i = if k = i then 1 else 0 := by
    intro k
    have h2 : ∑ i, (∑ m, u k (X.T m) * F m i) • u i = u k := by
      conv_rhs => rw [hExp k]
      simp only [← hF, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have h1 : ∑ i, ((∑ m, u k (X.T m) * F m i) - if k = i then 1 else 0) • u i = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, h2, ite_smul]
    intro i
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hu _ h1 i)
  funext k
  calc g k = ∑ i, g i * j (∑ m, u i (X.T m) * F m k) := by simp [key, apply_ite j]
    _ = ∑ m, (∑ i, g i * j (u i (X.T m))) * j (F m k) := by
        simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := by simp [hg]

variable {X X' : GaussianRayAgreement} (ε : GaussianRayAgreement.Extension3 X X')

private theorem derivation_on_image_eq_sum (ext : LogJacobianBounds.DerivationBasisExtensionality) (E : Derivation ℚ X'.K X'.K)
    (hE : ∀ x ∈ X'.κ, E x = 0) (x : X.K) : E (ε.j x) = ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l x) := by
  let _ : Algebra X.K X'.K := ε.j.toAlgebra
  let f : X.K →ₗ[ℚ] X'.K := E.toLinearMap.comp ε.j.toRatAlgHom.toLinearMap -
    ∑ l, E (X'.T (ε.e l)) • ε.j.toRatAlgHom.toLinearMap.comp (X.D l).toLinearMap
  have hf : ∀ y, f y = E (ε.j y) - ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l y) := fun y => by simp [f]
  let F : Derivation ℚ X.K X'.K := Derivation.mk' f fun a b => by
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf, hf, hf, map_mul,
      Derivation.leibniz]
    have hs : ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l (a * b)) =
        ε.j a * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l b) + ε.j b * ∑ l, E (X'.T (ε.e l)) * ε.j (X.D l a) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    rw [hs, smul_eq_mul, smul_eq_mul]
    ring
  have hF0 : ∀ y, F y = f y := fun y => rfl
  have hF : F = 0 := ext X.K X.κ X'.K (Fin X.s) X.T X.basis F (fun y hy => ?_) (fun i => ?_)
  · have h0 := congrArg (fun G : Derivation ℚ X.K X'.K => G x) hF
    simp only [hF0, hf, Derivation.zero_apply, sub_eq_zero] at h0
    exact h0
  · rw [hF0, hf, hE _ (ε.const y hy)]
    simp [X.vertical _ y hy]
  · rw [hF0, hf, ← ε.coord]
    simp [X.dual, apply_ite, Finset.sum_ite_eq']

private theorem embedded_coordinate_derivation_apply (ext : LogJacobianBounds.DerivationBasisExtensionality) (l : Fin X.s) (y : X.K) :
    X'.D (ε.e l) (ε.j y) = ε.j (X.D l y) := by
  rw [derivation_on_image_eq_sum ε ext _ (X'.vertical _) y]
  simp [X'.dual]

private theorem new_derivation_zero_on_image (ext : LogJacobianBounds.DerivationBasisExtensionality) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) (y : X.K) :
    X'.D i (ε.j y) = 0 := by
  rw [derivation_on_image_eq_sum ε ext _ (X'.vertical _) y]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (Ne.symm (hi m)), zero_mul]

private def lift (u : Derivation ℚ X.K X.K) : Derivation ℚ X'.K X'.K :=
  ∑ l, ε.j (u (X.T l)) • X'.D (ε.e l)

private theorem lift_apply (u : Derivation ℚ X.K X.K) (x : X'.K) :
    lift ε u x = ∑ l, ε.j (u (X.T l)) * X'.D (ε.e l) x := by
  simp only [lift, derivation_finset_sum_apply2, Derivation.smul_apply, smul_eq_mul]

private theorem lift_vanishes_on_constants (u : Derivation ℚ X.K X.K) : ∀ x ∈ X'.κ, lift ε u x = 0 := fun x hx => by
  rw [lift_apply]
  simp [X'.vertical _ x hx]

private theorem lift_apply_embed (expansion : DerivationBasisExpansion) (ext : LogJacobianBounds.DerivationBasisExtensionality) {u : Derivation ℚ X.K X.K}
    (hu : ∀ x ∈ X.κ, u x = 0) (y : X.K) : lift ε u (ε.j y) = ε.j (u y) := by
  rw [lift_apply]
  simp_rw [embedded_coordinate_derivation_apply ε ext]
  conv_rhs => rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i z hz => X.vertical i z hz, X.dual⟩ u hu]
  simp [map_sum]

private theorem lift_apply_T (u : Derivation ℚ X.K X.K) (l : Fin X.s) :
    lift ε u (X'.T (ε.e l)) = ε.j (u (X.T l)) := by
  rw [lift_apply]
  simp [X'.dual]

private theorem lift_zero_on_new_coordinate (u : Derivation ℚ X.K X.K) {i : Fin X'.s} (hi : ∀ l, ε.e l ≠ i) :
    lift ε u (X'.T i) = 0 := by
  rw [lift_apply]
  exact Finset.sum_eq_zero fun m _ => by rw [X'.dual, if_neg (hi m), mul_zero]

private theorem mem_span_new_coordinate_derivations (expansion : DerivationBasisExpansion) {E : Derivation ℚ X'.K X'.K}
    (hE : ∀ x ∈ X'.κ, E x = 0) (h0 : ∀ m, E (X'.T (ε.e m)) = 0) :
    E ∈ Submodule.span X'.K (Set.range fun i : {i : Fin X'.s // ∀ l, ε.e l ≠ i} => X'.D i.1) := by
  rw [expansion X'.K X'.κ X'.s X'.T X'.D X'.basis ⟨fun i x hx => X'.vertical i x hx, X'.dual⟩ E hE]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : ∃ l, ε.e l = i
  · obtain ⟨l, rfl⟩ := hi
    rw [h0, zero_smul]
    exact Submodule.zero_mem _
  · push_neg at hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)

private theorem placeNorm_one (w : Option Nat.Primes) : placeNorm w 1 = 1 := by
  cases w <;> simp [placeNorm]

private theorem ht_nonneg4 (x : ℚ) : 0 ≤ ht x := by
  unfold StatementData.ht
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Height.zero_le_logHeight₁ x

private theorem locallyRealizable_of_le2 {Y : GaussianRayAgreement} {g e e' : ℕ} {J : ℝ} (h : Y.Admissible4 g e J) (he : e' ≤ e) :
    Y.Admissible4 g e' J := by
  obtain ⟨hs, hT, ⟨hIndexJ, hc⟩, hgen⟩ := h
  refine ⟨hs, hT, ⟨le_trans (by exact_mod_cast he) hIndexJ, fun k => le_trans ?_ (hc k)⟩,
    fun f hf => hgen f (algOfSize_mono7 hf he)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (ht_nonneg4 _)

private abbrev NewCoordinate : Type := {i : Fin X'.s // ∀ l, ε.e l ≠ i}

private def liftedDerivations {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ NewCoordinate ε → Derivation ℚ X'.K X'.K :=
  Sum.elim (fun a => lift ε (v a)) fun i => X'.D i.1

private def completedLiftedDerivations {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) {μ : Type} (ι : μ → Fin X.s) :
    (Fin r ⊕ NewCoordinate ε) ⊕ μ → Derivation ℚ X'.K X'.K :=
  Sum.elim (liftedDerivations ε v) fun b => X'.D (ε.e (ι b))

omit ε in
theorem derivation_extension_bounds : ExtensionMonotoneStep := by
  intro expansion ext productFormula G G' hGG' additionLawsExistIff iterDerivsUpTo limitData quotient X X' ε E Φ Φ' r r' g g' v v' J hgg' hXZero
    hXAux14 hΦ hPhiAux hMapMem11 hWitness hv' hP
  classical
  have hG : Good G := hGG'.1
  have hGLe : ∀ b, G b ≤ G' b := fun b => hGG'.le (i := 1) (by rw [Function.iterate_one]) (by norm_num)
  have hX : X.Admissible4 g (G g) J := locallyRealizable_of_le2 hXZero (hGLe g)
  have hX' : X'.Admissible4 g' (G g') J := locallyRealizable_of_le2 hXAux14 (hGLe g')
  obtain ⟨μ, _, ι, hli, hSpan⟩ := exists_complement_basis_derivations expansion X hWitness.1 hWitness.2.1
  have hSumVanish : ∀ k, ∀ x ∈ X.κ, Sum.elim v (X.D ∘ ι) k x = 0 := by
    rintro (a | b)
    exacts [hWitness.1 a, X.vertical _]
  have hSumDerivations : X.IndependentVerticalDerivations g (Sum.elim v (X.D ∘ ι)) := ⟨hSumVanish, hli, by
    rintro (a | b) i
    · exact hWitness.2.2 a i
    · show AlgOfSize2 g X.y (X.D (ι b) (X.T i))
      rw [X.dual]
      exact algOfSize_ite_one_zero _ (one_le_size_of_coordinate hX.1 i) _⟩
  have hlm : ∀ a y, lift ε (v a) (ε.j y) = ε.j (v a y) := fun a y => lift_apply_embed ε expansion ext (hWitness.1 a) y
  have f1 : ∀ a y, completedLiftedDerivations ε v ι (.inl (.inl a)) (ε.j y) = ε.j (v a y) := hlm
  have f2 : ∀ (i : NewCoordinate ε) y, completedLiftedDerivations ε v ι (.inl (.inr i)) (ε.j y) = 0 := fun i y =>
    new_derivation_zero_on_image ε ext i.2 y
  have hCombined3 : ∀ b y, completedLiftedDerivations ε v ι (.inr b) (ε.j y) = ε.j (X.D (ι b) y) := fun b y =>
    embedded_coordinate_derivation_apply ε ext (ι b) y
  have hLiftVanish : ∀ k, ∀ x ∈ X'.κ, completedLiftedDerivations ε v ι k x = 0 := by
    rintro ((a | i) | b)
    exacts [lift_vanishes_on_constants ε _, X'.vertical _, X'.vertical _]
  have hLiftIndependent : LinearIndependent X'.K (completedLiftedDerivations ε v ι) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hnew : ∀ i : NewCoordinate ε, c (.inl (.inr i)) = 0 := by
      intro i
      have e1 : ∀ a, completedLiftedDerivations ε v ι (.inl (.inl a)) (X'.T i.1) = 0 := fun a => lift_zero_on_new_coordinate ε (v a) i.2
      have e2 : ∀ k : NewCoordinate ε, completedLiftedDerivations ε v ι (.inl (.inr k)) (X'.T i.1) = if k = i then 1 else 0 :=
        fun k => by
          show X'.D k.1 (X'.T i.1) = _
          rw [X'.dual]
          simp [Subtype.ext_iff]
      have e3 : ∀ b, completedLiftedDerivations ε v ι (.inr b) (X'.T i.1) = 0 := fun b => by
        show X'.D (ε.e (ι b)) (X'.T i.1) = 0
        rw [X'.dual, if_neg (i.2 (ι b))]
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (X'.T i.1)) hc
      simpa [derivation_finset_sum_apply2, Fintype.sum_sum_type, e1, e2, e3] using h
    have hRest : (Sum.elim (fun a => c (.inl (.inl a))) fun b => c (.inr b) : Fin r ⊕ μ → X'.K) = 0 := by
      refine mapped_derivation_coeffs_eq_zero expansion X ε.j _ hli hSumVanish hSpan _ fun y => ?_
      have h := congrArg (fun F : Derivation ℚ X'.K X'.K => F (ε.j y)) hc
      simp only [Fintype.sum_sum_type, Derivation.add_apply, derivation_finset_sum_apply2, Derivation.smul_apply,
        smul_eq_mul, Derivation.zero_apply] at h
      have k1_2 : ∑ a, c (.inl (.inl a)) * completedLiftedDerivations ε v ι (.inl (.inl a)) (ε.j y) =
          ∑ a, c (.inl (.inl a)) * ε.j (v a y) := Finset.sum_congr rfl fun a _ => by rw [f1]
      have k2 : ∑ i, c (.inl (.inr i)) * completedLiftedDerivations ε v ι (.inl (.inr i)) (ε.j y) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [f2, mul_zero]
      have hLower8 : ∑ b, c (.inr b) * completedLiftedDerivations ε v ι (.inr b) (ε.j y) =
          ∑ b, c (.inr b) * ε.j (X.D (ι b) y) := Finset.sum_congr rfl fun b _ => by rw [hCombined3]
      rw [k1_2, k2, hLower8, add_zero] at h
      rw [Fintype.sum_sum_type]
      simpa using h
    rintro ((a | i) | b)
    · exact congrFun hRest (.inl a)
    · exact hnew i
    · exact congrFun hRest (.inr b)
  have hLiftSize : ∀ k i, AlgOfSize2 g' X'.y (completedLiftedDerivations ε v ι k (X'.T i)) := by
    rintro ((a | k) | b) i
    · show AlgOfSize2 g' X'.y (lift ε (v a) (X'.T i))
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        rw [lift_apply_T]
        exact algOfSize_mono7 (ε.size g _ (hWitness.2.2 a l)) hgg'
      · push_neg at hi
        rw [lift_zero_on_new_coordinate ε _ hi]
        exact algOfSize_zero5 _ (one_le_size_of_coordinate hX'.1 i)
    · show AlgOfSize2 g' X'.y (X'.D k.1 (X'.T i))
      rw [X'.dual]
      exact algOfSize_ite_one_zero _ (one_le_size_of_coordinate hX'.1 i) _
    · show AlgOfSize2 g' X'.y (X'.D (ε.e (ι b)) (X'.T i))
      rw [X'.dual]
      exact algOfSize_ite_one_zero _ (one_le_size_of_coordinate hX'.1 i) _
  have hLiftDerivations : X'.IndependentVerticalDerivations g' (completedLiftedDerivations ε v ι) := ⟨hLiftVanish, hLiftIndependent, hLiftSize⟩
  have hShiftDerivations : X'.IndependentVerticalDerivations g' (liftedDerivations ε v) :=
    ⟨fun k => hLiftVanish (.inl k), hLiftIndependent.comp Sum.inl Sum.inl_injective, fun k => hLiftSize (.inl k)⟩
  have hS2 : Submodule.span X'.K (Set.range v') = Submodule.span X'.K (Set.range (liftedDerivations ε v)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨a', rfl⟩
      obtain ⟨-, c, hc⟩ := (hP (v' a')).1 (Submodule.subset_span ⟨a', rfl⟩)
      have hE : v' a' - ∑ a, c a • lift ε (v a) ∈
          Submodule.span X'.K (Set.range fun i : NewCoordinate ε => X'.D i.1) := by
        refine mem_span_new_coordinate_derivations ε expansion (fun x hx => ?_) fun m => ?_
        · have hk : ∀ a, lift ε (v a) x = 0 := fun a => lift_vanishes_on_constants ε (v a) x hx
          simp [derivation_finset_sum_apply2, hv'.1 a' x hx, hk]
        · rw [ε.coord, Derivation.sub_apply, derivation_finset_sum_apply2, hc]
          simp [hlm]
      have hsub : Submodule.span X'.K (Set.range fun i : NewCoordinate ε => X'.D i.1) ≤
          Submodule.span X'.K (Set.range (liftedDerivations ε v)) :=
        Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)
      have h2 : ∑ a, c a • lift ε (v a) ∈ Submodule.span X'.K (Set.range (liftedDerivations ε v)) :=
        Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
      simpa using Submodule.add_mem _ (hsub hE) h2
    · rintro _ ⟨a | i, rfl⟩
      · refine (hP _).2 ⟨lift_vanishes_on_constants ε _, fun b => if b = a then 1 else 0, fun x => ?_⟩
        show lift ε (v a) (ε.j x) = _
        rw [hlm]
        simp
      · refine (hP _).2 ⟨X'.vertical _, 0, fun x => ?_⟩
        show X'.D i.1 (ε.j x) = _
        rw [new_derivation_zero_on_image ε ext i.2]
        simp
  have hSBound : Submodule.span X'.K (Set.range (completedLiftedDerivations ε v ι)) = Submodule.span X'.K (Set.range X'.D) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, rfl⟩
      exact mem_span_of_vanishes_on_constants expansion X' (hLiftVanish k)
    · rintro _ ⟨i, rfl⟩
      by_cases hi : ∃ l, ε.e l = i
      · obtain ⟨l, rfl⟩ := hi
        have hDEstimate2 : X.D l ∈ Submodule.span X.K (Set.range (Sum.elim v (X.D ∘ ι))) := by
          rw [hSpan]
          exact Submodule.subset_span ⟨l, rfl⟩
        obtain ⟨F, hF⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hDEstimate2
        let up : Fin r ⊕ μ → Derivation ℚ X'.K X'.K :=
          Sum.elim (fun a => completedLiftedDerivations ε v ι (.inl (.inl a))) fun b => completedLiftedDerivations ε v ι (.inr b)
        have hInd2 : ∀ k y, up k (ε.j y) = ε.j (Sum.elim v (X.D ∘ ι) k y) := by
          rintro (a | b) y
          exacts [f1 a y, hCombined3 b y]
        have hUpVanish : ∀ k, ∀ x ∈ X'.κ, up k x = 0 := by
          rintro (a | b)
          exacts [hLiftVanish (.inl (.inl a)), hLiftVanish (.inr b)]
        have hUpMemSpan : ∀ k, up k ∈ Submodule.span X'.K (Set.range (completedLiftedDerivations ε v ι)) := by
          rintro (a | b)
          exacts [Submodule.subset_span ⟨.inl (.inl a), rfl⟩, Submodule.subset_span ⟨.inr b, rfl⟩]
        have hE : X'.D (ε.e l) - ∑ k, ε.j (F k) • up k ∈
            Submodule.span X'.K (Set.range fun i : NewCoordinate ε => X'.D i.1) := by
          refine mem_span_new_coordinate_derivations ε expansion (fun x hx => ?_) fun m => ?_
          · have hk : ∀ k, up k x = 0 := fun k => hUpVanish k x hx
            simp [X'.vertical _ x hx, hk]
          · rw [ε.coord, Derivation.sub_apply, embedded_coordinate_derivation_apply ε ext, derivation_finset_sum_apply2, ← hF,
              derivation_finset_sum_apply2]
            simp [hInd2, map_sum]
        have hsub : Submodule.span X'.K (Set.range fun i : NewCoordinate ε => X'.D i.1) ≤
            Submodule.span X'.K (Set.range (completedLiftedDerivations ε v ι)) :=
          Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨.inl (.inr i), rfl⟩)
        have h2 : ∑ k, ε.j (F k) • up k ∈ Submodule.span X'.K (Set.range (completedLiftedDerivations ε v ι)) :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hUpMemSpan k)
        simpa using Submodule.add_mem _ (hsub hE) h2
      · push_neg at hi
        exact Submodule.subset_span ⟨.inl (.inr ⟨i, hi⟩), rfl⟩
  obtain ⟨hLimit6, hLimitAux3, -, hHtShift⟩ := limitData X E Φ g (Fin r ⊕ μ) (Sum.elim v (X.D ∘ ι)) J hX hΦ hSumDerivations
  obtain ⟨hProdAux14, hInvSize3, -, -⟩ := limitData X E Φ g (Fin r) v J hX hΦ hWitness
  obtain ⟨hLimitShift, hLogFinite, -, hVolumeShiftEq⟩ := limitData X' E Φ' g' _ (liftedDerivations ε v) J hX' hPhiAux hShiftDerivations
  obtain ⟨hLimitLift, hSupportBound9, -, hInvSum⟩ := limitData X' E Φ' g' _ (completedLiftedDerivations ε v ι) J hX' hPhiAux hLiftDerivations
  have hVolume2 : X.volume3 E Φ X.D = X.volume3 E Φ (Sum.elim v (X.D ∘ ι)) :=
    hHtShift (Fin X.s) X.D (coordinate_derivations_bounded X hX.1) hSpan.symm
  have hVolumeShift : X'.volume3 E Φ' v' = X'.volume3 E Φ' (liftedDerivations ε v) := hVolumeShiftEq (Fin r') v' hv' hS2
  have hVolumeLift : X'.volume3 E Φ' X'.D = X'.volume3 E Φ' (completedLiftedDerivations ε v ι) :=
    hInvSum (Fin X'.s) X'.D (coordinate_derivations_bounded X' hX'.1) hSBound.symm
  have hmem : ∀ x ∈ Φ, x ∈ X.z.A ∧ X.z.val x ≠ 0 ∧ ∀ k, Sum.elim v (X.D ∘ ι) k x / x ∈ X.z.A := by
    intro x hx
    have hxs : AlgOfSize2 g X.y x := hΦ.1.2 x hx
    have hxA : x ∈ X.z.A := hX.2.2.2 x (algOfSize_mono7 hxs (hG.lowerTail g).le)
    let B : IndependentParameterField := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hX.1.indep }
    have hinv : AlgOfSize2 (G g) X.y x⁻¹ := (additionLawsExistIff.1 B g x x hxs hxs).2.2.2.1
    have hInvMem18 : x⁻¹ ∈ X.z.A := hX.2.2.2 _ hinv
    have hx0 : x ≠ 0 := hΦ.2.1 x hx
    have hVal2 : X.z.val x ≠ 0 := by
      intro h0
      have h1 := mem_and_val_mul X.z hxA hInvMem18
      rw [mul_inv_cancel₀ hx0, val_one2, h0, zero_mul] at h1
      exact one_ne_zero h1
    refine ⟨hxA, hVal2, fun k => ?_⟩
    have hk : Sum.elim v (X.D ∘ ι) k x ∈ X.z.A := hX.2.2.2 _ ((iterDerivsUpTo X g _ _ hX.1 hSumDerivations).2.1 k x hxs)
    exact (div_mem_and_val_div5 X.z X.isLocal hk hxA hVal2).1
  set sizeCeiling := card ↥Φ + card ↥Φ' + card (Fin r) + card (Fin r ⊕ NewCoordinate ε) + card μ with hSizeCeilingEq
  have hloc : ∀ w, X.localVolume E Φ (Sum.elim v (X.D ∘ ι)) w * X'.localVolume E Φ' (liftedDerivations ε v) w ≤
      archimedeanFactor2 (stageFactor w) (G sizeCeiling) * (X'.localVolume E Φ' (completedLiftedDerivations ε v ι) w * X.localVolume E Φ v w) := by
    intro w
    let A : ↥Φ → (Fin r ⊕ μ) → ℚ :=
      fun f => if X.admissibleTermAssignment E w f then X.row (Sum.elim v (X.D ∘ ι)) f else 0
    let A' : ↥Φ' → (Fin r ⊕ NewCoordinate ε) ⊕ μ → ℚ :=
      fun f => if X'.admissibleTermAssignment E w f then X'.row (completedLiftedDerivations ε v ι) f else 0
    let m : Fin r → Fin r ⊕ NewCoordinate ε → ℚ := fun a => Sum.elim (fun b => if a = b then 1 else 0) fun _ => 0
    have imported_bound_spec : ∀ f : ↥Φ, X'.admissibleTermAssignment E w (ε.j f) ↔ X.admissibleTermAssignment E w f := fun f => by
      unfold GaussianRayAgreement.admissibleTermAssignment
      rw [(ε.val f.1 (hmem f.1 f.2).1).2]
    have hAction4 : ∀ (f : ↥Φ) k, X'.z.val (ε.j (Sum.elim v (X.D ∘ ι) k f.1 / f.1)) =
        X.z.val (Sum.elim v (X.D ∘ ι) k f.1 / f.1) := fun f k => (ε.val _ ((hmem f.1 f.2).2.2 k)).2
    have h := quotient (↥Φ) (↥Φ') (Fin r) (Fin r ⊕ NewCoordinate ε) μ ℚ (stageFactor w) A A'
      (fun f => ⟨ε.j f, hMapMem11 f f.2⟩) m (hLimit6 w).1 (hLimitLift w).1 ?_ ?_
    · have e1 : (fun α => A α ∘ Sum.inl) = fun f : ↥Φ => if X.admissibleTermAssignment E w f then X.row v f else 0 := by
        funext f
        simp only [A]
        split_ifs <;> rfl
      have e2 : (fun α => A' α ∘ Sum.inl) =
          fun f : ↥Φ' => if X'.admissibleTermAssignment E w f then X'.row (liftedDerivations ε v) f else 0 := by
        funext f
        simp only [A']
        split_ifs <;> rfl
      rw [e1, e2] at h
      exact h
    · intro f a'
      dsimp only [A, A']
      by_cases hf : X.admissibleTermAssignment E w f
      · rw [if_pos ((imported_bound_spec f).2 hf), if_pos hf]
        rcases a' with b | i
        · have h1 := hAction4 f (.inl b)
          simp only [Sum.elim_inl, map_div₀] at h1
          simpa [GaussianRayAgreement.row, f1, m] using h1
        · simp [GaussianRayAgreement.row, f2, m, val_zero2]
      · rw [if_neg (mt (imported_bound_spec f).1 hf), if_neg hf]
        simp
    · intro f b
      dsimp only [A, A']
      by_cases hf : X.admissibleTermAssignment E w f
      · rw [if_pos ((imported_bound_spec f).2 hf), if_pos hf]
        have h1 := hAction4 f (.inr b)
        simp only [Sum.elim_inr, map_div₀] at h1
        simpa [GaussianRayAgreement.row, hCombined3] using h1
      · rw [if_neg (mt (imported_bound_spec f).1 hf), if_neg hf]
        rfl
  obtain ⟨hfa2, hsa⟩ := ArithmeticCore.V.AbcCriteria.stages2.CuspCoefficientGrowthBudget.finite_support_and_log_sum_mul (fun w => (hLimit6 w).1) (fun w => (hLimitShift w).1) hLimitAux3 hLogFinite
  obtain ⟨hfa', hSLeA⟩ := ArithmeticCore.V.AbcCriteria.stages2.CuspCoefficientGrowthBudget.finite_support_and_log_sum_mul (fun w => (hLimitLift w).1) (fun w => (hProdAux14 w).1) hSupportBound9 hInvSize3
  have hsum := productFormula
    (fun w => X.localVolume E Φ (Sum.elim v (X.D ∘ ι)) w * X'.localVolume E Φ' (liftedDerivations ε v) w)
    (fun w => X'.localVolume E Φ' (completedLiftedDerivations ε v ι) w * X.localVolume E Φ v w) 0 (G sizeCeiling) 0 1 one_ne_zero hfa2 hfa'
    fun w => ⟨mul_pos (hLimit6 w).1 (hLimitShift w).1, mul_pos (hLimitLift w).1 (hProdAux14 w).1, by
      rw [placeNorm_one, one_mul, pow_zero, mul_one]
      exact hloc w⟩
  have key : X.volume3 E Φ (Sum.elim v (X.D ∘ ι)) + X'.volume3 E Φ' (liftedDerivations ε v) ≤
      X'.volume3 E Φ' (completedLiftedDerivations ε v ι) + X.volume3 E Φ v + G sizeCeiling := by
    rw [hsa, hSLeA] at hsum
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsum
    exact hsum
  have hCardSum7 := (iterDerivsUpTo X g _ _ hX.1 hSumDerivations).1
  have hCardShift := (iterDerivsUpTo X' g' _ _ hX'.1 hShiftDerivations).1
  have hs := dimension_le_size hX.1
  have hs' := dimension_le_size hX'.1
  have hPhiCont : card ↥Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have hCardPhiPrime : card ↥Φ' ≤ g' := by rw [Fintype.card_coe]; exact hPhiAux.1.1
  rw [Fintype.card_sum, Fintype.card_fin] at hCardSum7
  have hNLeMul : sizeCeiling ≤ 4 * g' := by
    rw [hSizeCeilingEq, Fintype.card_fin]
    omega
  have hN : (G sizeCeiling : ℝ) ≤ G' g' := by
    have h4 : 4 * g' ≤ G^[3] g' :=
      hG.val_prod_le_add (by have := hG.thousand_le_iterate g'; omega) (hG.le_growth_iterate 2 g')
    have h5 : G sizeCeiling ≤ G^[4] g' := (hG.1 hNLeMul).trans (hG.growth_le_step h4)
    exact_mod_cast hGG'.le h5 (by norm_num)
  show X.volume3 E Φ X.D - X.volume3 E Φ v ≤ X'.volume3 E Φ' X'.D - X'.volume3 E Φ' v' + G' g'
  rw [hVolume2, hVolumeLift, hVolumeShift]
  linarith

end ArithmeticCore.V.Main7.stages2
