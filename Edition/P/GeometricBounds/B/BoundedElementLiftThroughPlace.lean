/- Reading edition
Shows that bounded-size elements over a non-exceptional specialization satisfy a
bounded-degree root-closed polynomial, and that such elements in the residue field lift to
bounded elements through the place.
-/

import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone.BoundedLiftThroughPlace
open MvPolynomial Module ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

variable {n : ℕ}

private theorem eval_map_option_equiv_left_eq_aeval2 {R : Type} [CommRing R] (H : MvPolynomial (Option (Fin n)) ℤ)
    (u : Fin n → R) (y : R) :
    ((optionEquivLeft ℤ (Fin n) H).map (aeval u).toRingHom).eval y = aeval (fun o => o.elim y u) H := by
  simp only [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private theorem ring_hom_comp_aeval {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (u : Fin n → R) :
    ρ.comp (aeval (R := ℤ) u).toRingHom = (aeval (R := ℤ) (ρ ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; simp

private theorem bounded_option_equiv_left_coeff2 {s : ℕ} {H : MvPolynomial (Option (Fin n)) ℤ} (hH : Bounded2 s H) (k : ℕ) :
    Bounded2 s ((optionEquivLeft ℤ (Fin n) H).coeff k) := by
  classical
  set P := (optionEquivLeft ℤ (Fin n) H).coeff k with hP
  have hmem : ∀ m ∈ P.support, Finsupp.optionElim k m ∈ H.support := fun m hm =>
    (MvPolynomial.mem_support_coeff_optionEquivLeft ℤ).1 hm
  have hcoeff : ∀ m, P.coeff m = H.coeff (Finsupp.optionElim k m) := fun m =>
    MvPolynomial.optionEquivLeft_coeff_coeff ℤ H k m
  have hinj : Function.Injective (Finsupp.optionElim (α := Fin n) (M := ℕ) k) := by
    intro m m' h
    ext i
    have := congrArg (fun f => f (some i)) h
    simpa using this
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ hH.1
    apply Finset.sup_le
    intro m hm
    refine le_trans ?_ (MvPolynomial.le_totalDegree (hmem m hm))
    rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.some_optionElim]
    exact Nat.le_add_left _ _
  · refine le_trans ?_ hH.2
    calc ∑ m ∈ P.support, (P.coeff m).natAbs
        = ∑ a ∈ P.support.image (Finsupp.optionElim k), (H.coeff a).natAbs := by
          rw [Finset.sum_image (fun x _ y _ h => hinj h)]
          simp [hcoeff]
      _ ≤ ∑ a ∈ H.support, (H.coeff a).natAbs := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 ha
            exact hmem m hm
          · intros
            exact Nat.zero_le _

private theorem aeval_leadingCoeff_ne_zero {M : Type} [CommRing M] {s : ℕ} {t : Fin n → M}
    (ht : ¬ Exceptional2 s t) {H : MvPolynomial (Option (Fin n)) ℤ} (hH : Bounded2 s H)
    (hp : optionEquivLeft ℤ (Fin n) H ≠ 0) : aeval t (optionEquivLeft ℤ (Fin n) H).leadingCoeff ≠ 0 :=
  fun h => ht ⟨_, Polynomial.leadingCoeff_ne_zero.2 hp, bounded_option_equiv_left_coeff2 hH _, h⟩

private theorem nat_degree_option_equiv_left_le {s : ℕ} {H : MvPolynomial (Option (Fin n)) ℤ} (hH : Bounded2 s H) :
    (optionEquivLeft ℤ (Fin n) H).natDegree ≤ s := by
  rw [MvPolynomial.natDegree_optionEquivLeft]
  exact (MvPolynomial.degreeOf_le_totalDegree H none).trans hH.1

private theorem val_eq_map_of_mem {K M : Type} [Field K] [Field M] (z : ScaledPoint K M) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  unfold ScaledPoint.val
  simp [h]

private theorem scaled_point_val_zero3 {K M : Type} [Field K] [Field M] (z : ScaledPoint K M) : z.val 0 = 0 := by
  rw [val_eq_map_of_mem z z.A.zero_mem]
  exact z.φ.map_zero

theorem exists_bounded_annihilating_poly {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n s : ℕ} (t : Fin n → F)
    (ht : ¬ Exceptional2 s t) (v : Ω) (hWitness : AlgOfSize2 s (algebraMap F Ω ∘ t) v) :
    ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ s ∧ Polynomial.aeval v q = 0 ∧
      ∀ y : Ω, Polynomial.aeval y q = 0 → AlgOfSize2 s (algebraMap F Ω ∘ t) y := by
  obtain ⟨H, hHNonneg, hErrorBound, hVecAux⟩ := hWitness
  have hp0 : optionEquivLeft ℤ (Fin n) H ≠ 0 := by
    simpa using (optionEquivLeft ℤ (Fin n)).injective.ne hHNonneg
  have hlead := aeval_leadingCoeff_ne_zero ht hErrorBound hp0
  have key : ∀ y : Ω, Polynomial.aeval y ((optionEquivLeft ℤ (Fin n) H).map (aeval t).toRingHom) =
      aeval (fun o => o.elim y (algebraMap F Ω ∘ t)) H := by
    intro y
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map, ring_hom_comp_aeval,
      eval_map_option_equiv_left_eq_aeval2]
  refine ⟨(optionEquivLeft ℤ (Fin n) H).map (aeval t).toRingHom, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hlead
    have := congrArg (fun q : Polynomial F => q.coeff (optionEquivLeft ℤ (Fin n) H).natDegree) h
    simpa [Polynomial.coeff_map, Polynomial.leadingCoeff] using this
  · exact Polynomial.natDegree_map_le.trans (nat_degree_option_equiv_left_le hErrorBound)
  · rw [key]
    exact hVecAux
  · intro y hy
    exact ⟨H, hHNonneg, hErrorBound, by rw [← key y]; exact hy⟩

theorem exists_bounded_lift_of_place {K M : Type} [Field K] [Field M] {n : ℕ} (τ : Fin n → K) (z : ScaledPoint K M) (s : ℕ)
    (t : Fin n → M)
    (hlift : ∀ (L : Type) [Field L] (ρ : K →+* L) (x : L), AlgOfSize2 s (ρ ∘ τ) x → ∃ a, AlgOfSize2 s τ a ∧ ρ a = x)
    (hA : ∀ f, AlgOfSize2 s τ f → f ∈ z.A) (hVal2 : ∀ P : MvPolynomial (Fin n) ℤ, z.val (aeval τ P) = aeval t P)
    (ht : ¬ Exceptional2 s t) (x : M) (hx : AlgOfSize2 s t x) : ∃ a, AlgOfSize2 s τ a ∧ z.val a = x := by
  classical
  obtain ⟨H, hHNonneg, hErrorBound, hHx⟩ := hx
  have hp0 : optionEquivLeft ℤ (Fin n) H ≠ 0 := by
    simpa using (optionEquivLeft ℤ (Fin n)).injective.ne hHNonneg
  have hlead := aeval_leadingCoeff_ne_zero ht hErrorBound hp0
  set Hp := optionEquivLeft ℤ (Fin n) H with hHp
  set p : Polynomial K := Hp.map (aeval τ).toRingHom with hp
  have hRoot5 : ∀ a, p.eval a = 0 → AlgOfSize2 s τ a := fun a ha =>
    ⟨H, hHNonneg, hErrorBound, by rw [← eval_map_option_equiv_left_eq_aeval2]; exact ha⟩
  have hc : (aeval τ).toRingHom Hp.leadingCoeff ≠ 0 := by
    intro h
    apply hlead
    rw [← hVal2]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h, scaled_point_val_zero3]
  have hLeadingCoeff7 : p.leadingCoeff = (aeval τ).toRingHom Hp.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hc
  have hSign2 : p ≠ 0 := by
    intro h
    apply hc
    rw [← hLeadingCoeff7, h, Polynomial.leadingCoeff_zero]
  have hcard : Multiset.card p.roots = p.natDegree := by
    let ρ := algebraMap K (AlgebraicClosure K)
    have imported_bound_spec : ∀ y ∈ (p.map ρ).roots, y ∈ ρ.range := by
      intro y hy
      have hy' : (p.map ρ).eval y = 0 := (Polynomial.mem_roots (Polynomial.map_ne_zero hSign2)).1 hy
      rw [hp, Polynomial.map_map, ring_hom_comp_aeval, eval_map_option_equiv_left_eq_aeval2] at hy'
      obtain ⟨a, -, ha⟩ := hlift (AlgebraicClosure K) ρ y ⟨H, hHNonneg, hErrorBound, hy'⟩
      exact ⟨a, ha⟩
    have h1 := Polynomial.filter_roots_map_range_eq_map_roots (f := ρ) ρ.injective p
    rw [Multiset.filter_eq_self.2 imported_bound_spec] at h1
    rw [← IsAlgClosed.card_roots_map_eq_natDegree_of_injective p ρ.injective, h1, Multiset.card_map]
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  have hrAux3 : ∀ a ∈ p.roots, a ∈ z.A := fun a ha => hA a (hRoot5 a ((Polynomial.mem_roots hSign2).1 ha))
  have hlAux : p.leadingCoeff ∈ z.A := by
    by_contra h
    apply hlead
    rw [← hVal2]
    have : z.val p.leadingCoeff = 0 := by unfold ScaledPoint.val; simp [h]
    rw [hLeadingCoeff7, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    exact this
  let levelA : Multiset z.A := p.roots.attach.map (fun a => ⟨a.1, hrAux3 a.1 a.2⟩)
  let m : Polynomial z.A := (levelA.map (fun a => Polynomial.X - Polynomial.C a)).prod
  have hm : m.map z.A.subtype = (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod := by
    simp only [m, levelA, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    congr 1
    conv_rhs => rw [← Multiset.attach_map_val p.roots, Multiset.map_map]
    rfl
  have hCoeffBound : ∀ k, p.coeff k = p.leadingCoeff * (m.coeff k : K) := by
    intro k
    conv_lhs => rw [← hfac, ← hm]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    rfl
  have hq : Hp.map (aeval t).toRingHom = Polynomial.C (z.φ ⟨_, hlAux⟩) * m.map z.φ := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map, ← map_mul]
    have h2 : (aeval t).toRingHom (Hp.coeff k) = z.val (p.coeff k) := by
      rw [hp, Polynomial.coeff_map]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hVal2]
    rw [h2, hCoeffBound k]
    have hmem : p.leadingCoeff * (m.coeff k : K) ∈ z.A := z.A.mul_mem hlAux (m.coeff k).2
    rw [val_eq_map_of_mem z hmem]
    rfl
  have hxq : (Hp.map (aeval t).toRingHom).eval x = 0 := by
    rw [eval_map_option_equiv_left_eq_aeval2]
    exact hHx
  have hPhiAux12 : z.φ ⟨_, hlAux⟩ ≠ 0 := by
    rw [← val_eq_map_of_mem z hlAux, hLeadingCoeff7, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hVal2]
    exact hlead
  rw [hq, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, or_iff_right hPhiAux12] at hxq
  simp only [m, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_multiset_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hxq
  obtain ⟨a, ha, hxa⟩ := hxq
  simp only [levelA, Multiset.mem_map, Multiset.mem_attach, true_and] at ha
  obtain ⟨⟨b, hb⟩, rfl⟩ := ha
  refine ⟨b, hRoot5 b ((Polynomial.mem_roots hSign2).1 hb), ?_⟩
  rw [val_eq_map_of_mem z (hrAux3 b hb)]
  exact (sub_eq_zero.1 hxa).symm

end ArithmeticCore.MilnorWood2.Cone.BoundedLiftThroughPlace
