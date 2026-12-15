/- Reading edition
Proves a height inequality for dense families of nondegenerate points by induction on
removed relations, and defines theta systems with Galois actions, fixed torsion classes
and projection reductions.
-/

import P.ExplicitBounds.T.ThetaCoordinatesAndRationalThetaAxioms
import P.AdditionalResults.S.SmallRelationHeightBounds

namespace IteratedDegreeBounds

open HeightFunctions MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι →
    MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
private theorem nondegenerate_erase_update2 [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : HasFiniteDegreeSteps (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ}
      (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    HasFiniteDegreeSteps (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, derivAlong_rename, residueRatio, Finset.sum_eq_single s (fun t _ ht => by
      simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have hlNotMem : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => hlNotMem (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [hlNotMem])

private theorem height_bound_induction (h : EliminationBound e C) (hf : Injective f) {P : Set (ι →
    F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, HasFiniteDegreeSteps f (fun b => stableLead z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, IsPolyBasis f (fun b => stableLead z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (restrictedTuple v))
    {T : ℕ} (hd : HasDenseRange r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t →
      Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, Small2 Sum.isLeft n (R b)) → (∀ i ∉ A, Small2 (fun _ => ()) n (G i)) →
      HasFiniteDegreeSteps (Subtype.val : A → Z) G z → (exists_power_series_correction e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
        (∑ m ∈ Finset.range T, C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : exists_power_series_correction e n ≤ T := (le_iterate_correction e t _).trans hT
  have hs : n ≤ exists_power_series_correction e n := le_iterate_correction e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ Small2 glue2 (e n) H ∧
    stableLead (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, hSum21⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := exists_small_relation_of_specialize_zero h0
      (by simpa using small_rename_of_injective (β' :=
        fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) hSum21
    obtain ⟨G', h4, h5, s, hCont20⟩ := exists_small_relation_nonsingular h1 h2 h3
    refine ih (exists_power_series_correction e n) _ _ (by
      have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => structure_constant_bound_mono (hR b hb) hs) (fun i hi => ?_) (nondegenerate_erase_update2 hz h5 hCont20) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact small_rename_of_injective (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (structure_constant_bound_mono h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact structure_constant_bound_mono (hG i (by simpa [his] using hi)) hs
  have hCardLe : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := exists_finset_small_polys (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add hCardLe (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn)
      (e n)
  obtain ⟨x, hx, hxSpec⟩ :=
    hd ((S.filter fun H => H ≠ 0 ∧ Small2 glue2 (e n) H).image (stableLead (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (totalDegree_specialize_le2 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, IsBlockHomogeneous.stableLead _ this.2.1⟩)
  obtain ⟨H, h0, hH, hSum21⟩ | ⟨v, hWitness, hI⟩ := relation_or_minor_height_bound h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd hSum21 (hxSpec _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2,
      h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (restrictedTuple (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (hWitness j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ,
      mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have h5 : 0 ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have hCont20 : C n (finrank ℚ F) ≤ ∑ m ∈ Finset.range T, C m (finrank ℚ F) :=
    Finset.single_le_sum (f := fun m => C m (finrank ℚ F)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold exists_power_series_correction; omega) hT'))
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hCont20) h5,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hCardLe) h3]

theorem height_bound_of_dense_points (h : EliminationBound e C) (hf : Injective f)
    (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, Small2 Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, HasFiniteDegreeSteps f (fun b => stableLead z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, IsPolyBasis f (fun b => stableLead z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (restrictedTuple v))
    (hd : HasDenseRange r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
      (∑ m ∈ Finset.range (bound e n), C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) :=
  height_bound_induction h hf hμ hP hd (n + 1) n Finset.univ 0
    (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end IteratedDegreeBounds

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (RationalCoordinatePair (Fin g)))

def IsPeriodicThetaForm (q : ℕ) (F : RealCoordinatePair (Fin g) → ℂ) : Prop :=
  IsThetaForm Ω q F ∧ ∀ l ∈ L, twisted_translate q (rationalToRealPair l) F = F

noncomputable def coordinate10 (r : ℕ) (t : RationalCoordinatePair (Fin g)) (a : RealCoordinatePair (Fin g)) : ℂ :=
  twisted_translate 1 (rationalToRealPair t) (theta7 Ω) ((r : ℝ) • a)

variable {L}

def MapsDivided (u : AddMonoid.End (RationalCoordinatePair (Fin g) ⧸ L)) (n : ℕ) (a a' : RationalCoordinatePair (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : RationalCoordinatePair (Fin g)) = ((n : ℚ)⁻¹ • a' : RationalCoordinatePair (Fin g))

def GaloisCompatible (σ : RingAut ℂ) (u : AddMonoid.End (RationalCoordinatePair (Fin g) ⧸ L))
    (F F' : RealCoordinatePair (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', MapsDivided u n a a' → σ (F (rationalToRealPair a)) = F' (rationalToRealPair a')

end

structure GaloisThetaSystem (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (RationalCoordinatePair (Fin g))
  action : Γ →* AddMonoid.End (RationalCoordinatePair (Fin g) ⧸ lattice)
  isPeriodMatrix : IsPeriodMatrix Ω
  ne_zero : k ≠ 0
  le : lattice ≤ integerLattice2 _
  exponent : ∀ l ∈ integerLattice2 _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', MapsDivided (action σ) n a a' → MapsDivided (action σ) n b b' →
    σ.1 (expPiI (rationalSymplecticPairing a b : ℚ)) = expPiI (rationalSymplecticPairing a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', IsPeriodicThetaForm Ω lattice (r ^ 2) F ∧
    IsPeriodicThetaForm Ω lattice (r ^ 2) F' ∧
    GaloisCompatible σ.1 (action σ) F F'

namespace GaloisThetaSystem

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : GaloisThetaSystem g k Γ)

def fixedPoints2 : Set (RationalCoordinatePair (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def VanishingOnFixedImpliesZero2 (r : ℕ) : Prop := ∀ F, IsPeriodicThetaForm X.Ω X.lattice (r ^ 2) F →
  (∀ a : RationalCoordinatePair (Fin g), (a : RationalCoordinatePair (Fin g) ⧸ X.lattice) ∈ X.fixedPoints2 →
    F (rationalToRealPair a) = 0) → F = 0

structure IsAdmissibleProjector (p : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    periodMap X.Ω (rationalToRealPair (p a)) = N *ᵥ periodMap X.Ω (rationalToRealPair a)
  adjoint : ∀ a b, rationalSymplecticPairing (p a) b = rationalSymplecticPairing a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  hFixed67 : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end GaloisThetaSystem

def HasComputableTorsionCover : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K),
  dimension6 A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : GaloisThetaSystem (8 * dimension6 A) 1 Γ),
    Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : GeometricPoints2 A | IsOfFinAddOrder P ∧ ∀ s : absoluteFixingGroup2 K,
      s • P = P}.encard ≤ X.fixedPoints2.encard

def FullGroupFixedClassReduction : Prop := ∀ g Γ (X : GaloisThetaSystem g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : GaloisThetaSystem (g * Γ.index) 1 ⊤, X.fixedPoints2.encard ≤ Y.fixedPoints2.encard

def HasComputableSeparationBound : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : GaloisThetaSystem g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.VanishingOnFixedImpliesZero2 r → ∃ p, X.IsAdmissibleProjector p (H t).factorial ∧
    ∀ y ∈ X.fixedPoints2, ∃ a, (H t).factorial • y = (p a : RationalCoordinatePair (Fin g))

def ReducesDimension : Prop := ∀ g k c Γ (X : GaloisThetaSystem g k Γ) p, c ≠ 0 → X.IsAdmissibleProjector p c →
  ∃ g' < g, ∃ Y : GaloisThetaSystem g' (k * k * c) Γ,
    {y ∈ X.fixedPoints2 | ∃ a, y = (p a : RationalCoordinatePair (Fin g))}.encard ≤ Y.fixedPoints2.encard

end Reduction24

end
