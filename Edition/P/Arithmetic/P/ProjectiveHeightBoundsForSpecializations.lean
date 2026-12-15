/- Reading edition
Defines a specialization height bound with exceptional points and discriminant terms, then
combines projective level estimates and matrix descent to obtain finite family bounds.
-/

import P.Arithmetic.V.ValuationControlledHeightReductions
import P.Arithmetic.S.SectionToSpecializationHeightTransfer

namespace ArithmeticCore.DoubleExpInput

open MvPolynomial NumberField Height Module V.Vojta HeightTransfer2 Brody2 EffectiveSectionBounds

variable {G G₁ G' : ℕ → ℕ}

def SpecializationHeightBound2 (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (X : ImportedHeightTransferSite M), Data2 g B e ![] → X.Size2 g → (∃ j, aeval X.x (B j) ≠ 0) → (0 < X.n → HasVolumeControlledRatios X B) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises2 X.x y → Exceptional2 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * count2 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem count_discriminant_bound_mono {M r a a' b b' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} {F : Type} [Field F]
    [NumberField F] {y : Fin (M + 1) → F} (ha : a ≤ a') (hb : b ≤ b') :
    a * count2 B e y + b * (1 + Real.log |(discr F : ℝ)|) ≤ a' * count2 B e y + b' * (1 + Real.log |(discr F : ℝ)|) :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ha)
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (one_le_one_add_log_abs_discr4 F)))

theorem data_mono_of_empty_family {M r g s : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} (hd : Data2 g B e ![])
    (h : g ≤ s) : Data2 s B e ![] :=
  ⟨hd.1.trans h, fun j => ⟨(hd.2.1 j).1, bounded_mono141 h (hd.2.1 j).2⟩, (·.elim0)⟩

theorem specialization_bound_of_projective_level {m₀ : ℕ → ℕ} (levels : OrderedLevels m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : ProjectiveHeights2.importedProjectiveLevelWith G) : SpecializationHeightBound2 G' := by
  intro g M r B e X hd hX ne gen F _ _ y hy
  have hM := hd.1
  have hG := hL.1
  have hn := X.basis_card_le_coord_count
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_growth g
  have hTwo : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.CoordinateDomination B m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.eq_top_of_empty_breakpoints n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M r X B e n₀ (fun j => (hd.2.1 j).1) ne (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.growth_le_step (show X.n ≤ G^[1] g by omega)), reg, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.growth_le_step (hG.val_add_le
    (hG.iterate_growth_le_tower le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_growth_iterate 2 _)))) (by norm_num)
  have ha : G (G^[2] g) ≤ G' g := hL.le (hG.growth_le_step le_rfl) (by norm_num)
  exact (level (G^[2] g) M r m B e X f (data_mono_of_empty_family hd (by omega)) (hX.mono (by omega)) m₁ m₂ ne sec ind F y hy).imp
    (exceptional_mono ha) fun h => h.trans (count_discriminant_bound_mono ha hb)

theorem bounded_specialisation_domain_of_lift (hG : Good G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (additionLawsExistIff : Size2.BoxEstimates G) (sectionFamily_exists : QuantitativeMatrixDescent G G₁)
    (field : SpecializationHeightBound2 G) : finiteFamilyBounds G' := by
  intro g M r B e hd F _ _ y hy ne
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := sectionFamily_exists (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have nine : G^[9] s ≤ G₁^[2] g := b.trans (h₁.growth_le_step (h₁.add_two_le_growth g))
  have top : s ≤ G₁^[2] g := (hG.le_growth_iterate 9 s).trans nine
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → HasVolumeControlledRatios X B
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.growth_le_step (h₁.val_add_le (top.trans
      (h₁.iterate_growth_le_tower le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.le_growth_iterate 2 _))))) (by norm_num)
    exact .inl (((field s M r B e X (data_mono_of_empty_family hd (by omega)) hX (ne.imp fun j => mt (sp _)) gen F y sp).resolve_left
      fun h => free (exceptional_mono one h)).trans (count_discriminant_bound_mono (hL.le (one.trans nine) (by norm_num)) hb))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := additionLawsExistIff.2.2.2.2.2.2.2.2.1 X.independentParameterField4 s _ X.x X.T ρ rfl hX (bounded_mono141 (by omega) hρ) h
  exact free ⟨H, H₀, bounded_mono141 one H₁, H₂ F y sp zero⟩

end ArithmeticCore.DoubleExpInput
