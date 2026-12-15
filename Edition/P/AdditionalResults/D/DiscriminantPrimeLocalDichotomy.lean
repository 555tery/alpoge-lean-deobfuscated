/- Reading edition
Shows that an odd discriminant prime yields either a nonunit parameter or complement at a
place above it, or distinct conjugates congruent at a suitable place.
-/

import Mathlib
import P.AdditionalResults.D.DiscriminantPrimesAndInertia
import P.AdditionalResults.A.AdicRamificationAndRadicalMonotonicity
import P.AdditionalResults.J.JointHeightAndAdicAbsoluteValues

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F.DiscriminantEstimates

open NumberField IsDedekindDomain

theorem pow_eq_one_iff_of_pos_exponent {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c = 1 ↔ t = 1 :=
  pow_eq_one_iff_of_nonneg ht hc.ne'

theorem pow_lt_one_iff_of_pos_exponent {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c < 1 ↔ t < 1 :=
  pow_lt_one_iff_of_nonneg ht hc.ne'

theorem pow_le_one_iff_of_pos_exponent {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c ≤ 1 ↔ t ≤ 1 :=
  pow_le_one_iff_of_nonneg ht hc.ne'

theorem nat_mem_prime_of_adic_power {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (φ : E →+* L) (w : HeightOneSpectrum (𝓞 L)) (w0 : HeightOneSpectrum (𝓞 E)) (c : ℕ)
    (hc : 0 < c) (hwc : ∀ x : E, Core.adicAbs2 w (φ x) = Core.adicAbs2 w0 x ^ c) (p : ℕ)
    (hPMem9 : (p : 𝓞 L) ∈ w.asIdeal) : (p : 𝓞 E) ∈ w0.asIdeal := by
  obtain ⟨_, _, _, hAbsProp, _, _⟩ := CyclicIsogenyBounds.G.adic_absolute_value_properties L w
  obtain ⟨_, _, _, hESpec, _, _⟩ := CyclicIsogenyBounds.G.adic_absolute_value_properties E w0
  have h1 : Core.adicAbs2 w ((p : ℤ) : L) < 1 := ((hAbsProp (p : ℤ)).2).mp (by simpa using hPMem9)
  have h2 : Core.adicAbs2 w0 ((p : ℤ) : E) < 1 := by
    have h3 := hwc ((p : ℤ) : E)
    rw [map_intCast] at h3
    rw [h3] at h1
    exact (pow_lt_one_iff_of_pos_exponent (AbsoluteValue.nonneg _ _) hc).1 h1
  simpa using ((hESpec (p : ℤ)).2).mpr h2

theorem local_place_of_prime_dvd_discr : ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L]
    [NumberField L] [IsGalois ℚ L] (ι : F →+* L),
    ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (ratAdjoin lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (AuxVar2 ι τ)),
          (p : 𝓞 (AuxVar2 ι τ)) ∈ w.asIdeal ∧ CongruentMod w (AuxVar2.left ι τ lam) (AuxVar2.right ι τ lam) ∧
          ∀ a : F, Core.adicAbs2 w (AuxVar2.left ι τ a) ≤ 1 →
            Core.adicAbs2 w (AuxVar2.right ι τ a - AuxVar2.left ι τ a) < 1) := by
  intro F _ _ lam L _ _ _ ι p hp hp2 hdvd
  rcases CyclicIsogenyBounds.F.galois_discriminant_prime_dichotomy F lam L ι p hp hp2 hdvd with ⟨v, hvSpec, hvCong⟩ | ⟨s, hs, w, hPMem9, hcong, hBounds2⟩
  · left
    obtain ⟨w0, c, hc, hwc⟩ := CyclicIsogenyBounds.G.adic_abs_restriction F L ι v
    obtain ⟨hAbsFirst, _, _, _, hAbsFifth, _⟩ := CyclicIsogenyBounds.G.adic_absolute_value_properties F w0
    have hp0 := nat_mem_prime_of_adic_power ι v w0 c hc hwc p hvSpec
    refine ⟨w0, hp0, ?_, ?_⟩
    · by_contra hno
      simp only [not_or, not_not] at hno
      have e1 : Core.adicAbs2 w0 lam = 1 := (hAbsFirst lam).2 hno.1
      have e2 : Core.adicAbs2 w0 (1 - lam) = 1 := (hAbsFirst _).2 hno.2
      rcases hvCong with h | h
      · exact h (by rw [hwc, e1, one_pow])
      · exact h (by rw [← map_one ι, ← map_sub, hwc, e2, one_pow])
    · exact Real.log_le_log (by exact_mod_cast hp.pos) (hAbsFifth p hp hp0).1
  · right
    set τ : F →+* L := (s : L →+* L).comp ι with hτ
    refine ⟨τ, hs, ?_⟩
    obtain ⟨w0, c, hc, hwc⟩ := CyclicIsogenyBounds.G.adic_abs_restriction (AuxVar2 ι τ) L (algebraMap (AuxVar2 ι τ) L) w
    have hl : ∀ a : F, algebraMap (AuxVar2 ι τ) L (AuxVar2.left ι τ a) = ι a := fun _ => rfl
    have hr : ∀ a : F, algebraMap (AuxVar2 ι τ) L (AuxVar2.right ι τ a) = s (ι a) := fun _ => rfl
    have hnn : ∀ y : AuxVar2 ι τ, 0 ≤ Core.adicAbs2 w0 y := fun _ => AbsoluteValue.nonneg _ _
    have hdiff : ∀ a : F, algebraMap (AuxVar2 ι τ) L (AuxVar2.right ι τ a - AuxVar2.left ι τ a) = s (ι a) - ι a :=
      fun a => by rw [map_sub, hl, hr]
    refine ⟨w0, nat_mem_prime_of_adic_power _ w w0 c hc hwc p hPMem9, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have h := hcong.1
      rw [show (2 : L) = algebraMap (AuxVar2 ι τ) L 2 from (map_ofNat _ 2).symm, hwc] at h
      exact (pow_eq_one_iff_of_pos_exponent (hnn _) hc).1 h
    · have h := hcong.2.1
      rw [← hl, hwc] at h
      exact (pow_eq_one_iff_of_pos_exponent (hnn _) hc).1 h
    · have h := hcong.2.2.1
      rw [← hl, ← map_one (algebraMap (AuxVar2 ι τ) L), ← map_sub, hwc] at h
      exact (pow_eq_one_iff_of_pos_exponent (hnn _) hc).1 h
    · have h := hcong.2.2.2
      rw [← hdiff, hwc] at h
      exact (pow_lt_one_iff_of_pos_exponent (hnn _) hc).1 h
    · intro a ha
      have h1 : Core.adicAbs2 w (ι a) ≤ 1 := by
        rw [← hl, hwc]
        exact (pow_le_one_iff_of_pos_exponent (hnn _) hc).2 ha
      have h2 := hBounds2 (ι a) h1
      rw [← hdiff, hwc] at h2
      exact (pow_lt_one_iff_of_pos_exponent (hnn _) hc).1 h2

end CyclicIsogenyBounds.F.DiscriminantEstimates
