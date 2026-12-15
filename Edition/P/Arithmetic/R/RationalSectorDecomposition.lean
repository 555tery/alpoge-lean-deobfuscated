/- Reading edition
Splits angular sectors into narrower sectors and constructs primitive integer rays to
represent their rational points as finite unions of pieces.
-/

import P.Arithmetic.A.AngularSectorPackingFramework

noncomputable section
namespace ArithmeticCore.Deduction2.SectorPacking2
open ArithmeticCore.Deduction2.sourceSectorPacking Real

namespace SectorDecomposition

theorem source_sector_eq_union {s m t : ℝ} (h1 : s ≤ m) (h2 : m ≤ t) :
    sourceSector s t = sourceSector s m ∪ sourceSector m t := by
  ext z
  constructor
  · rintro ⟨r, θ, hr, hs, ht, rfl⟩
    rcases le_total θ m with h | h
    · exact Or.inl ⟨r, θ, hr, hs, h, rfl⟩
    · exact Or.inr ⟨r, θ, hr, h, ht, rfl⟩
  · rintro (⟨r, θ, hr, hs, ht, rfl⟩ | ⟨r, θ, hr, hs, ht, rfl⟩)
    · exact ⟨r, θ, hr, hs, ht.trans h2, rfl⟩
    · exact ⟨r, θ, hr, h1.trans hs, ht, rfl⟩

theorem finite_piece_union_closed {A B : Set (ℚ × ℚ)} (hA : HasUnimodularSectorCover A) (hB :
    HasUnimodularSectorCover B) : HasUnimodularSectorCover (A ∪ B) := by
  obtain ⟨P, hP, hA3⟩ := hA
  obtain ⟨Q, -, hQRelation⟩ := hB
  refine ⟨P ++ Q, by simp [hP], fun z => ?_⟩
  rw [Set.mem_union, hA3, hQRelation]
  constructor
  · rintro (⟨p, hp, hz⟩ | ⟨p, hp, hz⟩)
    · exact ⟨p, List.mem_append_left _ hp, hz⟩
    · exact ⟨p, List.mem_append_right _ hp, hz⟩
  · rintro ⟨p, hp, hz⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact Or.inl ⟨p, hp, hz⟩
    · exact Or.inr ⟨p, hp, hz⟩

theorem mem_sector_iff_cross_nonneg {a b : ℝ} (hab : 0 < b - a) (hπ : b - a < π) (z₁ z₂ : ℝ) :
    (z₁, z₂) ∈ sourceSector a b ↔ 0 ≤ cos a * z₂ - sin a * z₁ ∧ 0 ≤ z₁ * sin b - z₂ * cos b := by
  constructor
  · rintro ⟨r, θ, hr, h1, h2, hz⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    have e1 : cos a * (r * sin θ) - sin a * (r * cos θ) = r * sin (θ - a) := by
      rw [sin_sub]
      ring
    have e2 : r * cos θ * sin b - r * sin θ * cos b = r * sin (b - θ) := by
      rw [sin_sub]
      ring
    rw [e1, e2]
    exact ⟨mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)),
      mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))⟩
  · rintro ⟨h1, h2⟩
    by_cases hz : z₁ = 0 ∧ z₂ = 0
    · obtain ⟨rfl, rfl⟩ := hz
      exact ⟨0, a, le_rfl, le_rfl, by linarith, by simp⟩
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ⟨z₁, z₂⟩ := ⟨_, rfl⟩
    have hc0 : c ≠ 0 := fun h => hz ⟨by simpa [hc] using congrArg Complex.re h,
      by simpa [hc] using congrArg Complex.im h⟩
    have hr : 0 < ‖c‖ := norm_pos_iff.2 hc0
    obtain ⟨hThetaLe, hGAux6⟩ := toIcoMod_mem_Ico two_pi_pos a (Complex.arg c)
    have hsub := self_sub_toIcoMod two_pi_pos a (Complex.arg c)
    rw [zsmul_eq_mul] at hsub
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = toIcoMod two_pi_pos a (Complex.arg c) := ⟨_, rfl⟩
    rw [← hθ] at hThetaLe hGAux6 hsub
    have hThetaEq13 : θ = Complex.arg c - (toIcoDiv two_pi_pos a (Complex.arg c) : ℝ) * (2 * π) := by
      linarith
    have hx : z₁ = ‖c‖ * cos θ := by
      rw [hThetaEq13, cos_sub_int_mul_two_pi, Complex.norm_mul_cos_arg, hc]
    have hy : z₂ = ‖c‖ * sin θ := by
      rw [hThetaEq13, sin_sub_int_mul_two_pi, Complex.norm_mul_sin_arg, hc]
    have s1 : ‖c‖ * sin (θ - a) = cos a * z₂ - sin a * z₁ := by
      rw [sin_sub, hx, hy]
      ring
    have s2 : ‖c‖ * sin (b - θ) = z₁ * sin b - z₂ * cos b := by
      rw [sin_sub, hx, hy]
      ring
    have htLower : θ - a ≤ π := by
      by_contra h
      rw [not_le] at h
      have h3 : sin (θ - a - 2 * π) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      rw [sin_sub_two_pi] at h3
      nlinarith
    have hSq : θ ≤ b := by
      by_contra h
      rw [not_le] at h
      have h3 : sin (b - θ) < 0 := sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
      nlinarith
    exact ⟨‖c‖, θ, hr.le, hThetaLe, hSq, Prod.ext hx hy⟩

theorem exists_piece_of_primitive_ray (w₁ w₂ x y σ : ℤ) (hb : x * w₁ + y * w₂ = 1) (hσ : σ = 1 ∨ σ = -1) (v₁ v₂ : ℝ)
    (hWitness : 0 < (σ : ℝ) * (w₁ * v₂ - w₂ * v₁)) :
    ∃ p : UnimodularSectorPiece, ∀ z : ℚ × ℚ, z ∈ p.set ↔
      0 ≤ (σ : ℝ) * (w₁ * (z.2 : ℝ) - w₂ * (z.1 : ℝ)) ∧
        0 ≤ (σ : ℝ) * ((z.1 : ℝ) * v₂ - (z.2 : ℝ) * v₁) := by
  have hbAux2 : (x : ℝ) * w₁ + y * w₂ = 1 := by exact_mod_cast hb
  obtain ⟨m, hm⟩ := exists_nat_gt (-((x : ℝ) * v₁ + y * v₂) / ((σ : ℝ) * (w₁ * v₂ - w₂ * v₁)))
  rw [div_lt_iff₀ hWitness] at hm
  have hA : 0 < ((x : ℝ) - m * σ * w₂) * v₁ + ((y : ℝ) + m * σ * w₁) * v₂ := by
    have e : ((x : ℝ) - m * σ * w₂) * v₁ + ((y : ℝ) + m * σ * w₁) * v₂ =
        ((x : ℝ) * v₁ + y * v₂) + m * ((σ : ℝ) * (w₁ * v₂ - w₂ * v₁)) := by ring
    rw [e]
    linarith
  have hDetAux4 : (x - m * σ * w₂) * (σ * w₁) - (y + m * σ * w₁) * (-(σ * w₂)) = σ := by
    linear_combination σ * hb
  refine ⟨⟨x - m * σ * w₂, y + m * σ * w₁, -(σ * w₂), σ * w₁,
    ((σ : ℝ) * (w₁ * v₂ - w₂ * v₁)) / (((x : ℝ) - m * σ * w₂) * v₁ + ((y : ℝ) + m * σ * w₁) * v₂),
    by rw [hDetAux4]; exact hσ, div_pos hWitness hA⟩, fun z => ?_⟩
  have key : (σ : ℝ) * (w₁ * v₂ - w₂ * v₁) * (((x : ℝ) - m * σ * w₂) * z.1 + ((y : ℝ) + m * σ * w₁) * z.2) -
      (((x : ℝ) - m * σ * w₂) * v₁ + ((y : ℝ) + m * σ * w₁) * v₂) * (-((σ : ℝ) * w₂) * z.1 + σ * w₁ * z.2) =
      σ * ((z.1 : ℝ) * v₂ - (z.2 : ℝ) * v₁) := by
    linear_combination (σ : ℝ) * ((z.1 : ℝ) * v₂ - (z.2 : ℝ) * v₁) * hbAux2
  simp only [UnimodularSectorPiece.set, slopeSector, Set.mem_ofPred_eq]
  rw [← Rat.cast_nonneg (K := ℝ)]
  push_cast
  refine and_congr ⟨fun h => by linarith, fun h => by linarith⟩ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hA]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem exists_primitive_ray_between {u₁ secondVolume v₁ v₂ : ℝ} (hu₁ : |u₁| ≤ 1) (hu₂ : |secondVolume| ≤ 1) (hv₁ : |v₁| ≤ 1)
    (hv₂ : |v₂| ≤ 1) (hD : 0 < u₁ * v₂ - secondVolume * v₁) :
    ∃ w₁ w₂ x y : ℤ, x * w₁ + y * w₂ = 1 ∧ 0 < u₁ * w₂ - secondVolume * w₁ ∧ 0 < w₁ * v₂ - w₂ * v₁ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / (u₁ * v₂ - secondVolume * v₁))
  rw [div_lt_iff₀ hD] at hN
  obtain ⟨X₁, hX₁⟩ : ∃ X : ℝ, X = N * (u₁ + v₁) := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X : ℝ, X = N * (secondVolume + v₂) := ⟨_, rfl⟩
  have he₁ : |(⌊X₁⌋ : ℝ) - X₁| ≤ 1 :=
    abs_le.2 ⟨by linarith [Int.lt_floor_add_one X₁], by linarith [Int.floor_le X₁]⟩
  have he₂ : |(⌊X₂⌋ : ℝ) - X₂| ≤ 1 :=
    abs_le.2 ⟨by linarith [Int.lt_floor_add_one X₂], by linarith [Int.floor_le X₂]⟩
  have small : ∀ a e : ℝ, |a| ≤ 1 → |e| ≤ 1 → -1 ≤ a * e ∧ a * e ≤ 1 := fun a e ha he =>
    abs_le.1 (by rw [abs_mul]; exact (mul_le_mul ha he (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hW₁ : 0 < u₁ * (⌊X₂⌋ : ℝ) - secondVolume * (⌊X₁⌋ : ℝ) := by
    have e : u₁ * (⌊X₂⌋ : ℝ) - secondVolume * (⌊X₁⌋ : ℝ) = N * (u₁ * v₂ - secondVolume * v₁) +
        u₁ * ((⌊X₂⌋ : ℝ) - X₂) - secondVolume * ((⌊X₁⌋ : ℝ) - X₁) := by
      rw [hX₁, hX₂]
      ring
    rw [e]
    linarith [small u₁ _ hu₁ he₂, small secondVolume _ hu₂ he₁]
  have hW₂ : 0 < (⌊X₁⌋ : ℝ) * v₂ - (⌊X₂⌋ : ℝ) * v₁ := by
    have e : (⌊X₁⌋ : ℝ) * v₂ - (⌊X₂⌋ : ℝ) * v₁ = N * (u₁ * v₂ - secondVolume * v₁) +
        v₂ * ((⌊X₁⌋ : ℝ) - X₁) - v₁ * ((⌊X₂⌋ : ℝ) - X₂) := by
      rw [hX₁, hX₂]
      ring
    rw [e]
    linarith [small v₂ _ hv₂ he₁, small v₁ _ hv₁ he₂]
  have H : 0 < Int.gcd ⌊X₁⌋ ⌊X₂⌋ := Nat.pos_of_ne_zero fun h => by
    rw [Int.gcd_eq_zero_iff] at h
    rw [h.1, h.2] at hW₁
    simp at hW₁
  obtain ⟨g, w₁, w₂, hg, hgcd, h1, h2⟩ := Int.exists_gcd_one' H
  have hb := Int.gcd_eq_gcd_ab w₁ w₂
  rw [hgcd] at hb
  have hgAux : (0 : ℝ) < g := by exact_mod_cast hg
  rw [h1, h2] at hW₁ hW₂
  push_cast at hW₁ hW₂
  refine ⟨w₁, w₂, w₁.gcdA w₂, w₁.gcdB w₂, by push_cast at hb; linarith, ?_, ?_⟩
  · have h3 : 0 < (u₁ * w₂ - secondVolume * w₁) * g := by linarith
    exact (mul_pos_iff_of_pos_right hgAux).1 h3
  · have h3 : 0 < ((w₁ : ℝ) * v₂ - w₂ * v₁) * g := by linarith
    exact (mul_pos_iff_of_pos_right hgAux).1 h3

theorem sector_decomposition_of_width_le_one {s t : ℝ} (h1 : 0 < t - s) (h2 : t - s ≤ 1) :
    HasUnimodularSectorCover {z : ℚ × ℚ | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sourceSector s t} := by
  have hπ : t - s < π := by linarith [pi_gt_three]
  have hD : 0 < cos s * sin t - sin s * cos t := by
    have e : cos s * sin t - sin s * cos t = sin (t - s) := by
      rw [sin_sub]
      ring
    rw [e]
    exact sin_pos_of_pos_of_lt_pi h1 hπ
  obtain ⟨w₁, w₂, x, y, hb, hu, hWitness⟩ := exists_primitive_ray_between (abs_cos_le_one s) (abs_sin_le_one s)
    (abs_cos_le_one t) (abs_sin_le_one t) hD
  obtain ⟨p₁, hp₁⟩ := exists_piece_of_primitive_ray w₁ w₂ x y 1 hb (Or.inl rfl) (cos t) (sin t) (by simpa using hWitness)
  obtain ⟨p₂, hp₂⟩ := exists_piece_of_primitive_ray w₁ w₂ x y (-1) hb (Or.inr rfl) (cos s) (sin s) (by push_cast; linarith)
  refine ⟨[p₁, p₂], by simp, fun z => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_ofPred_eq, hp₁, hp₂, mem_sector_iff_cross_nonneg h1 hπ]
  push_cast
  simp only [one_mul, neg_one_mul]
  have rearrange : ((w₁ : ℝ) * sin t - w₂ * cos t) * (cos s * z.2 - sin s * z.1) =
      (cos s * w₂ - sin s * w₁) * (z.1 * sin t - z.2 * cos t) +
        (w₁ * z.2 - w₂ * z.1) * (cos s * sin t - sin s * cos t) := by ring
  have rearrange_rules : (cos s * (w₂ : ℝ) - sin s * w₁) * (z.1 * sin t - z.2 * cos t) =
      (cos s * z.2 - sin s * z.1) * (w₁ * sin t - w₂ * cos t) +
        (cos s * sin t - sin s * cos t) * (z.1 * w₂ - z.2 * w₁) := by ring
  constructor
  · rintro ⟨c1, c2⟩
    by_cases hw : 0 ≤ (w₁ : ℝ) * z.2 - w₂ * z.1
    · exact Or.inl ⟨hw, c2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨a1, c2⟩ | ⟨b1, b2⟩)
    · refine ⟨?_, c2⟩
      have h3 : 0 ≤ ((w₁ : ℝ) * sin t - w₂ * cos t) * (cos s * z.2 - sin s * z.1) := by
        rw [rearrange]
        exact add_nonneg (mul_nonneg hu.le c2) (mul_nonneg a1 hD.le)
      nlinarith
    · refine ⟨by linarith, ?_⟩
      have h3 : 0 ≤ (cos s * (w₂ : ℝ) - sin s * w₁) * (z.1 * sin t - z.2 * cos t) := by
        rw [rearrange_rules]
        exact add_nonneg (mul_nonneg (by linarith) hWitness.le) (mul_nonneg hD.le (by linarith))
      nlinarith

theorem sector_decomposition_of_width_le_succ (n : ℕ) : ∀ s t : ℝ, 0 < t - s → t - s ≤ n + 1 →
    HasUnimodularSectorCover {z : ℚ × ℚ | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sourceSector s t} := by
  induction n with
  | zero => exact fun s t h1 h2 => sector_decomposition_of_width_le_one h1 (by simpa using h2)
  | succ n ih =>
    intro s t h1 h2
    by_cases h : t - s ≤ 1
    · exact sector_decomposition_of_width_le_one h1 h
    rw [not_le] at h
    rw [source_sector_eq_union (m := s + 1) (by linarith) (by linarith)]
    exact finite_piece_union_closed (sector_decomposition_of_width_le_one (by linarith) (by linarith))
      (ih (s + 1) t (by linarith) (by push_cast at h2; linarith))

end SectorDecomposition

open SectorDecomposition in
theorem cut2 : SourceSectorDecomposition := by
  intro s t hst
  obtain ⟨n, hn⟩ := exists_nat_ge (t - s)
  exact sector_decomposition_of_width_le_succ n s t (by linarith) (by linarith)

end ArithmeticCore.Deduction2.SectorPacking2
