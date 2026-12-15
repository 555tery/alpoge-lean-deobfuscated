/- Reading edition
Combines universal model bounds with the supplied homomorphism and local hypotheses,
controlling intermediate weight and degree estimates by fourteen growth iterations.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.AuxiliaryTower
open Fintype (card)

private theorem mem_weight_at_most_mono6 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω x) (h : x ≤ y) : Q ∈ weightAtMost p dep K ω y := by
  rw [weightAtMost, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem not_dvd_of_natAbs_lt {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) : ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

private theorem le_iterate_three_of_le_const {G : ℕ → ℕ} (hG : Good G) {b x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans (hG.billion_le_growth_iterate_three b)

private theorem product_le_iterate_seven {G : ℕ → ℕ} (hG : Good G) {b g ρ s m : ℕ} (hg : g ≤ G^[3] b) (hρ : ρ ≤ G^[3] b)
    (hs : s ≤ G^[3] b) (hm : m ≤ G^[3] b) :
    100 * m * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s ≤ G^[7] b := by
  have x₁ : 100 * m ≤ G^[4] b := hG.val_prod_le_add (le_iterate_three_of_le_const hG (by norm_num)) hm
  have x₂ : (ρ + 1) * g ^ s ≤ G^[5] b :=
    hG.val_prod_le_add (hG.val_add_le hρ (le_iterate_three_of_le_const hG (by norm_num))) (hG.twice_pow_le hg hs)
  have x₃ : 2000 * g * s ^ 3 ≤ G^[5] b :=
    hG.val_prod_le_add (hG.val_prod_le_add (le_iterate_three_of_le_const hG (by norm_num)) hg) (hG.twice_pow_le hs (le_iterate_three_of_le_const hG (by norm_num)))
  exact hG.val_prod_le_add (hG.val_prod_le_add (hG.up x₁ (by norm_num)) x₂) (hG.twice_pow_le x₃ (hG.up hs (by norm_num)))

private theorem product_le_iterate_ten {G : ℕ → ℕ} (hG : Good G) {b g s c : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) : 27 * g * s ^ 2 * (4 * c) ≤ G^[10] b :=
  hG.val_prod_le_add (hG.val_prod_le_add (hG.val_prod_le_add (hG.up (le_iterate_three_of_le_const hG (by norm_num)) (by norm_num)) (hG.up hg (by norm_num)))
    (hG.twice_pow_le (hG.up hs (by norm_num)) (hG.up (le_iterate_three_of_le_const hG (by norm_num)) (by norm_num))))
    (hG.up (hG.val_prod_le_add (hG.up (le_iterate_three_of_le_const hG (by norm_num)) (by norm_num)) hc) (by norm_num))

private theorem combined_le_iterate_fourteen {G : ℕ → ℕ} (hG : Good G) {b g s c l : ℕ} (hg : g ≤ G^[3] b) (hs : s ≤ G^[3] b)
    (hc : c ≤ G^[7] b) (hl : l ≤ G^[3] b) :
    2 ^ l + 1 + (2 ^ l * s * (l + 4 * c) + 4 * c) + max (s * (l + 4 * c + 1))
      (max (27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c)) (2 * 2 ^ l)) ≤ G^[14] b := by
  have e : 2 ^ l ≤ G^[4] b := hG.two_pow_le_growth hl
  have hEight2 : 4 * c ≤ G^[8] b := hG.val_prod_le_add (hG.up (le_iterate_three_of_le_const hG (by norm_num)) (by norm_num)) hc
  have n : 2 ^ l + 1 ≤ G^[5] b := hG.val_add_le e (hG.up (le_iterate_three_of_le_const hG (by norm_num)) (by norm_num))
  have lc : l + 4 * c ≤ G^[9] b := hG.val_add_le (hG.up hl (by norm_num)) hEight2
  have w : 2 ^ l * s * (l + 4 * c) + 4 * c ≤ G^[11] b :=
    hG.val_add_le (hG.val_prod_le_add (hG.up (hG.val_prod_le_add e (hG.up hs (by norm_num))) (by norm_num)) lc) (hG.up hEight2 (by norm_num))
  have k₁ : s * (l + 4 * c + 1) ≤ G^[11] b :=
    hG.val_prod_le_add (hG.up hs (by norm_num)) (hG.val_add_le lc (hG.up (le_iterate_three_of_le_const hG (by norm_num)) (by norm_num)))
  have k₂ : 27 * g * s ^ 2 * (4 * c) + 4 * (2 ^ l * s * (l + 4 * c) + 4 * c) ≤ G^[13] b :=
    hG.val_add_le (hG.up (product_le_iterate_ten hG hg hs hc) (by norm_num))
      (hG.val_prod_le_add (hG.up (le_iterate_three_of_le_const hG (by norm_num)) (by norm_num)) w)
  have k₃ : 2 * 2 ^ l ≤ G^[5] b := hG.val_prod_le_add (hG.up (le_iterate_three_of_le_const hG (by norm_num)) (by norm_num)) e
  exact hG.val_add_le (hG.up (hG.val_add_le (hG.up n (by norm_num)) w) (by norm_num))
    (max_le (hG.up k₁ (by norm_num)) (max_le k₂ (hG.up k₃ (by norm_num))))

theorem witt_weight_transfer_of_universal : labelFamilyEffectiveStep := by
  intro hom loc G G' hL univ γ Φ B _ _ _ s 𝓜 g₀ hs hB
  classical
  have hG := hL.1
  obtain ⟨g, ρ, hRhoBound19, hU⟩ := univ γ Φ B s 𝓜 g₀ hB
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, c' = 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s := ⟨_, rfl⟩
  have hcBound3 : 100 * card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' := by
    rw [hc']; exact Nat.lt_two_pow_self
  have hsB : s + card B ≤ g₀ := by have := hB.1; omega
  have atoms : ∀ b, g₀ ≤ b → g ≤ G^[3] b ∧ s ≤ G^[3] b ∧ c' ≤ G^[7] b := by
    intro b hb
    have hCoeffBound2 : G^[1] g₀ ≤ G^[3] b := hG.iterate_growth_le_tower (by norm_num) hb
    have hg : g ≤ G^[3] b := (le_trans (Nat.le_add_right _ _) hRhoBound19).trans hCoeffBound2
    have hs' : s ≤ G^[3] b := (by omega : s ≤ b).trans (hG.le_growth_iterate 3 b)
    refine ⟨hg, hs', ?_⟩
    rw [hc']
    exact product_le_iterate_seven hG hg ((le_trans (Nat.le_add_left _ _) hRhoBound19).trans hCoeffBound2) hs'
      ((by omega : card B ≤ b).trans (hG.le_growth_iterate 3 b))
  refine ⟨27 * g * s ^ 2 * (4 * c'), 4 * c', ?_, fun l => ?_⟩
  · obtain ⟨hg, hs', hc⟩ := atoms g₀ le_rfl
    exact hL.le (hG.val_add_le (product_le_iterate_ten hG hg hs' hc)
      (hG.up (hG.val_prod_le_add (hG.up (le_iterate_three_of_le_const hG (by norm_num)) (by norm_num)) hc) (by norm_num))) (by norm_num)
  obtain ⟨hg, hs', hc⟩ := atoms (g₀ + l) (Nat.le_add_right _ _)
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * c') + 4 * c',
    max (s * (l + 4 * c' + 1))
      (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)),
    hL.le (combined_le_iterate_fourteen hG hg hs' hc ((Nat.le_add_left _ _).trans (hG.le_growth_iterate 3 _))) (by norm_num),
    Nat.succ_pos _, fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have hAMem := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, hAlgMem2, hAlgSpec, M, hM⟩ := hU I hI (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) c hc
  obtain ⟨Q, hQNonneg, hQAux, hQ⟩ :=
    loc p (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) 𝒜 Φ B s g ρ l c' M (RingHom.id _) hs hp2 hcBound3
  have hR : ((27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * c' + 1))
        (max (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) (2 * 2 ^ l)) : ℕ) : ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, hQNonneg, mem_weight_at_most_mono6 hQAux (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g ρ M hM l (2 ^ l) (27 * g * s ^ 2 * (4 * c'))
    (4 * (2 ^ l * s * (l + 4 * c') + 4 * c')) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, hRSpec19, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, mem_weight_at_most_mono6 hRSpec19 hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := not_dvd_of_natAbs_lt hi (lt_of_le_of_lt (hA i) hAMem)
    obtain ⟨R, hRSpec19, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, mem_weight_at_most_mono6 hRSpec19 hR, hF⟩
  · obtain ⟨R, hRSpec19, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, mem_weight_at_most_mono6 hRSpec19 hR, hF⟩

end ArithmeticCore.V.Vojta.TransferCertificate
