/- Reading edition
Combines growth estimates for arithmetic operations, monotonicity of Witt weight bounds
and a divisibility criterion to derive a conditional transfer from universal bounds.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.AuxiliaryTower

variable {G : ℕ → ℕ}

private theorem self_le_growth (hG : Good G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem growth_iterate_mono_both2 (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => self_le_growth hG b) hij b).trans (hG.1.iterate j hb)

private theorem le_growth_iterate_of_le_of_le (hG : Good G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (growth_iterate_mono_both2 hG hij hb)

private theorem iterate_add_two_sq_le_next2 (hG : Good G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem add_le_growth_iterate_max_succ (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := le_growth_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl
  have hy' := le_growth_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl
  have := iterate_add_two_sq_le_next2 hG (max i j) b
  nlinarith

private theorem mul_le_growth_iterate_max_succ (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := le_growth_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl
  have hy' := le_growth_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl
  have := iterate_add_two_sq_le_next2 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem pow_le_growth_iterate_max_succ (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b := by
  have hx' := le_growth_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl
  have hy' := le_growth_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[max i j] b + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (G^[max i j] b + 2) ^ (G^[max i j] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := hG.2 _

private theorem max_le_growth_iterate (hG : Good G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    max x y ≤ G^[max i j] b :=
  max_le (le_growth_iterate_of_le_of_le hG hx (le_max_left i j) le_rfl)
    (le_growth_iterate_of_le_of_le hG hy (le_max_right i j) le_rfl)

private theorem le_growth_iterate_twice_of_le_six_pow_six (hG : Good G) {k : ℕ} (hk : k ≤ 6 ^ 6) (b : ℕ) : k ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  exact hk.trans ((hG.2 4).trans (hG.1 h4))

private theorem mem_weight_at_most_mono6 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω x) (h : x ≤ y) : Q ∈ weightAtMost p dep K ω y := by
  rw [weightAtMost, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem not_dvd_of_natAbs_lt {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) :
    ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

theorem witt_weight_transfer_of_universal : labelFamilyEffectiveStep := by
  intro hom loc G G' hGG' univ γ Φ B _ _ _ s 𝓜 g hs hGen
  classical
  have hG := hGG'.1
  obtain ⟨g₁, ρ, hRhoBound19, hU⟩ := univ γ Φ B s 𝓜 g hGen
  have hsg : s ≤ G^[0] g := by have := hGen.1; simp only [Function.iterate_zero_apply]; omega
  have hBg : Fintype.card B ≤ G^[0] g := by
    have := hGen.1; simp only [Function.iterate_zero_apply]; omega
  have hg₁ : g₁ ≤ G^[1] g := (Nat.le_add_right _ _).trans hRhoBound19
  have hρ : ρ ≤ G^[1] g := (Nat.le_add_left _ _).trans hRhoBound19
  have hE := mul_le_growth_iterate_max_succ hG (mul_le_growth_iterate_max_succ hG (mul_le_growth_iterate_max_succ hG
    (le_growth_iterate_twice_of_le_six_pow_six hG (k := 100) (by norm_num) g) hBg) (mul_le_growth_iterate_max_succ hG (add_le_growth_iterate_max_succ hG hρ
      (le_growth_iterate_twice_of_le_six_pow_six hG (k := 1) (by norm_num) g)) (pow_le_growth_iterate_max_succ hG hg₁ hsg)))
    (pow_le_growth_iterate_max_succ hG (mul_le_growth_iterate_max_succ hG (mul_le_growth_iterate_max_succ hG
      (le_growth_iterate_twice_of_le_six_pow_six hG (k := 2000) (by norm_num) g) hg₁)
      (pow_le_growth_iterate_max_succ hG hsg (le_growth_iterate_twice_of_le_six_pow_six hG (k := 3) (by norm_num) g))) hsg)
  have hc' : 100 * Fintype.card B * ((ρ + 1) * g₁ ^ s) * (2000 * g₁ * s ^ 3) ^ s < 2 ^ G^[6] g :=
    (le_growth_iterate_of_le_of_le hG hE (by norm_num) le_rfl).trans_lt Nat.lt_two_pow_self
  generalize hSum14 : G^[6] g = C at hc'
  have hD {b : ℕ} (hb : g ≤ b) := mul_le_growth_iterate_max_succ hG (mul_le_growth_iterate_max_succ hG (mul_le_growth_iterate_max_succ hG
    (le_growth_iterate_twice_of_le_six_pow_six hG (k := 27) (by norm_num) b) (le_growth_iterate_of_le_of_le hG hg₁ le_rfl hb))
    (pow_le_growth_iterate_max_succ hG (le_growth_iterate_of_le_of_le hG hsg le_rfl hb) (le_growth_iterate_twice_of_le_six_pow_six hG (k := 2)
      (by norm_num) b)))
    (mul_le_growth_iterate_max_succ hG (le_growth_iterate_twice_of_le_six_pow_six hG (k := 4) (by norm_num) b)
      (le_growth_iterate_of_le_of_le hG hSum14.ge le_rfl hb))
  refine ⟨27 * g₁ * s ^ 2 * (4 * C), 4 * C, ?_, fun l => ?_⟩
  · have hDAux2 := add_le_growth_iterate_max_succ hG (hD le_rfl) (mul_le_growth_iterate_max_succ hG
      (le_growth_iterate_twice_of_le_six_pow_six hG (k := 4) (by norm_num) g) hSum14.ge)
    exact (le_growth_iterate_of_le_of_le hG hDAux2 (by norm_num) le_rfl).trans (hGG'.2 g)
  have hl : g ≤ g + l := Nat.le_add_right g l
  have hll : l ≤ G^[0] (g + l) := by simp only [Function.iterate_zero_apply]; omega
  have hsAux7 := le_growth_iterate_of_le_of_le hG hsg le_rfl hl
  have hKeyIneq := le_growth_iterate_of_le_of_le hG hSum14.ge le_rfl hl
  have h1 := le_growth_iterate_twice_of_le_six_pow_six hG (k := 1) (by norm_num) (g + l)
  have h2 := le_growth_iterate_twice_of_le_six_pow_six hG (k := 2) (by norm_num) (g + l)
  have hFourMul2 := mul_le_growth_iterate_max_succ hG (le_growth_iterate_twice_of_le_six_pow_six hG (k := 4) (by norm_num) (g + l)) hKeyIneq
  have hTwoPow4 := pow_le_growth_iterate_max_succ hG h2 hll
  have hW := add_le_growth_iterate_max_succ hG (mul_le_growth_iterate_max_succ hG (mul_le_growth_iterate_max_succ hG hTwoPow4 hsAux7)
    (add_le_growth_iterate_max_succ hG hll hFourMul2)) hFourMul2
  have hK := max_le_growth_iterate hG (mul_le_growth_iterate_max_succ hG hsAux7 (add_le_growth_iterate_max_succ hG (add_le_growth_iterate_max_succ hG hll hFourMul2)
    h1)) (max_le_growth_iterate hG (add_le_growth_iterate_max_succ hG (hD hl) (mul_le_growth_iterate_max_succ hG
      (le_growth_iterate_twice_of_le_six_pow_six hG (k := 4) (by norm_num) (g + l)) hW)) (mul_le_growth_iterate_max_succ hG h2 hTwoPow4))
  have hIterateBound4 := add_le_growth_iterate_max_succ hG (add_le_growth_iterate_max_succ hG (add_le_growth_iterate_max_succ hG hTwoPow4 h1) hW) hK
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * C) + 4 * C,
    max (s * (l + 4 * C + 1))
      (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)),
    (le_growth_iterate_of_le_of_le hG hIterateBound4 (by norm_num) le_rfl).trans (hGG'.2 _), Nat.succ_pos _,
    fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have hAMem := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, hAlgMem2, hAlgSpec, M, hM⟩ := hU I hI (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) c hc
  obtain ⟨Q, hQNonneg, hQAux, hQ⟩ :=
    loc p (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) 𝒜 Φ B s g₁ ρ l C M (RingHom.id _) hs hp2 hc'
  have hR : ((27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C) : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * C + 1))
        (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)) : ℕ) :
        ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, hQNonneg, mem_weight_at_most_mono6 hQAux (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g₁ ρ M hM l (2 ^ l) (27 * g₁ * s ^ 2 * (4 * C))
    (4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) Q κ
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
