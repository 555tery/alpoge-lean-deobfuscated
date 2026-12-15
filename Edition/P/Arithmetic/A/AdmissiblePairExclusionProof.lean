/- Reading edition
Proves the pair exclusion statement by bounding admissible correction values through a
combined pairing radius, using permutation invariance, seventh power monotonicity and
valuation estimates for half symbols and logarithmic derivatives.
-/

import P.Arithmetic.C.CrossPairCoordinateBoundStatements

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes
open Classical ArithmeticCore.PadicCubicGrowth Equiv

namespace PairExclusionProof

def pairingRadiusBase {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (f670928 D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k))

theorem coord_max_comp_perm5 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem logDeriv_inv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : logDeriv2 D x⁻¹ = -logDeriv2 D x := by
  unfold logDeriv2
  rw [Derivation.leibniz_inv, smul_eq_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp

theorem pairing_comm3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  have e2 : u j * u i * (-logDeriv2 D (u i / u j)) ^ 7 = -(u i * u j * logDeriv2 D (u i / u j) ^ 7) := by ring
  rw [e, logDeriv_inv, e2, Valuation.map_neg]

theorem pairing_comp_perm2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [coord_max_comp_perm5]
  rfl

theorem maxPairing_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  simp only [pairing_comp_perm2]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem pairing_eq_of_unordered_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w u a b = pp D w u x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact pairing_comm3 D w u _ _

theorem complementPairing_fine_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (a b c d : Fin 4)
    (hT : ∀ j, Equiv.swap (1 : Fin 4) i.succ j = ![a, b, c, d] j) :
    o153732 D w (permutePairing i u) = max (pp D w u a b) (pp D w u c d) := by
  unfold o153732
  rw [show permutePairing i u = u ∘ (Equiv.swap (1 : Fin 4) i.succ : Equiv.Perm (Fin 4)) from rfl,
    pairing_comp_perm2, pairing_comp_perm2, hT, hT, hT, hT]
  rfl

theorem fin4_perfect_matching_cases : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ (c = 2 ∧ d = 3 ∨ c = 3 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) ∧ (c = 0 ∧ d = 1 ∨ c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧ (c = 1 ∧ d = 3 ∨ c = 3 ∧ d = 1)) ∨
      ((a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∧ (c = 0 ∧ d = 2 ∨ c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0) ∧ (c = 2 ∧ d = 1 ∨ c = 1 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2) ∧ (c = 0 ∧ d = 3 ∨ c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem not_controlled_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hDataZ : ¬ HasSubmaximalPairing D w u) (σ : Equiv.Perm (Fin 4)) :
    ¬ LocalConfiguration D w (u ∘ σ) := by
  intro hN
  apply hDataZ
  have hlt : o153732 D w (u ∘ σ) < f670928 D w u := by
    have := hN.1
    rwa [maxPairing_comp_perm] at this
  unfold o153732 at hlt
  simp only [pairing_comp_perm2] at hlt
  have h := fin4_perfect_matching_cases (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  all_goals
    rw [pairing_eq_of_unordered_eq D w u _ _ _ _ h1, pairing_eq_of_unordered_eq D w u _ _ _ _ h2] at hlt
  · refine ⟨0, ?_⟩
    rw [complementPairing_fine_eq D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp)]
    exact hlt
  · refine ⟨0, ?_⟩
    rw [complementPairing_fine_eq D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp),
      max_comm]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [complementPairing_fine_eq D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [complementPairing_fine_eq D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [complementPairing_fine_eq D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [complementPairing_fine_eq D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt

theorem matchedBasic_comp_perm3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by
    have h := hu.eq
    rw [← Equiv.sum_comp σ u] at h
    exact h
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem pow_seven_le_iff {a b : Γ} : a ^ 7 ≤ b ^ 7 ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem pow_seven_lt_iff {a b : Γ} : a ^ 7 < b ^ 7 ↔ a < b :=
  pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem nu_comp_perm2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (E : F) :
    nu2 w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold nu2
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  rfl

theorem valuation_mul_pow_div {F : Type} [Field F] (w : Valuation F Γ) (P x y : F) :
    w (P * x ^ 7 / y) = w P / w y * w x ^ 7 := by
  rw [map_div₀, map_mul, map_pow, mul_div_right_comm]

theorem admissible_value_bounds {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q) (hNSpec2 :
        AdmissibleValueEstimates) (hSum7 : RadiusProperties)
    (hDataZ : ¬ HasSubmaximalPairing D w u) :
    pairingRadiusBase D w δ u ≠ 0 ∧ ∀ (σ : Equiv.Perm (Fin 4)) (E : F), IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ pairingRadiusBase D w δ u ^ 2 ∧
      (IsActiveIndex D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) = pairingRadiusBase D w δ u ^ 2) ∧
      (¬ IsActiveIndex D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) < pairingRadiusBase D w δ u ^ 2) := by
  have hS : ∀ σ : Equiv.Perm (Fin 4), ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) := matchedBasic_comp_perm3 D u hu
  have hPowerAux8 := hSum7 K F D u hu w δ q h2 hA hF
  have hRadius : ArithmeticCore.DiophantineExamples.pairingGrowth D w δ u = pairingRadiusBase D w δ u ^ 14 := by
    unfold ArithmeticCore.DiophantineExamples.pairingGrowth
    simp only [hDataZ, ↓reduceDIte]
    rfl
  have hFour : pairingRadiusBase D w δ u ^ 14 = (pairingRadiusBase D w δ u ^ 2) ^ 7 := by rw [← pow_mul]
  have hM : pairingRadiusBase D w δ u ≠ 0 := by
    intro h
    apply hPowerAux8.1
    rw [hRadius, h]
    exact zero_pow (by norm_num)
  have hM2 : pairingRadiusBase D w δ u ^ 2 ≠ 0 := pow_ne_zero _ hM
  have hR : ∀ τ : Equiv.Perm (Fin 4), ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (u ∘ τ) =
      (pairingRadiusBase D w δ u ^ 2) ^ 7 := by
    intro τ
    rw [hPowerAux8.2.1 τ, hRadius, hFour]
  have hle : ∀ (σ : Equiv.Perm (Fin 4)) (E : F), IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ pairingRadiusBase D w δ u ^ 2 := by
    intro σ E hE
    have h := ((hNSpec2 K F D (u ∘ σ) (hS σ) w δ q h2 hA hF).2 E hE).1
    rw [nu_comp_perm2, hR] at h
    exact pow_seven_le_iff.1 h
  refine ⟨hM, fun σ E hE => ⟨hle σ E hE, fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨τ, E', hτ, hEPrime, hUnit⟩ := hr
    have hT' : w ((∏ i, u i) ^ 2 * E' ^ 7 / u (τ 0)) = pairingRadiusBase D w δ u ^ 2 := by
      rw [nu_comp_perm2, hRadius, hFour] at hUnit
      exact le_antisymm (pow_seven_le_iff.1 hUnit.le) (pow_seven_le_iff.1 hUnit.ge)
    have hRhoPos : (τ⁻¹ * σ : Equiv.Perm (Fin 4)) 0 = 0 := by
      simp [Equiv.Perm.mul_apply, ← hτ]
    have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4)) = u ∘ σ := by
      funext x
      simp
    have hTwoLeE : IsAdmissibleAuxiliaryValue D w δ q ((u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4))) E := hcomp ▸ hE
    have hd := ((hNSpec2 K F D (u ∘ τ) (hS τ) w δ q h2 hA hF).2 E' hEPrime).2 _ E hRhoPos hTwoLeE
    rw [nu_comp_perm2, hR, show w 2 ^ 49 = (w 2 ^ 7) ^ 7 by rw [← pow_mul], ← mul_pow] at hd
    have hd' := pow_seven_le_iff.1 hd
    rw [hτ] at hT' hd'
    set C := w ((∏ i, u i) ^ 2) / w (u (σ 0)) with hC
    rw [valuation_mul_pow_div] at hT' hd' ⊢
    have hPow27 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    have hlt : C * w (E' - E) ^ 7 < C * w E' ^ 7 := by
      rw [hT']
      refine lt_of_le_of_lt hd' (mul_lt_of_lt_one_left ?_ hPow27)
      exact lt_of_le_of_ne zero_le (Ne.symm hM2)
    have hlt' : w (E' - E) < w E' := by
      refine pow_seven_lt_iff.1 (lt_of_not_ge fun hControl4 => ?_)
      exact absurd (mul_le_mul_right hControl4 C) (not_le.2 hlt)
    have hw : w E = w E' := by
      have := Valuation.map_sub_eq_of_lt_left w hlt'
      rwa [sub_sub_cancel] at this
    rw [hw, hT']
  · refine lt_of_le_of_ne (hle σ E hE) fun h => hr ⟨σ, E, rfl, hE, ?_⟩
    rw [nu_comp_perm2, h, hRadius, hFour]

theorem logDeriv_mul3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem pairing_lt_max_of_low {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (i j : Fin 4) (hij : i ≠ j)
    (hi : w (u i) < n746359 w u) (hj : w (u j) < n746359 w u) : pp D w u i j < f670928 D w u := by
  classical
  have hNonzero : ∀ m, u m ≠ 0 := hu.ne
  have hNBound : n746359 w u ≠ 0 := by
    intro h0
    have := hi
    rw [h0] at this
    exact (not_lt_of_ge zero_le) this
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun m => w (u m)
  have hkLe : w (u k) = n746359 w u := hk.symm
  have hom : logDeriv2 D (u i / u j) = logDeriv2 D (u i / u k) - logDeriv2 D (u j / u k) := by
    have hq : u i / u k = (u i / u j) * (u j / u k) := by
      field_simp [hNonzero i, hNonzero j, hNonzero k]
    have := logDeriv_mul3 D (u i / u j) (u j / u k) (div_ne_zero (hNonzero i) (hNonzero j))
      (div_ne_zero (hNonzero j) (hNonzero k))
    rw [← hq] at this
    rw [this]
    ring
  have hle : ∀ c : Fin 4 × Fin 4, pp D w u c.1 c.2 ≤ f670928 D w u := fun c =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  have hN2 : (0 : Γ) < n746359 w u ^ 2 := lt_of_le_of_ne zero_le (pow_ne_zero 2 hNBound).symm
  rcases eq_or_ne (w (logDeriv2 D (u i / u j))) 0 with h0 | h0
  ·
    have hProdNe4 : pp D w u i j = 0 := by
      unfold pp
      rw [map_mul, map_pow, h0, zero_pow (by norm_num), mul_zero, zero_div]
    rw [hProdNe4]
    obtain ⟨a, b, hab⟩ := hu.exists_nondegenerate_index
    have hpab : pp D w u a b ≠ 0 := by
      unfold pp
      refine div_ne_zero ?_ (pow_ne_zero 2 hNBound)
      rw [map_ne_zero]
      refine mul_ne_zero (mul_ne_zero (hNonzero a) (hNonzero b)) (pow_ne_zero 7 ?_)
      unfold logDeriv2
      exact div_ne_zero hab (div_ne_zero (hNonzero a) (hNonzero b))
    exact lt_of_lt_of_le (lt_of_le_of_ne zero_le hpab.symm) (hle (a, b))
  · have hWlEq : w (logDeriv2 D (u i / u j)) ≤ max (w (logDeriv2 D (u i / u k))) (w (logDeriv2 D (u j / u k))) := by
      rw [hom]; exact Valuation.map_sub _ _ _
    have key : ∀ a b : Fin 4, w (u b) < n746359 w u →
        w (logDeriv2 D (u i / u j)) ≤ w (logDeriv2 D (u a / u k)) →
        w (u a) * w (u b) = w (u i) * w (u j) → pp D w u i j < pp D w u a k := by
      intro a b hb hx hab
      unfold pp
      rw [div_lt_div_iff_of_pos_right hN2, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
        ← hab, hkLe]
      have hx0 : (0 : Γ) < w (logDeriv2 D (u i / u j)) ^ 7 :=
        lt_of_le_of_ne zero_le (pow_ne_zero 7 h0).symm
      have hXPowLt : w (logDeriv2 D (u i / u j)) ^ 7 ≤ w (logDeriv2 D (u a / u k)) ^ 7 :=
        pow_le_pow_left₀ zero_le hx 7
      have ha0 : (0 : Γ) < w (u a) := lt_of_le_of_ne zero_le ((map_ne_zero w).2 (hNonzero a)).symm
      calc w (u a) * w (u b) * w (logDeriv2 D (u i / u j)) ^ 7
          < w (u a) * n746359 w u * w (logDeriv2 D (u i / u j)) ^ 7 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb ha0) hx0
        _ ≤ w (u a) * n746359 w u * w (logDeriv2 D (u a / u k)) ^ 7 := mul_le_mul_of_nonneg_left hXPowLt zero_le
    rcases le_total (w (logDeriv2 D (u j / u k))) (w (logDeriv2 D (u i / u k))) with hxy | hxy
    · have hx : w (logDeriv2 D (u i / u j)) ≤ w (logDeriv2 D (u i / u k)) := by
        simpa [max_eq_left hxy] using hWlEq
      exact lt_of_lt_of_le (key i j hj hx rfl) (hle (i, k))
    · have hx : w (logDeriv2 D (u i / u j)) ≤ w (logDeriv2 D (u j / u k)) := by
        simpa [max_eq_right hxy] using hWlEq
      exact lt_of_lt_of_le (key j i hi hx (mul_comm _ _)) (hle (j, k))

theorem prod_eq_perm_prod {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, u i = u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) := by
  rw [← Equiv.prod_comp σ u, Fin.prod_univ_four]

theorem extremal_pairing_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (σ : Equiv.Perm (Fin 4))
    (h0 : w (u (σ 0)) < n746359 w u) (h2 : w (u (σ 2)) = n746359 w u) (h3 : w (u (σ 3)) = n746359 w u)
    (hE : w ((∏ i, u i) ^ 2 * ((u ∘ σ) 0 * auxiliaryExpression D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) * sumLogDerivRatios D (u ∘ σ) / (u ∘ σ) 2) ^ 7 / u (σ 0)) = M ^ 2)
    (hEPrime : w ((∏ i, u i) ^ 2 * (auxiliaryExpression D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / u (σ 2)) ^ 7 / u (σ 2)) ≤
      M ^ 2) :
    pp D w u (σ 0) (σ 1) = M ∧ w ((∏ i, u i) * sumLogDerivRatios D (u ∘ σ) ^ 7) / n746359 w u ^ 4 = M := by
  have hP := prod_eq_perm_prod u σ
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hg : sumLogDerivRatios D (u ∘ σ) = logDeriv2 D (u (σ 0) / u (σ 1)) + logDeriv2 D (u (σ 2) / u (σ 3)) := rfl
  generalize hH : auxiliaryExpression D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) = H at hE hEPrime
  simp only [Function.comp_apply] at hE
  rw [hg] at hE ⊢
  have hk := hu (σ 0); have hs := hu (σ 1); have hr := hu (σ 2); have ht := hu (σ 3)
  have hN : n746359 w u ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).2 hr
  have hN' : (0 : Γ) < n746359 w u := zero_lt_iff.2 hN
  have hM' : (0 : Γ) < M := zero_lt_iff.2 hM
  set P := ∏ i, u i with hPEq
  set o := logDeriv2 D (u (σ 1) / u (σ 3)) with ho
  set one_le_I_one := logDeriv2 D (u (σ 0) / u (σ 1)) with hoLeOne
  set three_le_two_pow_I_one := logDeriv2 D (u (σ 2) / u (σ 3)) with hScaledBound3
  set N := n746359 w u with hNSpec
  set C : F := P ^ 2 / (u (σ 0) * u (σ 2)) with hC
  have hCNonneg : w C ≠ 0 := by
    rw [Valuation.ne_zero_iff, hC, hP]
    exact div_ne_zero (pow_ne_zero _ (by simp [hk, hs, hr, ht])) (mul_ne_zero hk hr)
  set X : F := u (σ 2) * (u (σ 0) * H / u (σ 2) ^ 2 + o * (one_le_I_one + three_le_two_pow_I_one) / u (σ 2)) with hX
  set Y : F := u (σ 0) * (H / u (σ 2)) with hY
  set Z : F := o * (one_le_I_one + three_le_two_pow_I_one) with hDataZ
  have hSubEq5 : X - Y = Z := by
    rw [hX, hY, hDataZ]; field_simp; ring
  have firstStandardForm : C * X ^ 7 =
      P ^ 2 * (u (σ 0) * H / u (σ 2) ^ 2 + o * (one_le_I_one + three_le_two_pow_I_one) / u (σ 2)) ^ 7 / u (σ 0) *
        u (σ 2) ^ 6 := by
    rw [hC, hX]; field_simp; ring
  have secondStandardForm : C * Y ^ 7 = P ^ 2 * (H / u (σ 2)) ^ 7 / u (σ 2) * u (σ 0) ^ 6 := by
    rw [hC, hY]; field_simp
  have eZ : C * Z ^ 7 = (u (σ 1) * u (σ 3) * o ^ 7) * (P * (one_le_I_one + three_le_two_pow_I_one) ^ 7) := by
    rw [hC, hDataZ, hP]; field_simp
  have hFiberSubset : w (C * X ^ 7) = M ^ 2 * N ^ 6 := by
    rw [firstStandardForm, map_mul, hE, map_pow, h2]
  have hYVal : w (C * Y ^ 7) < M ^ 2 * N ^ 6 := by
    rw [secondStandardForm, map_mul, map_pow]
    calc _ ≤ M ^ 2 * w (u (σ 0)) ^ 6 := mul_le_mul_of_nonneg_right hEPrime zero_le
      _ < M ^ 2 * N ^ 6 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h0 zero_le (by norm_num))
          (pow_pos hM' _)
  have hYX : w Y < w X := by
    have h := hYVal
    rw [← hFiberSubset, map_mul, map_mul, map_pow, map_pow] at h
    exact lt_of_pow_lt_pow_left₀ 7 zero_le (lt_of_mul_lt_mul_left h zero_le)
  have coneImage : w (u (σ 1) * u (σ 3) * o ^ 7) * w (P * (one_le_I_one + three_le_two_pow_I_one) ^ 7) = M ^ 2 * N ^ 6 := by
    rw [← map_mul, ← eZ, ← hSubEq5, map_mul, map_pow, Valuation.map_sub_eq_of_lt_left w hYX, ← map_pow,
      ← map_mul, hFiberSubset]
  have hAux7 : pp D w u (σ 1) (σ 3) * (w (P * (one_le_I_one + three_le_two_pow_I_one) ^ 7) / N ^ 4) = M ^ 2 := by
    unfold pp
    rw [div_mul_div_comm, coneImage, ← pow_add, mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
  have hMLe7 : M ≤ w (P * (one_le_I_one + three_le_two_pow_I_one) ^ 7) / N ^ 4 := by
    refine le_of_mul_le_mul_left ?_ hM'
    calc M * M = M ^ 2 := (sq M).symm
      _ = _ := hAux7.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN' _
  have hNFourth : (0 : Γ) < N ^ 4 := pow_pos hN' _
  have hFourLe2 : N ^ 4 = N ^ 2 * N ^ 2 := by rw [← pow_add]
  have e1 : w (P * one_le_I_one ^ 7) / N ^ 4 = pp D w u (σ 0) (σ 1) := by
    unfold pp
    rw [← hNSpec, hP, show u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) * one_le_I_one ^ 7 =
      u (σ 0) * u (σ 1) * one_le_I_one ^ 7 * (u (σ 2) * u (σ 3)) by ring, map_mul, map_mul w (u (σ 2)),
      h2, h3,
      ← sq, hFourLe2, mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
  have e2 : w (P * three_le_two_pow_I_one ^ 7) / N ^ 4 =
      pp D w u (σ 2) (σ 3) * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := by
    unfold pp
    rw [← hNSpec, div_mul_div_comm, ← hFourLe2, ← map_mul, ← map_mul, hP]
    congr 2
    ring
  have hx : w (u (σ 0)) * w (u (σ 1)) / N ^ 2 < 1 := by
    rw [div_lt_one₀ hN2]
    calc _ ≤ w (u (σ 0)) * N := mul_le_mul_of_nonneg_left (hle _) zero_le
      _ < N * N := mul_lt_mul_of_pos_right h0 hN'
      _ = N ^ 2 := (sq N).symm
  have hlt : w (P * three_le_two_pow_I_one ^ 7) / N ^ 4 < M := by
    rw [e2]
    calc _ ≤ M * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
      _ < M := mul_lt_of_lt_one_right hM' hx
  have hsum := w.map_add one_le_I_one three_le_two_pow_I_one
  rcases le_total (w three_le_two_pow_I_one) (w one_le_I_one) with h | h
  · rw [max_eq_left h] at hsum
    have hLeOne2 : w (P * (one_le_I_one + three_le_two_pow_I_one) ^ 7) / N ^ 4 ≤ pp D w u (σ 0) (σ 1) := by
      rw [← e1, div_le_div_iff_of_pos_right hNFourth, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact ⟨le_antisymm (hpp _ _) (hMLe7.trans hLeOne2), le_antisymm (hLeOne2.trans (hpp _ _)) hMLe7⟩
  · rw [max_eq_right h] at hsum
    have hMapLe : w (P * (one_le_I_one + three_le_two_pow_I_one) ^ 7) / N ^ 4 ≤ w (P * three_le_two_pow_I_one ^ 7) / N ^ 4 := by
      rw [div_le_div_iff_of_pos_right hNFourth, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact absurd (hMLe7.trans_lt (hMapLe.trans_lt hlt)) (lt_irrefl _)

theorem delta_mul_defect_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  have hgh : w g * w h ≠ 0 := mul_ne_zero ((map_ne_zero w).2 hg) ((map_ne_zero w).2 hh)
  calc w (δ (g * h) - g * δ h - h * δ g) / (w g * w h)
      ≤ w 2 * (w g * w h) / (w g * w h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (hA.mul g h) _
    _ = w 2 := by rw [mul_div_assoc, div_self hgh, mul_one]

theorem delta_one_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem div_two_le_one2 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) (e : F)
    (he : w e ≤ w 2) : w (e / 2) ≤ 1 := by
  rw [map_div₀, div_eq_mul_inv]
  calc w e * (w 2)⁻¹ ≤ w 2 * (w 2)⁻¹ := mul_le_mul_left he _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero w).2 h2)

theorem valuation_mul_le_of_le_one {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (ha : w a ≤ 1) :
    w (a * b) ≤ w b := by
  rw [map_mul]
  calc w a * w b ≤ 1 * w b := mul_le_mul_left ha _
    _ = w b := one_mul _

theorem halfSymbol_inv_le_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    w (halfSymbol D δ (1 / y) (x / y)) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D (x / y))) (w (logDeriv2 D y))) := by
  by_cases hzAux7 : (2 : F) = 0
  · have : halfSymbol D δ (1 / y) (x / y) = 0 := by simp [halfSymbol, hzAux7]
    rw [this, map_zero]
    exact zero_le
  have hEvalNe := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at hEvalNe
  have hDBound6 := D.leibniz (1 / y) y
  rw [one_div_mul_cancel hy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at hDBound6
  have hDeriv16 : D (x / y) = (D x - x / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -hEvalNe
  have hDerivInv2 : D (1 / y) = -(1 / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -hDBound6
  set e2 := δ (1 / y) / (1 / y) + δ y / y with hESq
  set e3 := δ (x / y) / (x / y) - δ x / x + δ y / y with hSmallE
  have auxiliaryBlockCompatibility : halfSymbol D δ (1 / y) (x / y) =
      halfSymbol D δ x y + e2 / 2 * logDeriv2 D (x / y) + e3 / 2 * logDeriv2 D y := by
    simp only [halfSymbol, symbol, logDeriv2, hESq, hSmallE]
    rw [hDeriv16, hDerivInv2]
    field_simp
    ring
  have b2 : w e2 ≤ w 2 := by
    have h1 := delta_mul_defect_le w δ hA (1 / y) y (one_div_ne_zero hy) hy
    rw [one_div_mul_cancel hy, div_one] at h1
    have e : e2 = δ 1 - (δ 1 - δ (1 / y) / (1 / y) - δ y / y) := by rw [hESq]; ring
    rw [e]
    exact Valuation.map_sub_le w (delta_one_le w δ hA) h1
  have first_index_card_le_two_pow_T : w e3 ≤ w 2 := by
    have h1 := delta_mul_defect_le w δ hA (x / y) y (div_ne_zero hx hy) hy
    rw [div_mul_cancel₀ x hy] at h1
    have e : e3 = -(δ x / x - δ (x / y) / (x / y) - δ y / y) := by rw [hSmallE]; ring
    rw [e, Valuation.map_neg]
    exact h1
  rw [auxiliaryBlockCompatibility]
  refine Valuation.map_add_le w (Valuation.map_add_le w (le_max_left _ _) ?_) ?_
  · exact (valuation_mul_le_of_le_one w _ _ (div_two_le_one2 w hzAux7 e2 b2)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (valuation_mul_le_of_le_one w _ _ (div_two_le_one2 w hzAux7 e3 first_index_card_le_two_pow_T)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

theorem pow_seven_le_of_le_max (c X A B E M : Γ) (hX : X ≤ max A (max B E)) (hA : c * A ^ 7 ≤ M)
    (hB : c * B ^ 7 ≤ M) (hE : c * E ^ 7 ≤ M) : c * X ^ 7 ≤ M := by
  refine le_trans (mul_le_mul_right (pow_le_pow_left' hX 7) c) ?_
  rcases max_choice A (max B E) with h | h <;> rw [h]
  · exact hA
  · rcases max_choice B E with h' | h' <;> rw [h']
    · exact hB
    · exact hE

theorem mul_pow_div_pow_succ (a X N : Γ) (hN : N ≠ 0) (k m : ℕ) (hm : m = k + 1) :
    a * N ^ k * X / N ^ m = a / N * X := by
  subst hm
  rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  rw [show a * N ^ k * X * ((N ^ k)⁻¹ * N⁻¹) = N ^ k * (N ^ k)⁻¹ * (a * N⁻¹ * X) by ac_rfl,
    mul_inv_cancel₀ (pow_ne_zero _ hN), one_mul]

theorem mul_div_sq (a X N : Γ) (hN : N ≠ 0) : a * N * X / N ^ 2 = a / N * X := by
  have h := mul_pow_div_pow_succ a X N hN 1 2 rfl
  rwa [pow_one] at h

theorem valuation_halfSymbol_comm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (halfSymbol D δ g h) = w (halfSymbol D δ h g) := by
  have e : halfSymbol D δ g h = - halfSymbol D δ h g := by unfold halfSymbol symbol; ring
  rw [e, Valuation.map_neg]

theorem halfSymbol_term_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : w 2 < 1)
    (hA : IsApproximateDerivation2 2 w δ) (M : Γ) (hpp : ∀ i j, pp D w u i j ≤ M)
    (hjk : ∀ k, normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k) ≤ M) (i j l : Fin 4) (hij : i ≠ j) (hIL : i ≠ l)
    (hjl : j ≠ l) (hN : ∀ m, m ≠ i → w (u m) = n746359 w u) :
    w (u i) / n746359 w u * w (halfSymbol D δ (u l / u j) (u i / u j)) ^ 7 ≤ M := by
  have hNBound : n746359 w u ≠ 0 := by
    rw [← hN j (Ne.symm hij)]
    exact (Valuation.ne_zero_iff w).2 (hu j)
  have hle : w (u i) ≤ n746359 w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hc : w (u i) / n746359 w u ≤ 1 := by
    rw [div_eq_mul_inv]
    calc w (u i) * (n746359 w u)⁻¹ ≤ n746359 w u * (n746359 w u)⁻¹ := mul_le_mul_left hle _
      _ = 1 := mul_inv_cancel₀ hNBound
  have hProdBound : w (∏ k, u k) = w (u i) * n746359 w u ^ 3 := by
    have e : ∏ k ∈ Finset.univ.erase i, w (u k) = ∏ _k ∈ Finset.univ.erase i, n746359 w u :=
      Finset.prod_congr rfl fun k hk => hN k (Finset.ne_of_mem_erase hk)
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), e, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hRatioBound3 : ∀ p q, p ≠ q → w (u i) / n746359 w u * w (logDeriv2 D (u p / u q)) ^ 7 ≤ M := by
    intro p q hpq
    have h := hpp p q
    unfold pp at h
    rw [map_mul, map_mul, map_pow] at h
    by_cases hp : p = i
    · rw [hp] at h ⊢
      rw [hN q (fun hq => hpq (hp.trans hq.symm)), mul_div_sq _ _ _ hNBound] at h
      exact h
    · rw [hN p hp] at h
      by_cases hq : q = i
      · rw [hq] at h ⊢
        rw [mul_comm (n746359 w u) (w (u i)), mul_div_sq _ _ _ hNBound] at h
        exact h
      · rw [hN q hq, ← pow_two (n746359 w u), mul_div_right_comm, div_self (pow_ne_zero 2 hNBound),
          one_mul] at h
        exact le_trans (mul_le_of_le_one_left' hc) h
  have base : ∀ m a b d : Fin 4, Equiv.swap 0 m 1 = a → Equiv.swap 0 m 2 = b →
      Equiv.swap 0 m 3 = d → w (u i) / n746359 w u * w (halfSymbol D δ (u a / u d) (u b / u d)) ^ 7 ≤ M := by
    intro m a b d ha hb hd
    have h := hjk m
    unfold normalizedRankWeight at h
    rw [coord_max_comp_perm5] at h
    simp only [Function.comp_apply] at h
    rw [Equiv.prod_comp (Equiv.swap 0 m) u, map_mul, map_pow, hProdBound,
      mul_pow_div_pow_succ _ _ _ hNBound 3 4 rfl, ha, hb, hd] at h
    exact h
  have swapLabel : ∀ a b d : Fin 4, w (u i) / n746359 w u * w (halfSymbol D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / n746359 w u * w (halfSymbol D δ (u b / u d) (u a / u d)) ^ 7 ≤ M := by
    intro a b d h
    rwa [valuation_halfSymbol_comm]
  have liftArgumentPerm : ∀ a b d : Fin 4, a ≠ b → b ≠ d →
      w (u i) / n746359 w u * w (halfSymbol D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / n746359 w u * w (halfSymbol D δ (u d / u b) (u a / u b)) ^ 7 ≤ M := by
    intro a b d hab hBounded3 h
    have e := halfSymbol_inv_le_max D w δ h2 hA (u a / u d) (u b / u d) (div_ne_zero (hu a) (hu d))
      (div_ne_zero (hu b) (hu d))
    rw [one_div_div, div_div_div_cancel_right₀ (hu d)] at e
    exact pow_seven_le_of_le_max _ _ _ _ _ _ e h (hRatioBound3 a b hab) (hRatioBound3 b d hBounded3)
  clear hpp hjk hProdBound hc hle
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
      | exact absurd rfl hij
      | exact absurd rfl hIL
      | exact absurd rfl hjl
      | exact base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact swapLabel _ _ _ <|
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <| liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact swapLabel _ _ _ <| liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <| swapLabel _ _ _ <|
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact swapLabel _ _ _ <|
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <| liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact swapLabel _ _ _ <| liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <| swapLabel _ _ _ <|
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact swapLabel _ _ _ <|
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <| liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact swapLabel _ _ _ <| liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <| swapLabel _ _ _ <|
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact swapLabel _ _ _ <|
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <| liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact swapLabel _ _ _ <| liftArgumentPerm _ _ _ (by decide) (by decide) <|
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact liftArgumentPerm _ _ _ (by decide) (by decide) <| swapLabel _ _ _ <|
          base 3 _ _ _ (by decide) (by decide) (by decide)

theorem matchedBasic_comp_perm4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem max_pow_seven_le {c B a b : Γ} (ha : c * a ^ 7 ≤ B) (hb : c * b ^ 7 ≤ B) :
    c * max a b ^ 7 ≤ B := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem pairing_mul_lt_sq_low_first {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q) (hScaleBound13 :
        WeightedSymbolSumBounds) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu1 : w (u 1) = n746359 w u) (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u)
    (hUpperBound : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (auxiliaryExpression D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (hTCube : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (auxiliaryExpression D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 1 * (w ((∏ i, u i) * sumLogDerivRatios D u ^ 7) / n746359 w u ^ 4) < M ^ 2 := by
  have hNonzero : ∀ i, u i ≠ 0 := hu.ne
  have hw0 : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.mpr fun h => hx ((Valuation.zero_iff w).mp h)
  have hNPos : 0 < n746359 w u := hu1 ▸ hw0 _ (hNonzero 1)
  have hMPos : 0 < M := zero_lt_iff.mpr hM
  have ha0 : w (u 0) ≤ n746359 w u := by
    unfold n746359
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  have hRewrite12 : ∀ m, m ≠ (0 : Fin 4) → w (u m) = n746359 w u := by
    intro m hm
    fin_cases m
    · exact absurd rfl hm
    · exact hu1
    · exact hu2
    · exact hu3
  have hJ3 : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (halfSymbol D δ (u l / u 1) (u 0 / u 1)) ^ 7 ≤ M * n746359 w u := by
    intro l hLowerBound hLamBound2
    have h := halfSymbol_term_le D w δ u hNonzero h2 hA M hpp hjk 0 1 l (by decide) (Ne.symm hLowerBound)
      (Ne.symm hLamBound2) hRewrite12
    rwa [div_mul_eq_mul_div, div_le_iff₀ hNPos] at h
  have hom : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (logDeriv2 D (u l / u 1)) ^ 7 ≤ M * n746359 w u := by
    intro l hLowerBound hLamBound2
    have h := hpp l 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos hNPos 2), map_mul, map_mul, map_pow, hRewrite12 l hLowerBound, hu1] at h
    refine (mul_le_mul_iff_of_pos_right hNPos).mp ?_
    calc w (u 0) * w (logDeriv2 D (u l / u 1)) ^ 7 * n746359 w u
        ≤ n746359 w u * w (logDeriv2 D (u l / u 1)) ^ 7 * n746359 w u := by
          gcongr
      _ = n746359 w u * n746359 w u * w (logDeriv2 D (u l / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * n746359 w u ^ 2 := h
      _ = M * n746359 w u * n746359 w u := by rw [pow_two, mul_assoc]
  have hBlock01 : w (u 0) * w (logDeriv2 D (u 0 / u 1)) ^ 7 ≤ M * n746359 w u := by
    have h := hpp 0 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos hNPos 2), map_mul, map_mul, map_pow, hu1] at h
    refine (mul_le_mul_iff_of_pos_right hNPos).mp ?_
    calc w (u 0) * w (logDeriv2 D (u 0 / u 1)) ^ 7 * n746359 w u
        = w (u 0) * n746359 w u * w (logDeriv2 D (u 0 / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * n746359 w u ^ 2 := h
      _ = M * n746359 w u * n746359 w u := by rw [pow_two, mul_assoc]
  set m : Γ := max (max (size D w δ (u 3 / u 1) (u 0 / u 1)) (size D w δ (u 2 / u 1) (u 0 / u 1)))
    (w (logDeriv2 D (u 0 / u 1))) with hm
  have hmM : w (u 0) * m ^ 7 ≤ M * n746359 w u := by
    refine max_pow_seven_le (max_pow_seven_le ?_ ?_) hBlock01
    · exact max_pow_seven_le (hJ3 3 (by decide) (by decide))
        (max_pow_seven_le (hom 3 (by decide) (by decide)) hBlock01)
    · exact max_pow_seven_le (hJ3 2 (by decide) (by decide))
        (max_pow_seven_le (hom 2 (by decide) (by decide)) hBlock01)
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
  have s0 : σ 0 = 2 := by rw [hσ]; decide
  have s1 : σ 1 = 3 := by rw [hσ]; decide
  have s2 : σ 2 = 0 := by rw [hσ]; decide
  have hSumEstimate3 : σ 3 = 1 := by rw [hσ]; decide
  have hSwapZero3 : (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 3 := by rw [hσ]; decide
  have v0 : (u ∘ σ) 0 = u 2 := by simp only [Function.comp_apply, s0]
  have v1 : (u ∘ σ) 1 = u 3 := by simp only [Function.comp_apply, s1]
  have v2 : (u ∘ σ) 2 = u 0 := by simp only [Function.comp_apply, s2]
  have v3 : (u ∘ σ) 3 = u 1 := by simp only [Function.comp_apply, hSumEstimate3]
  have hK := (hScaleBound13 K F D (u ∘ σ) (matchedBasic_comp_perm4 D u hu σ) w δ q h2 hA hF
    (by rw [coord_max_comp_perm5, v3]; exact hu1)).2
  simp only [sumLogDerivRatios, v0, v1, v2, v3] at hK
  set A := auxiliaryExpression D δ q (u ∘ σ) with hADef
  set B := auxiliaryExpression D δ q ((u ∘ σ) ∘ Equiv.swap 0 1) with hBDef
  have hHundredLeTSq := hUpperBound σ s0
  rw [s0] at hHundredLeTSq
  have hOutsideT := hTCube (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) hSwapZero3
  have hc : u ∘ ⇑(σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) = (u ∘ σ) ∘ Equiv.swap 0 1 := rfl
  rw [hc, hSwapZero3] at hOutsideT
  set K0 := u 3 ^ 2 * A + u 2 ^ 2 * B -
    u 2 * u 3 * logDeriv2 D (u 0 / u 1) * (logDeriv2 D (u 2 / u 3) + logDeriv2 D (u 0 / u 1)) with hK0
  have hS : w K0 ≤ w 2 * (n746359 w u * m) ^ 2 := by
    refine hK.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le ?_ 2))
    rw [hu3, hu2, map_mul, hu1]
    refine max_le (max_le ?_ ?_) ?_ <;> refine mul_le_mul' le_rfl ?_ <;> rw [hm]
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  set T := logDeriv2 D (u 0 / u 1) * sumLogDerivRatios D u with hT
  have hETBound : T = u 3 * (A / u 2) + u 2 * (B / u 3) - K0 / (u 2 * u 3) := by
    rw [hT, hK0, sumLogDerivRatios]
    field_simp [hNonzero 2, hNonzero 3]
    ring
  have hTLe3 : w T ≤
      max (max (w (u 3 * (A / u 2))) (w (u 2 * (B / u 3)))) (w (K0 / (u 2 * u 3))) := by
    rw [hETBound]
    exact (w.map_sub _ _).trans (max_le_max (w.map_add _ _) le_rfl)
  set C := u 0 ^ 2 * u 1 ^ 2 * u 2 * u 3 with hC
  unfold pp
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos (pow_pos hNPos 2) (pow_pos hNPos 4)), ← map_mul]
  have hDataZ : u 0 * u 1 * logDeriv2 D (u 0 / u 1) ^ 7 * ((∏ i, u i) * sumLogDerivRatios D u ^ 7) = C * T ^ 7 := by
    rw [hC, hT, Fin.prod_univ_four]
    ring
  rw [hDataZ]
  have hY : ∀ Y, w T ≤ w Y → w (C * Y ^ 7) < M ^ 2 * (n746359 w u ^ 2 * n746359 w u ^ 4) →
      w (C * T ^ 7) < M ^ 2 * (n746359 w u ^ 2 * n746359 w u ^ 4) := by
    intro Y hTY h
    refine lt_of_le_of_lt ?_ h
    rw [map_mul w C (T ^ 7), map_mul w C (Y ^ 7), map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hTY 7)
  have hNLe4 : n746359 w u ^ 2 * n746359 w u ^ 4 = n746359 w u ^ 6 := by rw [← pow_add]
  rw [hNLe4] at hY ⊢
  rcases le_max_iff.mp hTLe3 with h | h
  · rcases le_max_iff.mp h with h | h
    · refine hY _ h ?_
      have e : C * (u 3 * (A / u 2)) ^ 7 = (∏ i, u i) ^ 2 * (A / u 2) ^ 7 / u 2 * u 3 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [hNonzero 2]
      rw [e, map_mul, map_pow, hu3]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos hNPos 6)).mpr hHundredLeTSq
    · refine hY _ h ?_
      have e : C * (u 2 * (B / u 3)) ^ 7 = (∏ i, u i) ^ 2 * (B / u 3) ^ 7 / u 3 * u 2 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [hNonzero 3]
      rw [e, map_mul, map_pow, hu2]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos hNPos 6)).mpr hOutsideT
  · refine hY _ h ?_
    have e : C * (K0 / (u 2 * u 3)) ^ 7 * (u 2 ^ 6 * u 3 ^ 6) = u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7 := by
      rw [hC]
      field_simp [hNonzero 2, hNonzero 3]
    have hw : w (u 2 ^ 6 * u 3 ^ 6) = n746359 w u ^ 6 * n746359 w u ^ 6 := by
      rw [map_mul, map_pow, map_pow, hu2, hu3]
    have e' : w (C * (K0 / (u 2 * u 3)) ^ 7) * (n746359 w u ^ 6 * n746359 w u ^ 6) =
        w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) := by
      rw [← hw, ← map_mul, e]
    refine (mul_lt_mul_iff_of_pos_right (mul_pos (pow_pos hNPos 6) (pow_pos hNPos 6))).mp ?_
    rw [e']
    have h7 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    calc w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) = w (u 0) ^ 2 * n746359 w u ^ 2 * w K0 ^ 7 := by
          rw [map_mul, map_mul, map_pow, map_pow, map_pow, hu1]
      _ ≤ w (u 0) ^ 2 * n746359 w u ^ 2 * (w 2 * (n746359 w u * m) ^ 2) ^ 7 := by
          gcongr
      _ = w 2 ^ 7 * ((w (u 0) * m ^ 7) ^ 2 * n746359 w u ^ 16) := by
          simp only [mul_pow, ← pow_mul]
          rw [show n746359 w u ^ 16 = n746359 w u ^ 2 * n746359 w u ^ (2 * 7) by rw [← pow_add]]
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ w 2 ^ 7 * ((M * n746359 w u) ^ 2 * n746359 w u ^ 16) := by
          gcongr
      _ < (M * n746359 w u) ^ 2 * n746359 w u ^ 16 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos (mul_pos hMPos hNPos) 2)
            (pow_pos hNPos 16)) h7
      _ = M ^ 2 * n746359 w u ^ 6 * (n746359 w u ^ 6 * n746359 w u ^ 6) := by
          have e1 : (M * n746359 w u) ^ 2 * n746359 w u ^ 16 = M ^ 2 * n746359 w u ^ 18 := by
            rw [mul_pow, mul_assoc, ← pow_add]
          have e2 : M ^ 2 * n746359 w u ^ 6 * (n746359 w u ^ 6 * n746359 w u ^ 6) = M ^ 2 * n746359 w u ^ 18 := by
            rw [mul_assoc, ← pow_add, ← pow_add]
          rw [e1, e2]

theorem matchedBasic_comp_perm5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (τ : Equiv.Perm (Fin 4)) : NondegenerateSolution D (u ∘ τ) where
  eq := by
    show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact hu.eq
  ne i := hu.ne _
  off i j hij := hu.off _ _ (τ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem auxTerm_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (ρ : Equiv.Perm (Fin 4)) :
    normalizedRankWeight D w δ (u ∘ ρ) =
      w ((∏ i, u i) * halfSymbol D δ (u (ρ 1) / u (ρ 3)) (u (ρ 2) / u (ρ 3)) ^ 7) / n746359 w u ^ 4 := by
  unfold normalizedRankWeight
  rw [coord_max_comp_perm5, show ∏ i, (u ∘ ρ) i = ∏ i, u i from Equiv.prod_comp ρ u]
  rfl

theorem logDeriv_term_le_pairing {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c e : Fin 4)
    (hP : ∏ i, u i = u a * u b * (u c * u e)) :
    w ((∏ i, u i) * logDeriv2 D (u a / u b) ^ 7) / n746359 w u ^ 4 ≤ pp D w u a b := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : 0 < n746359 w u :=
    lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu a))) (hle a)
  unfold pp
  rw [hP, show n746359 w u ^ 4 = n746359 w u ^ 2 * n746359 w u ^ 2 by rw [← pow_add],
    show u a * u b * (u c * u e) * logDeriv2 D (u a / u b) ^ 7 =
      u a * u b * logDeriv2 D (u a / u b) ^ 7 * (u c * u e) by ring, map_mul, mul_div_mul_comm]
  refine mul_le_of_le_one_right' ?_
  rw [div_le_one₀ (pow_pos hN 2), map_mul, sq]
  exact mul_le_mul' (hle c) (hle e)

theorem halfSymbol_term_comm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (P : F) (N : Γ) (g h : F) :
    w (P * halfSymbol D δ g h ^ 7) / N = w (P * halfSymbol D δ h g ^ 7) / N := by
  have e : halfSymbol D δ g h = -halfSymbol D δ h g := by
    unfold halfSymbol symbol
    ring
  rw [e, map_mul, map_mul, map_pow, map_pow, Valuation.map_neg]

theorem halfSymbol_term_rotate_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (P : F) (N M : Γ) (a b c : Fin 4)
    (h1 : w (P * halfSymbol D δ (u a / u c) (u b / u c) ^ 7) / N ≤ M)
    (h3 : w (P * logDeriv2 D (u a / u b) ^ 7) / N ≤ M) (h4 : w (P * logDeriv2 D (u b / u c) ^ 7) / N ≤ M) :
    w (P * halfSymbol D δ (u c / u b) (u a / u b) ^ 7) / N ≤ M := by
  rw [← one_div_div (u b) (u c), ← div_div_div_cancel_right₀ (hu c) (u a) (u b)]
  rw [← div_div_div_cancel_right₀ (hu c) (u a) (u b)] at h3
  have hE := halfSymbol_inv_le_max D w δ h2 hA (u a / u c) (u b / u c) (div_ne_zero (hu a) (hu c))
    (div_ne_zero (hu b) (hu c))
  have key : ∀ z : F, w (halfSymbol D δ (1 / (u b / u c)) (u a / u c / (u b / u c))) ≤ w z →
      w (P * halfSymbol D δ (1 / (u b / u c)) (u a / u c / (u b / u c)) ^ 7) / N ≤
        w (P * z ^ 7) / N := by
    intro z hz
    have hmono : ∀ A B : Γ, A ≤ B → w P * A ^ 7 / N ≤ w P * B ^ 7 / N := fun A B h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
    simp only [map_mul, map_pow]
    exact hmono _ _ hz
  rcases le_max_iff.1 hE with h | h
  · exact (key _ h).trans h1
  rcases le_max_iff.1 h with h | h
  · exact (key _ h).trans h3
  · exact (key _ h).trans h4

theorem pairing_mul_lt_sq_low_second {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q) (hScaleBound13 :
        WeightedSymbolSumBounds) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu0 : w (u 0) = n746359 w u) (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u)
    (hUpperBound : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (auxiliaryExpression D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (hTCube : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (auxiliaryExpression D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 1 0 * (w ((∏ i, u i) * sumLogDerivRatios D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) ^ 7) /
      n746359 w u ^ 4) < M ^ 2 := by
  set τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3 with hτ
  have e0 : τ 0 = 1 := by rw [hτ]; decide
  have e1 : τ 1 = 0 := by rw [hτ]; decide
  have e2 : τ 2 = 3 := by rw [hτ]; decide
  have e3 : τ 3 = 2 := by rw [hτ]; decide
  have hNonzero := hu.ne
  have hP : ∏ i, (u ∘ τ) i = ∏ i, u i := Equiv.prod_comp τ u
  have hN : n746359 w (u ∘ τ) = n746359 w u := coord_max_comp_perm5 w u τ
  have hpp' : ∀ i j, pp D w (u ∘ τ) i j ≤ M := fun i j => by
    have := hpp (τ i) (τ j)
    unfold pp at this ⊢
    rw [hN]
    exact this
  have hProductNonneg2 : ∀ a b c e : Fin 4, ∏ i, u i = u a * u b * (u c * u e) →
      w ((∏ i, u i) * logDeriv2 D (u a / u b) ^ 7) / n746359 w u ^ 4 ≤ M := fun a b c e h =>
    (logDeriv_term_le_pairing D w u hNonzero a b c e h).trans (hpp a b)
  have hK6 : w ((∏ i, u i) * halfSymbol D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 0
    rw [auxTerm_comp_perm] at this
    exact this
  have k1_2 : w ((∏ i, u i) * halfSymbol D δ (u 0 / u 3) (u 2 / u 3) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 1
    rw [auxTerm_comp_perm] at this
    exact this
  have k2 : w ((∏ i, u i) * halfSymbol D δ (u 0 / u 3) (u 1 / u 3) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 2
    rw [auxTerm_comp_perm, halfSymbol_term_comm] at this
    exact this
  have hLower8 : w ((∏ i, u i) * halfSymbol D δ (u 1 / u 0) (u 2 / u 0) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 3
    rw [auxTerm_comp_perm] at this
    exact this
  have hIndexBound4 : ∀ k, normalizedRankWeight D w δ ((u ∘ τ) ∘ Equiv.swap 0 k) ≤ M := by
    intro k
    rw [show (u ∘ ⇑τ) ∘ ⇑(Equiv.swap 0 k) = u ∘ ⇑(τ * Equiv.swap 0 k) from rfl, auxTerm_comp_perm]
    fin_cases k
    · show w ((∏ i, u i) * halfSymbol D δ (u 0 / u 2) (u 3 / u 2) ^ 7) / n746359 w u ^ 4 ≤ M
      rw [halfSymbol_term_comm]
      exact halfSymbol_term_rotate_le D w δ h2 hA u hNonzero _ _ M 0 2 3 k1_2
        (hProductNonneg2 0 2 1 3 (by rw [Fin.prod_univ_four]; ring))
        (hProductNonneg2 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * halfSymbol D δ (u 1 / u 2) (u 3 / u 2) ^ 7) / n746359 w u ^ 4 ≤ M
      rw [halfSymbol_term_comm]
      exact halfSymbol_term_rotate_le D w δ h2 hA u hNonzero _ _ M 1 2 3 hK6
        (hProductNonneg2 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (hProductNonneg2 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * halfSymbol D δ (u 0 / u 2) (u 1 / u 2) ^ 7) / n746359 w u ^ 4 ≤ M
      exact halfSymbol_term_rotate_le D w δ h2 hA u hNonzero _ _ M 1 2 0 hLower8
        (hProductNonneg2 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (hProductNonneg2 2 0 1 3 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * halfSymbol D δ (u 0 / u 1) (u 3 / u 1) ^ 7) / n746359 w u ^ 4 ≤ M
      rw [halfSymbol_term_comm]
      exact halfSymbol_term_rotate_le D w δ h2 hA u hNonzero _ _ M 0 1 3 k2
        (hProductNonneg2 0 1 2 3 (by rw [Fin.prod_univ_four]; ring))
        (hProductNonneg2 1 3 0 2 (by rw [Fin.prod_univ_four]; ring))
  have hHundredLeTSq : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (auxiliaryExpression D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := hTCube (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, e2])
    rw [hP]
    exact this
  have hOutsideT : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (auxiliaryExpression D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := hUpperBound (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, e3])
    rw [hP]
    exact this
  have hv1 : w ((u ∘ τ) 1) = n746359 w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e1]; exact hu0
  have hVSpec3 : w ((u ∘ τ) 2) = n746359 w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e2]; exact hu3
  have hVal : w ((u ∘ τ) 3) = n746359 w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e3]; exact hu2
  have f := pairing_mul_lt_sq_low_first D (u ∘ τ) (matchedBasic_comp_perm5 D u hu τ) w δ q h2 hA hF hScaleBound13
      M hM hpp' hIndexBound4 hv1 hVSpec3
    hVal hHundredLeTSq hOutsideT
  have hp : pp D w (u ∘ τ) 0 1 = pp D w u 1 0 := by
    unfold pp
    rw [hN, Function.comp_apply, Function.comp_apply, e0, e1]
  rw [hp, hP, hN] at f
  exact f

theorem logDeriv_div3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : logDeriv2 D (a / b) = logDeriv2 D a - logDeriv2 D b := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem matchedBasic_comp_perm6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_scaled_term_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (hN : ∀ i, w (u i) = n746359 w u) (k : Fin 4) (E : F) :
    w ((∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k) = w E ^ 7 := by
  have hkReal : w (u k) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu k)
  have h1 : ∀ i, w (u i / u k) = 1 := fun i => by
    rw [map_div₀, hN i, ← hN k, div_self hkReal]
  have h2 : (∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k = E ^ 7 * (∏ i, (u i / u k)) ^ 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have := hu k
    field_simp
  rw [h2, map_mul, map_pow, map_pow, map_prod]
  simp [h1]

theorem max_pow_seven_le_of_le (a b c : Γ) (ha : a ^ 7 ≤ c) (hb : b ^ 7 ≤ c) : max a b ^ 7 ≤ c := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem pairing_mul_eq_sq_balanced {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q) (hScaleBound13 :
        WeightedSymbolSumBounds) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hN : ∀ i, w (u i) = n746359 w u)
    (hT1 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 1 →
      w ((∏ i, u i) ^ 2 * (auxiliaryExpression D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) = M ^ 2)
    (hUpperBound : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (auxiliaryExpression D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 3 * (w ((∏ i, u i) * sumLogDerivRatios D u ^ 7) / n746359 w u ^ 4) = M ^ 2 := by
  have hNonzero : ∀ i, u i ≠ 0 := hu.ne
  have hNBound : n746359 w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).2 (hNonzero 0)
  have hMBound : 0 < M := zero_lt_iff.2 hM
  have hppEq : ∀ i j, pp D w u i j = w (logDeriv2 D (u i / u j)) ^ 7 := fun i j => by
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hNBound)
  have hom : ∀ i j, w (logDeriv2 D (u i / u j)) ^ 7 ≤ M := fun i j => by rw [← hppEq]; exact hpp i j
  have hJ3 : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → w (halfSymbol D δ (u l / u 3) (u 0 / u 3)) ^ 7 ≤ M := by
    intro l hLowerBound hLogBound9
    have := halfSymbol_term_le D w δ u hNonzero h2 hA M hpp hjk 0 3 l (by decide) (Ne.symm hLowerBound) (Ne.symm hLogBound9)
      (fun m _ => hN m)
    rwa [hN 0, div_self hNBound, one_mul] at this
  have hAtomCount2 : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → size D w δ (u l / u 3) (u 0 / u 3) ^ 7 ≤ M :=
    fun l hLowerBound hLogBound9 => max_pow_seven_le_of_le _ _ _ (hJ3 l hLowerBound hLogBound9)
        (max_pow_seven_le_of_le _ _ _ (hom _ _) (hom _ _))
  have hs0 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
  have hs1 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 := by decide
  have hSqrtLe4 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 0 := by decide
  have hAuxBound2 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 := by decide
  have hPos12 : (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 2 := by
    decide
  have hK := (hScaleBound13 K F D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)))
    (matchedBasic_comp_perm6 D u hu _) w δ q h2 hA hF (by rw [coord_max_comp_perm5]; exact hN _)).2
  have hInvTLe2 := hT1 (Equiv.swap 0 1 * Equiv.swap 1 2) hs0
  have hHundredLeTSq := hUpperBound (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) hPos12
  rw [hs0, valuation_scaled_term_eq w u hNonzero hN] at hInvTLe2
  rw [hPos12, valuation_scaled_term_eq w u hNonzero hN] at hHundredLeTSq
  have e2 : auxiliaryExpression D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 :
      Equiv.Perm (Fin 4))) =
      auxiliaryExpression D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
        ⇑(Equiv.swap 0 1)) :=
    rfl
  rw [e2] at hHundredLeTSq
  simp only [Function.comp_apply, hs0, hs1, hSqrtLe4, hAuxBound2, sumLogDerivRatios] at hK
  generalize auxiliaryExpression D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) = A1 at hK hInvTLe2
  generalize auxiliaryExpression D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
    ⇑(Equiv.swap 0 1)) = A2 at hK hHundredLeTSq
  have hT : max (max (w (u 2) * size D w δ (u 2 / u 3) (u 0 / u 3))
      (w (u 1) * size D w δ (u 1 / u 3) (u 0 / u 3))) (w (u 3 * logDeriv2 D (u 0 / u 3))) ^ 7 ≤
      n746359 w u ^ 7 * M := by
    refine max_pow_seven_le_of_le _ _ _ (max_pow_seven_le_of_le _ _ _ ?_ ?_) ?_
    · rw [mul_pow, hN]; exact mul_le_mul_right (hAtomCount2 2 (by decide) (by decide)) _
    · rw [mul_pow, hN]; exact mul_le_mul_right (hAtomCount2 1 (by decide) (by decide)) _
    · rw [map_mul, mul_pow, hN]; exact mul_le_mul_right (hom 0 3) _
  have hWeightAux4 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
  have hNM : 0 < n746359 w u ^ 7 * M := mul_pos (pow_pos (zero_lt_iff.2 hNBound) 7) hMBound
  have hX : w (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
      u 1 * u 2 * logDeriv2 D (u 0 / u 3) * (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3))) <
      n746359 w u ^ 2 * w A1 := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt (pow_le_pow_left' hK 7) ?_)
    rw [mul_pow, ← pow_mul, mul_comm 2 7, pow_mul]
    calc _ ≤ w 2 ^ 7 * (n746359 w u ^ 7 * M) ^ 2 := mul_le_mul_right (pow_le_pow_left' hT 2) _
      _ < (n746359 w u ^ 7 * M) ^ 2 := mul_lt_of_lt_one_left (pow_pos hNM 2) hWeightAux4
      _ = (n746359 w u ^ 2 * w A1) ^ 7 := by rw [mul_pow, mul_pow, hInvTLe2, ← pow_mul, ← pow_mul]
  have hSecondTerm : w (u 1 ^ 2 * A2) < n746359 w u ^ 2 * w A1 := by
    rw [map_mul, map_pow, hN]
    exact mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left' 7 (hInvTLe2 ▸ hHundredLeTSq))
      (pow_pos (zero_lt_iff.2 hNBound) 2)
  have hsplit : u 1 * u 2 * logDeriv2 D (u 0 / u 3) * (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3)) =
      u 2 ^ 2 * A1 + (u 1 ^ 2 * A2 - (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
        u 1 * u 2 * logDeriv2 D (u 0 / u 3) * (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3)))) := by ring
  have hSplitAux4 := congrArg w hsplit
  rw [Valuation.map_add_eq_of_lt_left]
    at hSplitAux4
  swap
  · rw [map_mul, map_pow, hN]; exact Valuation.map_sub_lt w hSecondTerm hX
  simp only [map_mul, map_pow, hN] at hSplitAux4
  rw [← sq, mul_assoc] at hSplitAux4
  have hBlockInv : w (logDeriv2 D (u 0 / u 3)) * w (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3)) = w A1 :=
    mul_left_cancel₀ (pow_ne_zero 2 hNBound) hSplitAux4
  have hProductSq : w (logDeriv2 D (u 0 / u 3)) ^ 7 * w (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3)) ^ 7 = M ^ 2 := by
    rw [← mul_pow, hBlockInv, hInvTLe2]
  have hg' : M ≤ w (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3)) ^ 7 := by
    by_contra hlt
    rw [not_le] at hlt
    have := lt_of_le_of_lt (mul_le_mul_left (hom 0 3) _) (mul_lt_mul_of_pos_left hlt hMBound)
    rw [hProductSq, ← sq] at this
    exact lt_irrefl _ this
  have hZeroOff : sumLogDerivRatios D u = (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3)) - 2 * logDeriv2 D (u 1 / u 2) := by
    unfold sumLogDerivRatios
    rw [logDeriv_div3 D _ _ (hNonzero 0) (hNonzero 1), logDeriv_div3 D _ _ (hNonzero 2) (hNonzero 3),
      logDeriv_div3 D _ _ (hNonzero 1) (hNonzero 2), logDeriv_div3 D _ _ (hNonzero 0) (hNonzero 3)]
    ring
  have hUpper : w (2 * logDeriv2 D (u 1 / u 2)) < w (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3)) := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_lt_of_le ?_ hg')
    rw [map_mul, mul_pow]
    exact lt_of_le_of_lt (mul_le_mul_right (hom 1 2) _) (mul_lt_of_lt_one_left hMBound hWeightAux4)
  have hGauge : w (sumLogDerivRatios D u) = w (logDeriv2 D (u 1 / u 2) + logDeriv2 D (u 0 / u 3)) := by
    rw [hZeroOff]; exact Valuation.map_sub_eq_of_lt_left w hUpper
  have hP : w (∏ i, u i) = n746359 w u ^ 4 := by
    rw [map_prod]; simp [hN]
  rw [hppEq 0 3, map_mul, map_pow, hP, hGauge, mul_div_cancel_left₀ _ (pow_ne_zero 4 hNBound)]
  exact hProductSq

theorem logDeriv_lt_of_pairing_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hN : ∀ i, w (u i) = n746359 w u) (hu : ∀ i, u i ≠ 0)
    (G : Γ) (h : pp D w u 0 1 * G < pp D w u 0 3 * G) :
    w (logDeriv2 D (u 0 / u 1)) < w (logDeriv2 D (u 0 / u 3)) := by
  have hn : n746359 w u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero w).2 (hu 0)
  have key : ∀ j, pp D w u 0 j = w (logDeriv2 D (u 0 / u j)) ^ 7 := by
    intro j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN 0, hN j]
    rw [show n746359 w u * n746359 w u * w (logDeriv2 D (u 0 / u j)) ^ 7 =
        w (logDeriv2 D (u 0 / u j)) ^ 7 * n746359 w u ^ 2 by rw [sq]; exact mul_comm _ _]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)
  have h' := lt_of_mul_lt_mul_right' h
  rw [key, key] at h'
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h'

end PairExclusionProof

theorem admissible_pair_exclusion_holds : AdmissiblePairExclusion := by
  intro hLoc K F _ _ _ _ _ D u hu w δ q hWeightAux4 hA hF hDataZ hrZeroCond r1 hInvMem4 huThreeBound
  obtain ⟨⟨_, _, hScaleBound13, _⟩, hSum7, _, hNSpec2, _, _⟩ := hLoc
  have hNLeReal := PairExclusionProof.not_controlled_comp_perm D w u hDataZ
  obtain ⟨hM, hB⟩ := PairExclusionProof.admissible_value_bounds D u hu w δ q hWeightAux4 hA hF hNSpec2 hSum7 hDataZ
  have hNonzero : ∀ i, u i ≠ 0 := hu.ne
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hep : f670928 D w u ≤ PairExclusionProof.pairingRadiusBase D w δ u := le_max_left _ _
  have hpp : ∀ i j, pp D w u i j ≤ PairExclusionProof.pairingRadiusBase D w δ u := fun i j =>
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hep
  have hjk : ∀ k, normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k) ≤ PairExclusionProof.pairingRadiusBase D w δ u := fun k =>
    le_trans (Finset.le_sup (f := fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
      (le_max_right _ _)
  have hControl := PairExclusionProof.coord_max_comp_perm5 w u
  have ty1 : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) = n746359 w u →
      IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) (auxiliaryExpression D δ q (u ∘ σ) / u (σ 0)) := fun σ h =>
    Or.inr ⟨fun i => hNLeReal (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inl ⟨by rw [hControl]; exact h, rfl⟩⟩
  have lo : ∀ k : Fin 4, w (u k) = n746359 w u → ¬ IsActiveIndex D w δ q u k → ∀ σ : Equiv.Perm (Fin 4), σ 0 = k →
      w ((∏ i, u i) ^ 2 * (auxiliaryExpression D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) <
          PairExclusionProof.pairingRadiusBase D w δ u ^ 2 := by
    intro k hk hr σ hσ
    subst hσ
    exact ((hB σ _ (ty1 σ hk)).2.2) hr
  have hApproxE2 : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) < n746359 w u → w (u (σ 2)) = n746359 w u →
      w (u (σ 3)) = n746359 w u → IsActiveIndex D w δ q u (σ 0) →
      pp D w u (σ 0) (σ 1) = PairExclusionProof.pairingRadiusBase D w δ u ∧
        w ((∏ i, u i) * sumLogDerivRatios D (u ∘ σ) ^ 7) / n746359 w u ^ 4 = PairExclusionProof.pairingRadiusBase D w δ u := by
    intro σ h0 h2 h3 hr
    have hIs : IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) ((u ∘ σ) 0 * auxiliaryExpression D δ q ((u ∘ σ) ∘
        Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) * sumLogDerivRatios D (u ∘ σ) / (u ∘ σ) 2) :=
      Or.inr ⟨fun i => hNLeReal (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inr ⟨by rw [hControl]; exact h0,
        by rw [hControl]; exact h2, by rw [hControl]; exact h3, rfl⟩⟩
    have e2 : (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) 0 = σ 2 := by simp [Equiv.Perm.mul_apply]
    have hEPrime := (hB (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) _ (ty1 (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4))
        (by rw [e2]; exact h2))).1
    rw [e2] at hEPrime
    exact PairExclusionProof.extremal_pairing_eq D w δ q u hNonzero _ hM hpp σ h0 h2 h3 ((hB σ _ hIs).2.1 hr) hEPrime
  have hOtherIndices2 : ∀ σ : Equiv.Perm (Fin 4), ∀ j, j ≠ σ 0 → j = σ 1 ∨ j = σ 2 ∨ j = σ 3 := by
    intro σ j hj
    obtain ⟨i, rfl⟩ := σ.surjective j
    fin_cases i
    · exact absurd rfl hj
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hundred_le_lam : ∀ k : Fin 4, w (u k) < n746359 w u → IsActiveIndex D w δ q u k → ∀ j, j ≠ k → w (u j) = n746359 w u := by
    intro k hk hr j hj
    obtain ⟨σ, E, hσ, hIs, hUnit⟩ := hr
    subst hσ
    have hr' : IsActiveIndex D w δ q u (σ 0) := ⟨σ, E, rfl, hIs, hUnit⟩
    rcases hIs with ⟨hn, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, h2, h3, -⟩⟩
    · exact absurd hn (hNLeReal σ)
    · rw [hControl] at h1; exact absurd h1 hk.ne
    · rw [hControl] at h2 h3
      have hp := (hApproxE2 σ hk h2 h3 hr').1
      have h1 : w (u (σ 1)) = n746359 w u := by
        refine le_antisymm (hle _) (not_lt.1 fun hlt => ?_)
        have hc := PairExclusionProof.pairing_lt_max_of_low D w u hu (σ 0) (σ 1) (σ.injective.ne (by decide)) hk hlt
        rw [hp] at hc
        exact absurd hc (not_lt.2 hep)
      rcases hOtherIndices2 σ j hj with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  have hu0 : w (u 0) = n746359 w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h0 => ?_)
    have hb := hundred_le_lam 0 h0 hrZeroCond
    have p := hApproxE2 1 h0 (hb 2 (by decide)) (hb 3 (by decide)) hrZeroCond
    have p1 : pp D w u 0 1 = PairExclusionProof.pairingRadiusBase D w δ u := p.1
    have p2 : w ((∏ i, u i) * sumLogDerivRatios D u ^ 7) / n746359 w u ^ 4 = PairExclusionProof.pairingRadiusBase D w δ u := p.2
    have f := PairExclusionProof.pairing_mul_lt_sq_low_first D u hu w δ q hWeightAux4 hA hF hScaleBound13 _ hM hpp hjk (hb 1 (by decide))
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) hInvMem4) (lo 3 (hb 3 (by decide)) huThreeBound)
    rw [p1, p2, ← sq] at f
    exact lt_irrefl _ f
  have hu1 : w (u 1) = n746359 w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h1 => ?_)
    have hb := hundred_le_lam 1 h1 r1
    have t0 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
    have t1 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 0 := by decide
    have t2 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 := by decide
    have hEstimate13 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 := by decide
    have p := hApproxE2 (Equiv.swap 0 1 * Equiv.swap 2 3) (by rw [t0]; exact h1) (by rw [t2]; exact hb 3 (by decide))
      (by rw [hEstimate13]; exact hb 2 (by decide)) (by rw [t0]; exact r1)
    obtain ⟨p1, p2⟩ := p
    rw [t0, t1] at p1
    have g := PairExclusionProof.pairing_mul_lt_sq_low_second D u hu w δ q hWeightAux4 hA hF hScaleBound13 _ hM hpp hjk hu0
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) hInvMem4) (lo 3 (hb 3 (by decide)) huThreeBound)
    rw [p1, p2, ← sq] at g
    exact lt_irrefl _ g
  refine ⟨hu0, hu1, fun hu2 hu3 => ?_⟩
  have hN : ∀ i, w (u i) = n746359 w u := by
    intro i; fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
  have f := PairExclusionProof.pairing_mul_lt_sq_low_first D u hu w δ q hWeightAux4 hA hF hScaleBound13 _ hM
      hpp hjk hu1 hu2 hu3 (lo 2 hu2 hInvMem4)
    (lo 3 hu3 huThreeBound)
  have h := PairExclusionProof.pairing_mul_eq_sq_balanced D u hu w δ q hWeightAux4 hA hF hScaleBound13 _ hM hpp hjk hN
    (fun σ hσ => (hB σ _ (ty1 σ (by rw [hσ]; exact hu1))).2.1 (by rw [hσ]; exact r1)) (lo 2 hu2 hInvMem4)
  exact PairExclusionProof.logDeriv_lt_of_pairing_lt D w u hN hNonzero _ (by rw [h]; exact f)

end ArithmeticCore.DiophantineExamples
