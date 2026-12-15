/- Reading edition
Combines Weil-representation entry bounds, Galois conjugation of theta values,
discriminant lower bounds and numeric estimates to bound archimedean sizes of averaged
theta values divided by discriminant powers.
-/

module
public import P.Arithmetic.A.AveragedThetaValueStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace ArchimedeanBoundAssembly

variable {p : ℕ} [Fact p.Prime]

theorem norm_finset_sum_le_card_mul {α : Type} (t : Finset α) (f : α → ℂ) (M : ℝ)
    (h : ∀ a ∈ t, ‖f a‖ ≤ M) : ‖∑ a ∈ t, f a‖ ≤ t.card * M := by
  calc ‖∑ a ∈ t, f a‖ ≤ ∑ _a ∈ t, M := norm_sum_le_of_le t h
    _ = t.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

theorem card_vectors_zmod : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by
  simp [ZMod.card]

theorem card_cartan_normalizer_le_pow_four (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ((cartanNormalizer J).card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : (cartanNormalizer J).card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ]
      exact Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem norm_tensorAction_le (hWeightedCoeffBound : WeilEntriesConjugateBounded) {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}
    (hw : IsWeilRepresentation ρ) (g : SL(2, ZMod p)) {φ : (Fin 3 → ZMod p) → ℂ} {M : ℝ} (hφ : ∀ y, ‖φ y‖ ≤ M)
    (x : Fin 3 → ZMod p) : ‖tensorAction ρ g φ x‖ ≤ (p : ℝ) ^ 3 * M := by
  have h := norm_finset_sum_le_card_mul Finset.univ (fun y => (∏ i, ρ g (x i) (y i)) * φ y) M
    (fun y _ => by
      rw [norm_mul, norm_prod]
      calc (∏ i, ‖ρ g (x i) (y i)‖) * ‖φ y‖ ≤ 1 * M :=
            mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
              simpa using hWeightedCoeffBound p ρ hw (RingEquiv.refl ℂ) g (x i) (y i)) (hφ y) (norm_nonneg _)
              zero_le_one
        _ = M := one_mul M)
  rwa [Finset.card_univ, card_vectors_zmod, Nat.cast_pow] at h

theorem galois_conj_span_cover (hTLower : ThetaEtaTransformationAndExpansion) (hC : ModularValueGaloisCompatibility) (hAuxThm : ThetaEtaModularFormWithExpansion) {n s k : ℕ}
    {κ : (Fin 3 → ℤ) → ℤ} {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p)
    (ht : admissibleParams p n s k) (hs : IsTernaryThetaKernel n κ) (hw : IsWeilRepresentation ρ) (σ : ℂ ≃+* ℂ) {c₄ c₆ μ μ' : ℂ}
    {τ τ' : ℍ} (hCongr3 : IsScaledEisensteinPair c₄ c₆ τ μ) (hxSpec : IsScaledEisensteinPair (σ c₄) (σ c₆) τ' μ') :
    ∃ γ : SL(2, ℤ), ∀ y, σ (μ ^ k * etaTwist κ s τ y) =
      μ' ^ k * tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (etaTwist κ s τ') y := by
  have hF := fun x => hAuxThm p n s k κ ρ hp ht hs hw x
  choose g hg hint _ _ using hF
  have hGEq16 : ∀ x, (g x : ℍ → ℂ) = fun τ => etaTwist κ s τ x := fun x => funext (hg x)
  have hDistEq := (hTLower p n s k κ ρ hp ht hs hw).1
  have hSlash2 : ∀ (γ : SL(2, ℤ)) x, (g x : ℍ → ℂ) ∣[(k : ℤ)] γ =
      ∑ y, (∏ i, ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (y i)) • (g y : ℍ → ℂ) := by
    intro γ x
    funext τ
    rw [hGEq16, hDistEq γ τ x]
    simp [tensorAction, Finset.sum_apply, hg]
  obtain ⟨γ, hγ⟩ := hC p (Fin 3 → ZMod p) (fun _ => k) g σ (Equiv.refl _) (by omega) (fun _ => rfl)
    (fun x γ => by
      rw [hSlash2 γ x]
      exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl, rfl⟩))
    (fun x m => by obtain ⟨a, ha⟩ := hint x m; simp [ha])
    c₄ c₆ τ τ' μ μ' hCongr3 hxSpec
  refine ⟨γ, fun y => ?_⟩
  have h := hγ y
  simp only [Equiv.refl_apply] at h
  rw [← hg y, h, hGEq16, hDistEq γ τ' y]

theorem norm_conj_average_le (hWeightedCoeffBound : WeilEntriesConjugateBounded) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : IsWeilRepresentation ρ) (J : Matrix (Fin 2) (Fin 2) (ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖etaTwist κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * etaTwist κ s τ y) = μ' ^ k * tensorAction ρ γ (etaTwist κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * averageOverNormalizer ρ J (etaTwist κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have hMBound : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hsum : μ ^ k * averageOverNormalizer ρ J (etaTwist κ s τ) x =
      ∑ h ∈ cartanNormalizer J, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * etaTwist κ s τ y) := by
    simp only [averageOverNormalizer, tensorAction, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => by ring
  have inner : ∀ h : SL(2, ZMod p),
      ‖σ (∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * etaTwist κ s τ y))‖ ≤
        (p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) := by
    intro h
    rw [map_sum]
    have hb := norm_finset_sum_le_card_mul Finset.univ
      (fun y => σ ((∏ i, ρ h (x i) (y i)) * (μ ^ k * etaTwist κ s τ y))) (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))
      (fun y _ => by
        rw [map_mul, hconj, norm_mul, norm_mul, norm_pow, map_prod, norm_prod]
        calc (∏ i, ‖σ (ρ h (x i) (y i))‖) * (‖μ'‖ ^ k * ‖tensorAction ρ γ (etaTwist κ s τ') y‖)
            ≤ 1 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M)) :=
              mul_le_mul (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
                  hWeightedCoeffBound p ρ hw σ h (x i) (y i))
                (mul_le_mul_of_nonneg_left (norm_tensorAction_le hWeightedCoeffBound hw γ hM y) (by positivity))
                (by positivity) zero_le_one
          _ = ‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M) := one_mul _)
    rwa [Finset.card_univ, card_vectors_zmod, Nat.cast_pow] at hb
  rw [hsum, map_sum]
  calc _ ≤ ((cartanNormalizer J).card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        norm_finset_sum_le_card_mul _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact card_cartan_normalizer_le_pow_four J

theorem discriminant_eq_scaled {d c₄ c₆ μ : ℂ} {τ : ℍ} (hd : 1728 * d = c₄ ^ 3 - c₆ ^ 2)
    (h : IsScaledEisensteinPair c₄ c₆ τ μ) : d = μ ^ 12 * ModularForm.discriminant τ := by
  obtain ⟨-, h4, h6⟩ := h
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
  subst h4 h6
  linear_combination hd / 1728

theorem inv_discriminant_le (hDL : DiscriminantOrE4Lower) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) :
    1 / ‖ModularForm.discriminant τ‖ ≤
      1000 * max 1 ‖ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ‖ := by
  have hΔ : ModularForm.discriminant τ ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  have hpos : 0 < ‖ModularForm.discriminant τ‖ := norm_pos_iff.2 hΔ
  rw [norm_div, norm_pow]
  rcases le_max_iff.1 (hDL τ hτ) with h | h
  · calc 1 / ‖ModularForm.discriminant τ‖ ≤ 1000 := by rw [div_le_iff₀ hpos]; linarith
      _ ≤ _ := by nlinarith [le_max_left 1 (‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖)]
  · calc 1 / ‖ModularForm.discriminant τ‖ ≤
          1000 * (‖ModularForm.E₄ τ‖ ^ 3 / ‖ModularForm.discriminant τ‖) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hpos]; linarith
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem archimedean_assembly_bound {k s : ℕ} (hEqOn : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10) {P Z m e D M : ℝ}
    (hP : 10 ^ 7 ≤ P) (hZPos : 0 ≤ Z)
    (hDataZ : Z ≤ P ^ 4 * (P ^ 3 * (m ^ k * (P ^ 3 * (1000 * P ^ 2 * e ^ s))))) (hm : 0 < m) (he : 0 < e)
    (hD : D = e ^ 24) (hinv : 1 / D ≤ 1000 * M) (hM : 1 ≤ M) :
    Z ^ 24 / (m ^ 12 * D) ^ (2 * k) ≤ P ^ 300 * M ^ 3 := by
  subst hD
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP
  set A : ℝ := 1000 * P ^ 12 with hA
  have hZ' : Z ≤ A * (m ^ k * e ^ s) := by rw [hA]; convert hDataZ using 1; ring
  have hDivBound : Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) ≤ A ^ 24 * (1 / e ^ 24) ^ 3 := by
    calc Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k)
        ≤ (A * (m ^ k * e ^ s)) ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) := by
          gcongr
      _ = A ^ 24 * (1 / e ^ 24) ^ 3 := by
          have hm' : m ≠ 0 := hm.ne'
          have heBound2 : e ≠ 0 := he.ne'
          rcases hEqOn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp <;> ring
  have hInvPos : 0 ≤ 1 / e ^ 24 := by positivity
  have hIneq2 : (1 / e ^ 24) ^ 3 ≤ (1000 * M) ^ 3 := pow_le_pow_left₀ hInvPos hinv 3
  have hCombo12 : (10 : ℝ) ^ 84 ≤ P ^ 12 := by
    calc (10 : ℝ) ^ 84 = ((10 : ℝ) ^ 7) ^ 12 := by norm_num
      _ ≤ P ^ 12 := pow_le_pow_left₀ (by norm_num) hP 12
  have hconst : A ^ 24 * 1000 ^ 3 ≤ P ^ 300 := by
    rw [hA]
    have hP288Nonneg : (0 : ℝ) ≤ P ^ 288 := by positivity
    calc (1000 * P ^ 12) ^ 24 * 1000 ^ 3 = 10 ^ 81 * P ^ 288 := by ring
      _ ≤ P ^ 12 * P ^ 288 := by nlinarith
      _ = P ^ 300 := by ring
  calc Z ^ 24 / (m ^ 12 * e ^ 24) ^ (2 * k) ≤ A ^ 24 * (1 / e ^ 24) ^ 3 := hDivBound
    _ ≤ A ^ 24 * (1000 * M) ^ 3 := by gcongr
    _ = A ^ 24 * 1000 ^ 3 * M ^ 3 := by ring
    _ ≤ P ^ 300 * M ^ 3 := by gcongr

def twoPow6 (m : ℕ) : ℕ := 2 ^ m

theorem ten_million_le_two_pow (m : ℕ) (hm : 24 ≤ m) : 10 ^ 7 ≤ twoPow6 m :=
  (by norm_num : 10 ^ 7 ≤ 2 ^ 24).trans (Nat.pow_le_pow_right (by norm_num) hm)

theorem ten_million_le_of_huge_prime_threshold_le {q : ℕ} (hq : hugePrimeThreshold ≤ q) : 10 ^ 7 ≤ q :=
  (ten_million_le_two_pow (2 ^ 160) (by norm_num)).trans hq

end ArchimedeanBoundAssembly

open ArchimedeanBoundAssembly in
theorem archimedean_bound_assembly : ArchimedeanBoundAssembly := by
  intro hTLower hC hExtension3 hAuxThm hExpMul hWeightedCoeffBound hLast5 hDL F _ _ W p n s k _ κ ρ J L _ _ _ z hΔ hp ht hs hw hz σ x
  obtain ⟨ι, τ, μ, hCongr3, hzFormula⟩ := hz
  obtain ⟨σ', hσ'⟩ := hExpMul L ι σ
  have hSeventh := ten_million_le_of_huge_prime_threshold_le hp
  have hp20 : 20 ≤ p := le_trans (by norm_num) hSeventh
  have hP : (10 : ℝ) ^ 7 ≤ p := by exact_mod_cast hSeventh
  have hrel : 1728 * ι (algebraMap F L W.Δ) =
      ι (algebraMap F L W.c₄) ^ 3 - ι (algebraMap F L W.c₆) ^ 2 := by
    have h := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have hSumZero3 : 1728 * σ' (ι (algebraMap F L W.Δ)) =
      σ' (ι (algebraMap F L W.c₄)) ^ 3 - σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    have h := congrArg σ' hrel
    simp only [map_mul, map_sub, map_pow, map_ofNat] at h
    exact h
  have hdNonneg : σ' (ι (algebraMap F L W.Δ)) ≠ 0 := by
    rw [hσ']; exact (map_ne_zero σ).2 ((map_ne_zero _).2 hΔ)
  have hSingle4 : σ' (ι (algebraMap F L W.c₄)) ^ 3 ≠ σ' (ι (algebraMap F L W.c₆)) ^ 2 := by
    intro h
    apply hdNonneg
    have h' := hSumZero3
    rw [h, sub_self] at h'
    simpa using h'
  obtain ⟨τ', μ', hfd, hxSpec, -, -⟩ := hExtension3 _ _ hSingle4
  obtain ⟨γ, hγ⟩ := galois_conj_span_cover hTLower hC hAuxThm hp20 ht hs hw σ' hCongr3 hxSpec
  have hκ : ∀ v, κ v ^ 2 ≤ 1 := fun v => by rw [hs.1 v]; split_ifs <;> norm_num
  have hθ : ∀ y : Fin 3 → ZMod p, ‖etaTwist κ s τ' y‖ ≤ 1000 * (p : ℝ) ^ 2 * ‖ModularForm.eta τ'‖ ^ s := by
    intro y
    rw [etaTwist, norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right ((hLast5 p κ τ' hκ hfd).2 y) (by positivity)
  have hnum := norm_conj_average_le hWeightedCoeffBound hw J σ' _ hθ hγ x
  have hScale17 : σ (z x) = σ' (μ ^ k * averageOverNormalizer ρ J (etaTwist κ s τ) x) := by rw [← hσ', hzFormula]
  have hSigmaEq : σ (algebraMap F L W.Δ) = μ' ^ 12 * ModularForm.discriminant τ' := by
    rw [← hσ']; exact discriminant_eq_scaled hSumZero3 hxSpec
  have hSigmaNeZero : σ (algebraMap F L (jInv2 W)) =
      ModularForm.E₄ τ' ^ 3 / ModularForm.discriminant τ' := by
    have e1 : σ (algebraMap F L (jInv2 W)) =
        σ' (ι (algebraMap F L W.c₄)) ^ 3 / σ (algebraMap F L W.Δ) := by
      simp only [jInv2, map_div₀, map_pow, hσ']
    have hμ' := hxSpec.1
    rw [e1, hxSpec.2.1, hSigmaEq]
    field_simp
  have hm : 0 < ‖μ'‖ := norm_pos_iff.2 hxSpec.1
  have he : 0 < ‖ModularForm.eta τ'‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero τ'.im_pos)
  have hD : ‖ModularForm.discriminant τ'‖ = ‖ModularForm.eta τ'‖ ^ 24 := by
    rw [ModularForm.discriminant, norm_pow]
  rw [map_div₀, map_pow, map_pow, norm_div, norm_pow, norm_pow, hScale17, hSigmaEq, hSigmaNeZero, norm_mul, norm_pow]
  exact archimedean_assembly_bound (ht.2.2.imp (fun h => h.2) (fun h => h.2)) hP (norm_nonneg _) hnum hm he hD
    (inv_discriminant_le hDL hfd) (le_max_left _ _)

end ArithmeticCore.ExtendedVars.RationalPlaces
