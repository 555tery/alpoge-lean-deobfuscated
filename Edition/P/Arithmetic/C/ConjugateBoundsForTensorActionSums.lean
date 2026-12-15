/- Reading edition
Combines a cardinality bound for matrix sets with conjugate Weil entry estimates and
transformed theta bounds to control conjugates of tensor action sums.
-/

module
public import P.Arithmetic.F.FiniteThetaSumsAndCyclotomicDescent
public import P.Arithmetic.A.ArchimedeanModularValueBound

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults NumberField UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

namespace TensorSumConjugateBound

open ArchimedeanBoundAssembly

variable {p : ℕ} [Fact p.Prime]

theorem card_sl_finset_le_pow_four (S : Finset SL(2, ZMod p)) : (S.card : ℝ) ≤ (p : ℝ) ^ 4 := by
  have h1 : S.card ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
    (Finset.card_le_univ S).trans
      (Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g.1 : Fin 2 → Fin 2 → ZMod p))
        Subtype.val_injective)
  have h2 : Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4 := by
    simp [ZMod.card, ← pow_mul]
  exact_mod_cast h1.trans h2.le

theorem norm_conjugate_tensor_sum_le (hWeightedCoeffBound : WeilEntriesConjugateBounded) {s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hw : IsWeilRepresentation ρ) (S : Finset SL(2, ZMod p))
    (σ : ℂ ≃+* ℂ) {μ μ' : ℂ} {τ τ' : ℍ} (γ : SL(2, ZMod p)) {M : ℝ}
    (hM : ∀ y : Fin 3 → ZMod p, ‖etaTwist κ s τ' y‖ ≤ M)
    (hconj : ∀ y : Fin 3 → ZMod p, σ (μ ^ k * etaTwist κ s τ y) = μ' ^ k * tensorAction ρ γ (etaTwist κ s τ') y)
    (x : Fin 3 → ZMod p) :
    ‖σ (μ ^ k * sumTensorActions ρ S (etaTwist κ s τ) x)‖ ≤
      (p : ℝ) ^ 4 * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) := by
  have hsum : μ ^ k * sumTensorActions ρ S (etaTwist κ s τ) x =
      ∑ h ∈ S, ∑ y, (∏ i, ρ h (x i) (y i)) * (μ ^ k * etaTwist κ s τ y) := by
    simp only [sumTensorActions, tensorAction, Finset.sum_apply, Finset.mul_sum]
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
  have hMBound : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [hsum, map_sum]
  calc _ ≤ (S.card : ℝ) * ((p : ℝ) ^ 3 * (‖μ'‖ ^ k * ((p : ℝ) ^ 3 * M))) :=
        norm_finset_sum_le_card_mul _ _ _ fun h _ => inner h
    _ ≤ _ := by gcongr; exact card_sl_finset_le_pow_four S

end TensorSumConjugateBound

open ArchimedeanBoundAssembly TensorSumConjugateBound in
theorem conjugate_bound_of_tensor_estimates : TensorSumConjugateBound := by
  intro hTLower hC hExtension3 hAuxThm hExpMul hWeightedCoeffBound hLast5 hDL F _ _ W p n s k _ κ ρ S L _ _ _ z hΔ hp ht hs hw hz σ x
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
  have hnum := norm_conjugate_tensor_sum_le hWeightedCoeffBound hw S σ' _ hθ hγ x
  have hScale17 : σ (z x) = σ' (μ ^ k * sumTensorActions ρ S (etaTwist κ s τ) x) := by rw [← hσ', hzFormula]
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
