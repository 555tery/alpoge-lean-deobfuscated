/- Reading edition
Combines Taylor and elimination hypotheses for imported models, bounding the resulting
degree expressions by up to five iterations of the growth function.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.F.FamilyBoundFromTaylorAndElimination

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.AuxiliaryTower ArithmeticCore.V.WittConstruction
open ArithmeticCore.UniformSelection.Core (ImportedModel)

namespace derivativeShiftCoordStep

theorem derivativeShift_bound_le_iterate_three {G : ℕ → ℕ} (hG : Good G) {g s n : ℕ} (hs : s ≤ g) :
    g + n + 2 * (s + 1) * n ≤ G^[3] (g + n) := by
  have h₂ : 2 * (s + 1) ≤ G^[1] (g + n) := by
    have hb := hG.2 (g + n)
    have h2 : 2 * (s + 1) ≤ (g + n + 2) ^ (g + n + 2) :=
      calc 2 * (s + 1) ≤ (g + n + 2) ^ 2 := by rw [sq]; nlinarith [Nat.zero_le (g + n), Nat.zero_le s]
        _ ≤ (g + n + 2) ^ (g + n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h2.trans hb
  have hn : n ≤ G^[1] (g + n) := (by omega : n ≤ g + n).trans (hG.le_growth_iterate 1 _)
  have h₁ : 2 * (s + 1) * n ≤ G^[2] (g + n) := hG.val_prod_le_add h₂ hn
  exact hG.val_add_le (hG.le_growth_iterate 2 _) h₁

theorem degree_factor_le_exp_log_sq {G : ℕ → ℕ} (hG : Good G) {g n k a D' : ℕ} (hD : D' ≤ G^[4] (g + n)) :
    a * k + D' ≤ G^[5] (g + n + k + a) := by
  have hak : a * k ≤ G^[4] (g + n + k + a) :=
    hG.up (hG.val_prod_le_add (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)) (by norm_num)
  have hD' : D' ≤ G^[4] (g + n + k + a) := hD.trans (hG.iterate_growth_le_tower le_rfl (by omega))
  exact hG.val_add_le hak hD'

theorem sum_add_product_le_second_iterate {G : ℕ → ℕ} (hG : Good G) {g s n k a : ℕ} (hs : s ≤ g) :
    s + n + a * k ≤ G^[2] (g + n + k + a) := by
  have h₀ : s + n ≤ G^[1] (g + n + k + a) := (by omega : s + n ≤ g + n + k + a).trans (hG.le_growth_iterate 1 _)
  have h₁ : a * k ≤ G^[1] (g + n + k + a) := hG.val_prod_le_add (i := 0) (by simp only [Function.iterate_zero, id_eq]; omega) (by simp only [Function.iterate_zero, id_eq]; omega)
  exact hG.val_add_le h₀ h₁

end derivativeShiftCoordStep

open derivativeShiftCoordStep in
theorem family_bound_of_taylor_elimination : derivativeShiftCoordStep := by
  intro G G' hL taylor elim γ Φ B _ _ _ s 𝓜 I g hM hC hB n hn
  have hG : Good G := hL.1
  have hs : s ≤ g := by have := hB.1; omega
  obtain ⟨D', hOrdLe, hD'⟩ := taylor γ Φ B s 𝓜 I g hM hC hB n (2 * (s + 1) * n) hn
  have hPowLe16 : D' ≤ G^[4] (g + n) := by
    have := hG.growth_le_step (derivativeShift_bound_le_iterate_three hG (n := n) hs)
    exact hOrdLe.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨D', hL.le hPowLe16 (by norm_num), fun k a => ?_⟩
  obtain ⟨e₀, hE0Mem, he₀⟩ := elim s n (a * k) hn
  have hE0Le : e₀ ≤ G^[3] (g + n + k + a) := by
    have := hG.growth_le_step (sum_add_product_le_second_iterate hG (n := n) (k := k) (a := a) hs)
    exact hE0Mem.trans (by simpa [Function.iterate_succ_apply'] using this)
  refine ⟨max e₀ (a * k + D'), hL.le (max_le (hG.up hE0Le (by norm_num)) (degree_factor_le_exp_log_sq hG hPowLe16)) (by norm_num),
    fun p _ hp c hc Q₀ hQ3 hk => ?_⟩
  obtain ⟨m, J, A, h, hh, hMonicRel, hFrob, hExists⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (PrimeCoordinates.PrimeFieldClosure p)
    (Q₀ ^ a) (pow_ne_zero a hQ3) (pow_mem_weightAtMost3 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, hMonicRel.trans (le_max_left _ _), hFrob, fun i =>
    ⟨mem_weightAtMost_of_le (hExists i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (pow_mem_weightAtMost3 hR₀ a) (triple_form_linear_pow 𝓜 κ hF a) (J i) (hExists i).1
  exact ⟨R', mem_weightAtMost_of_le hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end ArithmeticCore.V.Vojta.TransferCertificate
