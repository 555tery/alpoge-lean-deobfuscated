/- Reading edition
Proves squared and linearized distance bounds for geodesic interpolants in a geodesic
valuation, sums them over refined planar grid cells, and derives arbitrarily small total
cell and boundary approximation errors.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCosts
public import P.Auxiliary.G.GeodesicValuationDistanceConvexity
import P.Auxiliary.G.GridComponentEntropySumBound

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorWordExpansion

theorem dist_geodesic_sq_le2 {P : Type} (G : GeodesicValuation P) (z c p : P) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hp : G.d z p ≤ t) :
    G.d (G.interp z c t) p ^ 2 ≤ t ^ 2 * (G.d z c - 1) ^ 2 + 2 * t * G.d z c * (t - (G.d z c - G.d p c)) := by
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self ht
  have hSegProp := G.dist_sq_le_of_segment ht' (G.interp_distances z c t ht').1 (G.interp_distances z c t ht').2 p
  have hD : |G.d z c - G.d p c| ≤ t := by
    have h₁ := G.d_triangle z p c
    have h₂ := G.d_triangle p z c
    rw [G.d_comm p z] at h₂
    rw [abs_le]
    constructor <;> linarith
  have h₁ : G.d z p ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (G.d_nonneg z p) hp 2
  have h₂ : (G.d z c - G.d p c) ^ 2 ≤ t ^ 2 := sq_le_sq' (abs_le.1 hD).1 (abs_le.1 hD).2
  rw [G.d_comm c p] at hSegProp
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h₂ ht.1.le]

private theorem dist_geodesic_le_linear {P : Type} (G : GeodesicValuation P) (z c p : P) {t η ρ : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hp : G.d z p ≤ t) (hη : 0 < η) (hρ : |G.d z c - 1| ≤ ρ) (hRhoLeTwo : ρ ≤ 2) :
    G.d (G.interp z c t) p ≤ t * (ρ + η / 2) + 3 / η * (t - (G.d z c - G.d p c)) := by
  have hDistBound := dist_geodesic_sq_le2 G z c p ht hp
  have hδ : 0 ≤ t - (G.d z c - G.d p c) := by linarith [G.d_triangle z p c]
  generalize t - (G.d z c - G.d p c) = δ at *
  have htLeft := ht.1
  have hRhoNonneg : 0 ≤ ρ := (abs_nonneg _).trans hρ
  have h₁ : t ^ 2 * (G.d z c - 1) ^ 2 ≤ (t * ρ) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 hρ).1 (abs_le.1 hρ).2) (sq_nonneg t)
  have h₂ : 2 * t * G.d z c * δ ≤ (t * (η / 2) + 3 / η * δ) ^ 2 := by
    have hℓ : G.d z c ≤ 3 := by linarith [(abs_le.1 hρ).2]
    have hCancelEta : 4 * (t * (η / 2) * (3 / η * δ)) = 2 * t * 3 * δ := by field_simp; ring
    have : 2 * t * G.d z c * δ ≤ 2 * t * 3 * δ := by gcongr
    linarith [sq_nonneg (t * (η / 2) - 3 / η * δ)]
  have h₃ : 0 ≤ t * ρ * (t * (η / 2) + 3 / η * δ) := by positivity
  exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2

private theorem sum_cell_geodesic_error_le {P : Type} (G : GeodesicValuation P) {m h : ℕ} {ι : ExtendedGridPoint m →
    P} {Φ : EuclideanPlane → P} {κ η : ℝ}
    (hm : 2 ≤ m) (hh : 0 < h) (hκ : κ ≤ 1) (hη : 0 < η) (hΦ : GridDistortion.IsLipschitzOnSquare G.toTensorValuation Φ)
    (hι : GridDistortion.ControlledApprox G.toTensorValuation ι Φ κ) :
    ∑ s : ImportedHeightTransferSite (2 * m * h), ∑ l, G.d (G.interp (Φ (cellCenter s)) (ι (target
        (leadingCoefficientSpace s) l)) (1 / (2 * m * h : ℕ)))
        (Φ (edgeMidpoint (cellEdge s l))) ≤
      (4 * (κ + 2 / m + η / 2) + 3 / η * (8 * m * (1 / m ^ 2 + 2 * κ))) * (2 * m * h : ℕ) := by
  have hg : (1 : ℝ) ≤ (2 * m * h : ℕ) := by exact_mod_cast (by positivity : 0 < 2 * m * h)
  have ht : (1 : ℝ) / (2 * m * h : ℕ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg⟩
  have hρ : κ + 2 / m ≤ 2 := by
    have : (2 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hm)
    linarith
  calc _ ≤ ∑ s : ImportedHeightTransferSite (2 * m * h), ∑ l : CellSide,
        (1 / (2 * m * h : ℕ) * (κ + 2 / m + η / 2) + 3 / η * GridDistortion.componentEntropy G.toTensorValuation ι Φ s l) :=
        sum_le_sum fun s _ => sum_le_sum fun l _ =>
          dist_geodesic_le_linear G _ _ _ ht (hΦ.dist_cellCenter_edgeMidpoint_le s l) hη (hι.abs_dist_cellCenter_target_sub_one_le s l) hρ
    _ = 4 * (κ + 2 / m + η / 2) * (2 * m * h : ℕ) +
        3 / η * ∑ s : ImportedHeightTransferSite (2 * m * h), ∑ l : CellSide,
            GridDistortion.componentEntropy G.toTensorValuation ι Φ s l := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
        rw [Nat.cast_pow, add_left_inj]
        generalize ((2 * m * h : ℕ) : ℝ) = g at hg ⊢
        field_simp
        push_cast
        ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (hΦ.sum_componentEntropy_le (h := h) hι hm) (by positivity : 0 ≤ 3 / η)
        linarith

theorem eventually_grid_geodesic_error_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ κ > 0, ∀ h : ℕ, 0 < h →
    ∀ {P : Type} (G : GeodesicValuation P) (ι : ExtendedGridPoint m → P) (Φ : EuclideanPlane → P),
      (∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) →
      (∀ a : EuclideanPlane, (∀ i, |a i| ≤ 2) → ∀ p, |G.d (Φ a) (ι p) - dist a (extendedGridEmbedding p)| ≤ κ) →
      ∑ s : ImportedHeightTransferSite (2 * m * h), ∑ l, G.d (G.interp (Φ (cellCenter s)) (ι (target
          (leadingCoefficientSpace s) l)) (1 / (2 * m * h : ℕ)))
          (Φ (edgeMidpoint (cellEdge s l))) ≤ ε * (2 * m * h : ℕ) ∧
        ∀ e : Compatibility (2 * m * h), G.d (Φ (edgeMidpoint (boundaryEdge e))) (ι (boundaryTarget (coarsenBoundary e))) ≤ ε := by
  have hlim : ∀ᶠ m : ℕ in atTop, (12 + 288 / ε) / (m : ℝ) ≤ ε / 2 :=
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (half_pos hε)
  filter_upwards [hlim, eventually_ge_atTop 2] with m hLimitBound hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast one_le_two.trans hm
  have hκ : (1 : ℝ) / m ^ 2 ≤ 1 / m := one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hm1 two_ne_zero)
  have hμ : (1 : ℝ) / m ≤ 1 := (div_le_one (by positivity)).2 hm1
  have hsplit : (12 + 288 / ε) / (m : ℝ) = 12 * (1 / m) + 288 / ε / m := by ring
  refine ⟨1 / m ^ 2, by positivity, fun h hh P G ι Φ hΦ hι => ⟨?_, fun e => ?_⟩⟩
  · refine (sum_cell_geodesic_error_le G hm hh (hκ.trans hμ) (by positivity : 0 < ε / 4) hΦ hι).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h₁ : 3 / (ε / 4) * (8 * m * (1 / m ^ 2 + 2 * (1 / m ^ 2))) = 288 / ε / (m : ℝ) := by field_simp; ring
    have h₂ : (2 : ℝ) / m = 2 * (1 / m) := by ring
    linarith
  · have h₁ : 0 ≤ 288 / ε / (m : ℝ) := by positivity
    have h₂ : (0 : ℝ) ≤ 1 / m := by positivity
    linarith [GridDistortion.ControlledApprox.dist_boundary_target_le (F := G.toTensorValuation) hι e]

end TensorWordExpansion

end AuxiliaryTheory
