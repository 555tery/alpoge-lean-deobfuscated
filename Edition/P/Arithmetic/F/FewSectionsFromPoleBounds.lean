/- Reading edition
Combines a uniform pole bound, the pole-bounded space dimension estimate, and the function
field degree bound with iterate growth inequalities to prove the few-sections bound.
-/

import P.Arithmetic.H.HeightReductionStatements

noncomputable section

namespace ArithmeticCore.Brody2

open MvPolynomial NumberField Module Height V V.Vojta HeightTransfer2 Hyperbolic2 MilnorWood2.Cone MilnorWood2.CombinedExplicitBoundsForm

namespace FewSectionsProof

def toGraphSizeBound {M : ℕ} (X : ImportedHeightTransferSite M) : MilnorWood2.Cone.DifferentialField X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := X.dual
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem basis_card_le_add_one {M : ℕ} (X : ImportedHeightTransferSite M) : X.n ≤ M + 1 := by
  have h : Function.Injective (X.x ∘ X.T) := X.basis.1.injective
  simpa using Fintype.card_le_of_injective _ h.of_comp

theorem le_of_is_growth_function {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem le_growth_iterate {G : ℕ → ℕ} (hG : Good G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_of_is_growth_function hG _)

theorem pow_two_mul_add_two_le_iterate {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : G g ^ (2 * g + 2) ≤ G^[99] g := by
  have h0 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h1 : 2 * g ≤ G g := by
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h2 : G g ^ (2 * g + 2) ≤ (G g + 2) ^ (G g + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : G^[2] g ≤ G^[99] g := by
    rw [show 99 = 2 + 97 from rfl, Function.iterate_add_apply]
    exact (hG.1.iterate 2) (le_growth_iterate hG 97 g)
  calc G g ^ (2 * g + 2) ≤ (G g + 2) ^ (G g + 2) := h2
    _ ≤ G (G g) := hG.2 _
    _ = G^[2] g := rfl
    _ ≤ G^[99] g := h3

end FewSectionsProof

theorem FewSectionsProof : FewSectionsReduction := by
  intro hP hD G G' hL hC g M r B e X hData6 hS hB
  obtain ⟨c, hc, hcs⟩ := hC g M r B e X hData6 hS hB
  obtain ⟨a, ha⟩ := hP X.n (FewSectionsProof.toGraphSizeBound X)
  refine ⟨a, fun m i t f hf hSection => ?_⟩
  have hG := hL.1
  have hN1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g)
  have hd : c ^ (m + i) ≠ 0 := pow_ne_zero _ hc
  have hli : LinearIndependent ℚ (fun l => c ^ (m + i) * f l) :=
    hf.map' (LinearMap.mulLeft ℚ (c ^ (m + i)))
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hd))
  have h1 := ha (G g * (m + i)) t (fun l => c ^ (m + i) * f l) hli
    (fun l => hcs m i (f l) (hSection l))
  have h2 := hD g M X hS
  have hM : M + 1 ≤ g + 1 := by have := hData6.1; omega
  have hn : X.n ≤ g + 1 := (FewSectionsProof.basis_card_le_add_one X).trans hM
  have hgEq2 : g ≤ G g := FewSectionsProof.le_of_is_growth_function hG g
  have h3 : G g * (m + i) + a ≤ G g * (m + i + a) := by nlinarith
  have h4 : g ^ (M + 1) ≤ G g ^ (g + 1) :=
    (Nat.pow_le_pow_left hgEq2 _).trans (Nat.pow_le_pow_right hN1 hM)
  have h5 : G g ^ X.n ≤ G g ^ (g + 1) := Nat.pow_le_pow_right hN1 hn
  have h6 : G g ^ (g + 1) * G g ^ (g + 1) ≤ G' g := by
    rw [← pow_add, show g + 1 + (g + 1) = 2 * g + 2 by ring]
    exact (FewSectionsProof.pow_two_mul_add_two_le_iterate hG g).trans (hL.2 g)
  calc t ≤ _ := h1
    _ ≤ g ^ (M + 1) * (G g * (m + i + a)) ^ X.n :=
        Nat.mul_le_mul h2 (Nat.pow_le_pow_left h3 _)
    _ = g ^ (M + 1) * G g ^ X.n * (m + i + a) ^ X.n := by rw [mul_pow, mul_assoc]
    _ ≤ G g ^ (g + 1) * G g ^ (g + 1) * (m + i + a) ^ X.n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 h5)
    _ ≤ G' g * (m + i + a) ^ X.n := Nat.mul_le_mul_right _ h6

end ArithmeticCore.Brody2
