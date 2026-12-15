/- Reading edition
Embeds bounded labels into an explicit finite box, computes and bounds its cardinality,
and compares that bound with iterates of a growth function to obtain an unsigned count.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements

@[expose] public section

namespace ArithmeticCore.V.Vojta.TransferCertificate
open ArithmeticCore.V.AuxiliaryTower
open Fintype (card)

namespace BoundedLabelCountOfLift

def labelOfTuple2 {Φ B : Type} {s : ℕ} (x : B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ) : FrameExponentData Φ B s :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩

def labelBox (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) : Finset (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(g : ℤ)) g) ×ˢ
    Finset.range (g + 1) ×ˢ Finset.range (g + 1)

theorem bounded_labels_subset_box_image (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) :
    {κ : FrameExponentData Φ B s | labelBoundedBy g κ} ⊆ labelOfTuple2 '' (labelBox Φ B s g : Set (B × Φ × Bool × (Fin s →
        ℤ) × ℕ × ℕ)) := by
  intro κ hκ
  obtain ⟨he, hN⟩ := hκ
  refine ⟨(κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N), ?_, rfl⟩
  simp only [labelBox, Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, Finset.coe_range,
    Set.mem_Iio, Fintype.coe_piFinset, Set.mem_pi, Finset.coe_Icc, Set.mem_Icc, true_and]
  refine ⟨fun i _ => ?_, by omega, by omega⟩
  have := he i
  omega

theorem card_labelBox (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) :
    (labelBox Φ B s g).card = card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1))))) := by
  have hI : (Finset.Icc (-(g : ℤ)) g).card = 2 * g + 1 := by
    rw [Int.card_Icc]; omega
  simp [labelBox, Finset.card_product, Fintype.card_piFinset, hI]

theorem card_label_box_le (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) (h : s + card Φ + card B ≤ g) :
    (labelBox Φ B s g).card ≤ (g + 2) ^ (2 * g + 5) := by
  rw [card_labelBox]
  have h1 : 2 * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : (2 * g + 1) ^ s ≤ (g + 2) ^ (2 * g) := by
    calc (2 * g + 1) ^ s ≤ ((g + 2) ^ 2) ^ s := Nat.pow_le_pow_left h1 s
      _ = (g + 2) ^ (2 * s) := by rw [← pow_mul, mul_comm]
      _ ≤ (g + 2) ^ (2 * g) := Nat.pow_le_pow_right (by omega) (by omega)
  calc card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1)))))
      ≤ (g + 2) * ((g + 2) * ((g + 2) * ((g + 2) ^ (2 * g) * ((g + 2) * (g + 2))))) := by
        gcongr <;> omega
    _ = (g + 2) ^ (2 * g + 5) := by ring

theorem self_le_apply8 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem box_card_le_growth_twice {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : (g + 2) ^ (2 * g + 5) ≤ G (G g) := by
  have hc : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h1 : 2 * g + 5 ≤ G g + 2 := by nlinarith
  have h2 : g + 2 ≤ G g + 2 := by nlinarith
  calc (g + 2) ^ (2 * g + 5) ≤ (g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) h1
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h2 _
    _ ≤ G (G g) := hG.2 (G g)

theorem self_le_iterate5 {G : ℕ → ℕ} (hG : Good G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (self_le_apply8 hG _)

theorem growth_twice_le_iterate_99_2 {G : ℕ → ℕ} (hG : Good G) (g : ℕ) : G (G g) ≤ G^[99] g := by
  have h : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
  rw [h]
  exact self_le_iterate5 hG 97 _

end BoundedLabelCountOfLift

open BoundedLabelCountOfLift in
theorem unsigned_count_step_holds : BoundedLabelCountOfLift := by
  intro G G' hL Φ B _ _ s g h
  have hsub := bounded_labels_subset_box_image Φ B s g
  have hfin := (labelBox Φ B s g).finite_toSet.image labelOfTuple2
  refine ⟨hfin.subset hsub, ?_⟩
  calc {κ : FrameExponentData Φ B s | labelBoundedBy g κ}.ncard
      ≤ (labelOfTuple2 '' (labelBox Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ))).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (labelBox Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ)).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = (labelBox Φ B s g).card := Set.ncard_coe_finset _
    _ ≤ (g + 2) ^ (2 * g + 5) := card_label_box_le Φ B s g h
    _ ≤ G (G g) := box_card_le_growth_twice hL.1 g
    _ ≤ G^[99] g := growth_twice_le_iterate_99_2 hL.1 g
    _ ≤ G' g := hL.2 g

end ArithmeticCore.V.Vojta.TransferCertificate
