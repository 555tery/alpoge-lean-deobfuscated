/- Reading edition
Defines admissible flats as monotone, positively homogeneous valuations, discretizes them
with explicit tensor witnesses, derives approximation lower bounds and obtains minimal
flat data from a distinguished flat.
-/

module

public import P.Auxiliary.A.ApproximabilityAndSubstitutionBounds
import P.Auxiliary.F.FinitePlanarTensorRestrictionBounds

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

def admissibleFlats : Set Flat := {G | G.asympMonotoneAll ∧ G.PositivelyHomogeneous}

theorem exists_discretization_bound (F : Flat) (hF : F ∈ admissibleFlats) (L : List (LabeledTensor EuclideanPlane))
    (δ κ : ℝ) (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1)
    (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : CellSide → Λ) (π : EuclideanPlane →
        Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = referencePoint l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : LabeledTensor EuclideanPlane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logFormatSize ≤ N →
        (∀ G ∈ admissibleFlats, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          AsympRestricts GrowthClass.allFunctions (push e (oppositeSideDelta (Fin w))) (tensor2 (scale2 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (mkLabeled b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  let one : LabeledTensor EuclideanPlane := mkLabeled (fun _ : Unit → Unit => (1 : ℚ)) fun _ => 0
  have hOneTNeZero : one.T ≠ 0 := fun h => one_ne_zero (congrFun h fun _ => ())
  have hmem : ∀ i, (one :: L).get i = one ∨ (one :: L).get i ∈ L := fun i => List.mem_cons.1 (List.get_mem _ i)
  have hball : ∀ l, l = one ∨ l ∈ L → ∀ v, ‖l.y v‖ ≤ 1 := by
    rintro l (rfl | hl)
    exacts [fun _ => by simp [one], hL l hl]
  have : Subsingleton ((one :: L).get ⟨0, L.length.succ_pos⟩).V := inferInstanceAs (Subsingleton Unit)
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, hRhoPos5, hB, h⟩ := Liouville.exists_finite_planar_restriction_data F hF.1 hF.2 (one :: L).get
    (fun i => hball _ (hmem i)) (i₀ := ⟨0, L.length.succ_pos⟩) hOneTNeZero hδ hκ
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, B, he, hπ, hRhoPos5, hB, fun x N v hx h0 hy hN hn hWitness =>
    h x N v hx h0 hy hN hn fun G hG hG' hl => hWitness G ⟨hG, hG'⟩ fun l hl' => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_cons_of_mem one hl')
  exact hl i

theorem exists_approx_lower_bound (F : Flat) (hF : F ∈ admissibleFlats) (L : List (LabeledTensor EuclideanPlane)) (δ κ : ℝ)
    (hL : ∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) (hδ : 0 < δ) (hκ : 0 < κ) : ∃ C : ℝ, ∀ (x : LabeledTensor EuclideanPlane) (N v s H : ℝ),
      Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logFormatSize ≤ N →
      (∀ G ∈ admissibleFlats, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.Approximable x.T x.y s H (C * N) → v - κ * N ≤ s := by
  obtain ⟨Λ, _, _, pos, e, π, ϱ, B, he, hπ, hRhoPos5, hB, H1⟩ := exists_discretization_bound F hF L δ (κ / 3) hL hδ (by positivity)
  refine ⟨10 * B + 1, fun x N v s H hx h0 hy hN hn hWitness ha => ?_⟩
  obtain ⟨w, Y, _, b, hw, hb, hle, hY, hb', hw', hWitnessBound⟩ := H1 x N v hx h0 hy hN hn hWitness
  have hOneLeRho : (1 : ℝ) ≤ ϱ := by exact_mod_cast hRhoPos5
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have a1 := ha.move (N := N) (r := κ / 3) hn (pos ∘ π ∘ x.y) (by positivity) fun u => by
    rw [F.distEq]; exact hπ _ (hy u)
  have hε : 0 < min (κ / 3) 1 := by positivity
  have a2 := (TensorValuation.Approximable.push (π ∘ x.y) (y := pos) a1).scale2 (hx.push _) hRhoPos5 hε
  haveI : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  have hX : ∑ _p : Λ, Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) ≤ B * N := by
    have hCardXNeZero : ∀ u, (Fintype.card (x.X u) : ℝ) ≠ 0 := fun u => by
      obtain ⟨z, -⟩ := Function.ne_iff.1 h0
      exact_mod_cast (Fintype.card_pos_iff.2 ⟨z u⟩).ne'
    have h1 : Real.log (Fintype.card (Fin ϱ → ∀ u, x.X u)) = ϱ * x.logFormatSize := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_pi]
      push_cast
      rw [Real.log_pow, Real.log_prod fun u _ => hCardXNeZero u, LabeledTensor.logFormatSize]
    rw [sum_const, card_univ, nsmul_eq_mul, h1, ← mul_assoc, mul_comm _ (ϱ : ℝ)]
    exact mul_le_mul hB hn x.bound_self.nonneg2 hB0
  have hc : 10 * (B * N) ≤ ϱ * ((10 * B + 1) * N) - min (κ / 3) 1 := by
    have h1 : 0 ≤ (10 * B + 1) * N := by positivity
    nlinarith [min_le_right (κ / 3) 1]
  have := F.subst hF.1 pos e he hb hle hX hY hb' (by simpa using hw') hc a2
  rw [Fintype.card_fin] at this
  have h2 : min (κ / 3) 1 ≤ ϱ * (κ / 3 * N) := by
    have h3 : κ / 3 * 1 ≤ κ / 3 * N := by gcongr
    nlinarith [min_le_left (κ / 3) 1]
  refine le_of_mul_le_mul_left ?_ (zero_lt_one.trans_le hOneLeRho)
  linarith

theorem RealizableByFlat.minimalFlatData_nonempty (h : DistinguishedFlatExists) : Nonempty MinimalFlatLiouvilleData := by
  obtain ⟨F₀, hF₀⟩ := h
  obtain ⟨G₀, h1, -, h2⟩ := F₀.exists_homogeneous_flat_below
  have hK : IsClosed admissibleFlats := (isClosed_asymp_monotone _).inter isClosed_positively_homogeneous
  obtain ⟨F, hF, hFSpec⟩ := exists_minimal_flat hK ⟨G₀, h2 _ hF₀, h1⟩
  refine ⟨⟨admissibleFlats, hK, fun _ hG => hG.2, F, hF, hFSpec, fun L δ κ hL hδ hκ => ?_⟩⟩
  obtain ⟨C, hC⟩ := exists_approx_lower_bound F hF L δ (κ / 2) hL hδ (half_pos hκ)
  refine ⟨C, fun x N v s H S hx h0 hy hN hn hS hWitness ha => ?_⟩
  obtain ⟨A, hA, -, hE⟩ := LabeledTensor.supportLogLe.exists_restriction (T := x.T) (y := x.y) hn
  have := hC (mkLabeled (fun z : ∀ u, A u => x.T fun u => z u) x.y) N v _ _ (fun z =>
      hx _) (hE.1.upper_companion.ne_zero_of_ne_zero h0) hy hN
    (by simpa [LabeledTensor.logFormatSize] using hA) (fun G hG hl => (hWitness G hG hl).trans_eq (G.congr hE x.y))
    ((ha.to_approximable hx hS (half_pos hκ)).restrict2 A)
  nlinarith

end AuxiliaryTheory
