/- Reading edition
Defines frames of derivations preserving a subalgebra with logarithmic duality to chosen
elements, and constructs such a frame localized away from a given prime ideal.
-/

import P.Hypersurfaces.L.LocalLogarithmicDerivationFrames
set_option autoImplicit false

noncomputable section

namespace ProjectiveVarieties2.LocalDerivationFrames
open Set
open SmoothHypersurfaces2.LogarithmicDerivationFrames hiding Frame2 compare_of_coordinate_dependence exists_ratio_chart_in_valuation_ring
variable {k E ι : Type} [Field k] [Field E] [Algebra k E] {p : ℕ} {A : Subalgebra k E}

def Frame2 (p : ℕ) (A : Subalgebra k E) (e σ : E) : Prop := ∃ (D : Fin p → Derivation k E E) (z : Fin p → E), (∀ b, (∀ a ∈ A, D b a ∈ A) ∧ D b e / e ∈ A) ∧
  ∀ b i, D b (z i) / z i = if b = i then σ else 0
theorem compare_of_coordinate_dependence [Finite ι] {γ : ι → E} (hA : A = Algebra.adjoin k (range γ)) (fr : ∀ D : Derivation k E E, (∀ l, D (γ l) = 0) → ∀ w, D w = 0) {τ z : Fin p → E}
    {δ : Fin p → Derivation k E E} (hδ : ∀ a b, δ a (τ b) = if a = b then 1 else 0) (q : PrimeSpectrum A) {n : Fin p → ℕ} {e : E} (e0 : e ≠ 0)
    (hz : ∀ i, z i ∈ hModLoc q ∧ z i ≠ 0) (sp : ∀ w ∈ hModLoc q, ∃ c : Fin p → E, (∀ i, c i ∈ hModLoc q) ∧ KaehlerDifferential.D k E w = ∑ i, c i • KaehlerDifferential.D k E (z i))
    (u₁ : (∏ i, z i ^ n i) / e ∈ hModLoc q) (hInvMem42 : e / ∏ i, z i ^ n i ∈ hModLoc q) : ∃ σ : A, σ ∉ q.asIdeal ∧ Frame2 p A e σ := by
  have hSpanAux : ∀ w ∈ hModLoc q, ∃ c : Fin p → E, (∀ i, c i ∈ hModLoc q) ∧ ∀ D : Derivation k E E, D w = ∑ i, c i * D (z i) := fun w m => (sp w m).imp fun c h => ⟨h.1, fun D => by
    simpa only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using congrArg D.liftKaehlerDifferential h.2⟩
  have hgZero2 : ∀ l, γ l ∈ hModLoc q := fun l => ⟨1, q.2.one_notMem, mul_mem (one_mem A) (hA.ge (Algebra.subset_adjoin ⟨l, rfl⟩))⟩
  obtain ⟨d, hd⟩ := exists_dual_derivations_of_separating (z := z) hδ fun D o => fr D fun l => let ⟨c, _, h⟩ := hSpanAux _ (hgZero2 l); by simp [h, o]
  have hCeilLe : ∀ i, ∀ w ∈ hModLoc q, z i * d i w ∈ hModLoc q := fun i w m => by
    obtain ⟨c, a, h⟩ := hSpanAux w m
    simpa [h, hd] using mul_mem (hz i).1 (a i)
  have hDist7 : ∀ i j, z i * d i (z j) / z j = if i = j then 1 else 0 := fun i j => by
    rcases eq_or_ne i j with rfl | o
    · simp [hd, (hz i).2]
    · simp [hd, o, o.symm]
  have size2 : ∀ i, z i * d i e / e ∈ hModLoc q := fun i => by
    let Q : Submonoid E :=
      { carrier := {w | w ≠ 0 ∧ z i * d i w / w ∈ hModLoc q}
        one_mem' := ⟨one_ne_zero, by simp⟩
        mul_mem' := fun {x y} a b => ⟨mul_ne_zero a.1 b.1, mem_of_eq_of_mem (by
          rw [(d i).leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ a.1 b.1]
          ring) (show _ ∈ (hModLoc q : Set E) from add_mem a.2 b.2)⟩ }
    have m : ∏ j, z j ^ n j ∈ Q := prod_mem fun j _ => pow_mem (show z j ∈ Q from ⟨(hz j).2, by
      rw [hDist7]
      split_ifs
      exacts [one_mem _, zero_mem _]⟩) _
    have t := mul_mem (show e / ∏ j, z j ^ n j ∈ Q from ⟨div_ne_zero e0 m.1, by
      rw [div_eq_mul_inv _ (e / _), inv_div]
      exact mul_mem (hCeilLe i _ hInvMem42) u₁⟩) m
    rw [div_mul_cancel₀ _ m.1] at t
    exact t.2
  obtain ⟨σ, s0, s⟩ := den q (y := fun l : Fin p × Option ι => l.2.elim (z l.1 * d l.1 e / e) fun j => z l.1 * d l.1 (γ j)) fun l => by
    rcases l with ⟨i, _ | j⟩
    exacts [size2 i, hCeilLe i _ (hgZero2 j)]
  refine ⟨σ, s0, fun i => (σ : E) • z i • d i, z, fun i => ⟨fun a m => ?_, mem_of_eq_of_mem (mul_div_assoc _ _ _) (show _ ∈ (A : Set E) from s (i, none))⟩, fun i j => ?_⟩
  · show ((σ : E) • z i • d i) a ∈ A
    generalize hD : (σ : E) • z i • d i = D
    have g : ∀ l, D (γ l) ∈ A := fun l => hD ▸ s (i, some l)
    induction hA.le m using Algebra.adjoin_induction with
    | mem _ t => exact t.choose_spec ▸ g _
    | algebraMap c => exact (D.map_algebraMap c).symm ▸ zero_mem A
    | add x y u v a b => exact (map_add D x y).symm ▸ add_mem (a (hA.ge u)) (b (hA.ge v))
    | mul x y u v a b => exact (D.leibniz x y).symm ▸ add_mem (mul_mem (hA.ge u) (b (hA.ge v))) (mul_mem (hA.ge v) (a (hA.ge u)))
  · refine (mul_div_assoc _ _ _).trans ?_
    show _ * (z i * d i (z j) / z j) = _
    rw [hDist7, mul_ite, mul_one, mul_zero]
end ProjectiveVarieties2.LocalDerivationFrames
