/- Reading edition
Shows that the specified self-dual lattice contains the scaled standard lattice and is the
image of the standard lattice under a rational symplectic equivalence.
-/

import P.AdditionalResults.S.SymplecticFramesInSelfDualLattices
import P.AdditionalResults.T.ThetaModelsAndStableSelfDualLattices

open Module Matrix Transcendence.K Torsion5 Jacobian2
open AbelianVarietyArithmetic hiding AlgNumbers
open AlgebraicNumberField (AlgNumbers)
open scoped InnerProductSpace
noncomputable section
namespace diagonalEqualizer

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : ComplexSubfield} [NumberField M] {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers}

theorem StableSelfDualLattice.low {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)} {l : ℕ} {L : AddSubgroup (RatCharSpace n)}
    (h : StableSelfDualLattice Φ l L) {a : RatCharSpace n} (ha : a ∈ intLattice n) : l • a ∈ L := (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := ratSymp_integral_of_mem_lattice ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change ratSympForm n _ _ = ratSympForm n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem StableSelfDualLattice.exists_standard_lattice_form {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)} {l : ℕ} {L : AddSubgroup (RatCharSpace n)}
    (h : StableSelfDualLattice Φ l L) : ∃ T : RatCharSpace n ≃ₗ[ℚ] RatCharSpace n,
      (∀ a b, hyPolar (T a) (T b) = hyPolar a b) ∧ ∀ a, T a ∈ L ↔ a ∈ intLattice n := by
  have hl := h.ne
  have relativeMass : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ intLattice n, l • a ∈ L := fun _ => h.low
  obtain ⟨κ, _, _, u, v, G, hG⟩ := exists_frame_with_zero_remainder (β := ratSympForm n) (Λ := L) ratSympForm_skew (fun x hx =>
    eq_zero_of_ratSymp_basis_zero (ratCharBasis n) fun i => by
      have := hx _ (m _ (ratCharBasis_mem_intLattice i))
      rw [map_nsmul, ratSympForm_skew] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (ratCharBasis n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ relativeMass, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (ratCharBasis_mem_intLattice i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.indicator2 ratSympForm_skew) sp
  have c := Fintype.card_congr ((ratCharBasis n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (ratCharBasis n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (ratCharBasis n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (ratCharBasis n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (ratSympForm n).comp T T = ratSympForm n := LinearMap.BilinForm.ext_basis (ratCharBasis n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.uIsotropic]
      simp [ratSympForm, ratCharBasis, hyPolar]
    · rw [t1, t2, G.pairingDelta]
      simp [ratSympForm, ratCharBasis, hyPolar, Pi.single_apply, eq_comm]
    · rw [t2, t1, ratSympForm_skew, G.pairingDelta]
      simp [ratSympForm, ratCharBasis, hyPolar, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.vIsotropic]
      simp [ratSympForm, ratCharBasis, hyPolar])
  replace k : ∀ a b, hyPolar (T a) (T b) = hyPolar a b := fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => mem_intLattice_iff_integral_repr.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [ratCharBasis_repr, Sum.elim_inl, ← (ratSymp_basis_coordinates a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (ratSymp_basis_coordinates a i).2] at hz
      exact ⟨-z, by rw [ratCharBasis_repr, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (ratCharBasis n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := mem_intLattice_iff_integral_repr.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end diagonalEqualizer

end
