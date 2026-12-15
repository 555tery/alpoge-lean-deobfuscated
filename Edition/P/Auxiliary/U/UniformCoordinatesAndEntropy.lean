/- Reading edition
Establishes entropy and probability bounds for finite random variables and constructs
approximately matching coordinates with uniform residues and prescribed independence
properties.
-/

module

public import P.Auxiliary.M.ModularSumTripleFiltrationEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates
open PrimeCoordinates

section Uniform2
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem nondegenerate_comp_equiv {E : SampleDomain → Γ} (h : Uniform2 E) (e : Γ ≃ Δ) : Uniform2 fun ω =>
    e (E ω) := h.comp (uniform_fibers_equiv e)
theorem nondegenerate_unit {E : SampleDomain → Γ} (h : Uniform2 E) : Uniform2 fun ω (_ : Unit) => E ω :=
  nondegenerate_comp_equiv h (Equiv.funUnique Unit Γ).symm
theorem nondegenerate_fin_two_iff_pair {E : Fin 2 → SampleDomain → Γ} : (Uniform2 fun ω α => E α ω) ↔ Uniform2 (pair2 (E 0) (E 1)) := by
  refine ⟨fun h => nondegenerate_comp_equiv h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert nondegenerate_comp_equiv h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
theorem nondegenerate_pair_add_left [AddCommGroup Γ] {A B : SampleDomain → Γ} (h : Uniform2 (pair2 A B)) :
    Uniform2 (pair2 (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨h₁, h₂⟩ := hi.shearMatrix hA fun b => Equiv.addRight b
  exact nondegenerate_pair_iff.2 ⟨h₁, hB, h₂⟩
theorem prob_mem_le_card_ratio {E : SampleDomain → Γ} (h : Uniform2 E) (A : Finset Γ) :
    prob (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, pairConsistencyIndicator.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [prob, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
theorem entropy_le_log_card2 [AddCommGroup Γ] {Z : SampleDomain → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨E, hE, hi⟩ := exists_nondegenerate_indep Γ h
  have hS : Uniform2 fun ω => E ω + Z ω := (hi.shearMatrix hE fun z => Equiv.addRight z).1
  have h₁ : H (pair2 E Z) ≤ H (pair2 E fun ω => E ω + Z ω) := entropy_le_of_measurable (hE.1.pair2 hS.1) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_left_cancel (e₂.trans (congrArg (· + Z ω') e₁.symm)))
  have h₂ := joint_entropy_le_add hE.1 hS.1
  rw [hi.H, hE.H] at h₁
  rw [hE.H, hS.H] at h₂
  linarith
end Uniform2

theorem prob_nonneg (A : SampleDomain → Prop) : 0 ≤ prob A := measureReal_nonneg
theorem prob_mono {A A' : SampleDomain → Prop} (h : ∀ ω, A ω → A' ω) : prob A ≤ prob A' := measureReal_mono h

theorem entropy_sub_mod_le_log_two {S : SampleDomain → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have hLocMod : Loc fun ω => S ω % q := h.comp (· % q)
  have loc_comp_binary : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (pair2 (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    entropy_le_of_measurable (hLocMod.pair2 loc_comp_binary) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := joint_entropy_le_add hLocMod loc_comp_binary
  have h₃ := entropy_le_log_card2 loc_comp_binary
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith

theorem bin_entropy_add_mul_mono {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))

theorem raw_coord_lt {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : SampleDomain) : natCoordinate q l ω < q :=
  (ω (digitIndex q l)).2.trans_eq (Nat.sub_add_cancel hq)
def zmodFinEquiv (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def finCoord {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : SampleDomain) : Fin q := ⟨natCoordinate q l ω, raw_coord_lt hq l ω⟩
theorem nondegenerate_pair_fin_coord {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : Uniform2 (pair2 (finCoord hq l₁) (finCoord hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, zmodFinEquiv q (coord2 q l ω) = finCoord hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (raw_coord_lt hq l ω))
  have := nondegenerate_comp_equiv (nondegenerate_fin_two_iff_pair.1 (nondegenerate_coord_family hq ⟨_,
      inj⟩)) ((zmodFinEquiv q).prodCongr (zmodFinEquiv q))
  simpa [he] using this

def partialSwapEquiv {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem exists_glb_finite_approx {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : SampleDomain →
    Γ} {X : SampleDomain → Fin q}
    {Z : SampleDomain → Δ} (hu : Uniform2 (pair2 X Z)) (hi : Indep E (pair2 X Z)) :
    ∃ Y : SampleDomain → Fin M, Uniform2 (pair2 Y Z) ∧ Indep E (pair2 Y Z) ∧ prob (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, hUAux⟩ := exists_nondegenerate_indep (Fin M) (hi.1.pair2 hu.1)
  have h₁ : Uniform2 (pair2 U (pair2 X Z)) :=
    nondegenerate_pair_iff.2 ⟨hU, hu, hUAux.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (partialSwapEquiv h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (partialSwapEquiv h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (nondegenerate_pair_iff (E' := fun ω => (partialSwapEquiv h (X ω, U ω)).2).1 (nondegenerate_comp_equiv h₁ e)).1
  · refine (hUAux.box_assoc2 hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [pair2, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (nondegenerate_pair_iff.1 hu).1
    refine (prob_mono fun ω hω => ?_).trans ((prob_mem_le_card_ratio hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [partialSwapEquiv, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn

theorem exists_nearby_uniform_residue {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN :
    N ≤ q) {E : SampleDomain → Γ}
    (hi : Indep E (pair2 (natCoordinate q l₁) (natCoordinate q l₂))) : ∃ Y : SampleDomain → ℕ, (∀ ω, Y ω < q) ∧
        Uniform2 (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (pair2 (fun ω => Y ω / N) (natCoordinate q l₂)) ∧ Indep E (pair2 Y (natCoordinate q l₂)) ∧
      prob (fun ω => natCoordinate q l₁ ω ≠ Y ω) ≤ N / q := by
  have hNPos := NeZero.pos N
  obtain ⟨Y, hu, hY, hYApprox⟩ := exists_glb_finite_approx (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN hNPos) hNPos)
    (Nat.div_mul_le_self q N) (nondegenerate_pair_fin_coord hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [pair2, Prod.mk.injEq, finCoord, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((zmodFinEquiv N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (zmodFinEquiv N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (nondegenerate_pair_iff (E := fun ω => (zmodFinEquiv N).symm (Y ω).modNat)
    (E' := pair2 (fun ω => (Y ω).divNat) (finCoord hq l₂))).1 (nondegenerate_comp_equiv hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, hYApprox.trans ?_⟩
  · simpa only [pair2, Prod.mk.injEq, finCoord, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [pair2, Prod.mk.injEq, finCoord, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) hNPos
    omega

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates
