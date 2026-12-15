/- Reading edition
Shows a derivation killing a transcendence basis vanishes in characteristic zero, and
assuming an imported frame result builds a derivation basis dual to a finite transcendence
basis.
-/

import P.Arithmetic.H.HeightBoundReductionChain

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.RegularIntegrality

theorem derivation_eq_zero_of_zero_on_basis2 {L : Type} [Field L] [CharZero L] {ι : Type}
    {τ : ι → L} (hτ : IsTranscendenceBasis ℚ τ) (D : Derivation ℚ L L) (hD : ∀ i, D (τ i) = 0) :
    D = 0 := by
  let K : IntermediateField ℚ L :=
    { carrier := {y | D y = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a * b) = 0
        simp [Derivation.leibniz, ha, hb]
      one_mem' := D.map_one_eq_zero
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        change D (a + b) = 0
        simp [ha, hb]
      zero_mem' := D.map_zero
      algebraMap_mem' := fun q => D.map_algebraMap q
      inv_mem' := fun a (ha : D a = 0) => by
        change D a⁻¹ = 0
        simp [Derivation.leibniz_inv, ha] }
  have hK : IntermediateField.adjoin ℚ (Set.range τ) ≤ K :=
    IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr hD)
  set F := IntermediateField.adjoin ℚ (Set.range τ)
  have : Algebra.IsAlgebraic F L := hτ.isAlgebraic_field
  have : Algebra.IsSeparable F L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let D' : Derivation F L L := Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c x => by
        change D ((c : L) * x) = (c : L) * D x
        rw [Derivation.leibniz, show D (c : L) = 0 from hK c.2]
        simp }
    (fun a b => D.leibniz a b)
  ext y
  have h := D'.map_aeval (minpoly F y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul, eq_comm, mul_eq_zero] at h
  exact h.resolve_left
    ((Algebra.IsSeparable.isSeparable F y).aeval_derivative_ne_zero (minpoly.aeval F y))

theorem exists_dual_derivation_basis3 (hFrame28 : ExistsMaximalLogJacobian) {L : Type} [Field L] [CharZero L] {p : ℕ} (τ : Fin p → L)
    (hτ : IsTranscendenceBasis ℚ τ) :
    ∃ b : Module.Basis (Fin p) L (Derivation ℚ L L), ∀ a i, b a (τ i) = if a = i then 1 else 0 := by
  classical
  let τ' : Fin p → (⊤ : IntermediateField ℚ L) := fun i => ⟨τ i, trivial⟩
  have hτ' : IsTranscendenceBasis ℚ τ' := by
    rw [← IntermediateField.topEquiv.isTranscendenceBasis_iff]
    exact hτ
  obtain ⟨-, D, -, hD, -⟩ := hFrame28 ℚ L ⊤ ⊤ p τ' ∅ (fun _ => ValuationSubring.mem_top _) hτ'
  have hD' : ∀ a i, D a (τ i) = if a = i then 1 else 0 := hD
  have hli : LinearIndependent L D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrArg (fun δ : Derivation ℚ L L => δ (τ i)) hc
    simpa [hD'] using this
  have homogeneous_eq_span_variable_pow : ⊤ ≤ Submodule.span L (Set.range D) := by
    intro δ _
    have h0 := derivation_eq_zero_of_zero_on_basis2 hτ (δ - ∑ a, δ (τ a) • D a)
      (fun i => by simp [hD'])
    rw [sub_eq_zero.mp h0]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  exact ⟨Module.Basis.mk hli homogeneous_eq_span_variable_pow, fun a i => by simp [hD']⟩

end ArithmeticCore.ImportedLogarithmicSpecialAck.RegularIntegrality
