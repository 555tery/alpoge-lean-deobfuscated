/- Reading edition
Constructs finite nonempty powers of closed measured lattices by flattening submodules and
verifies shift compatibility, truncation limits and decay of tails.
-/

import P.NumberFields.N.NormalizedPowersOfMeasuredLatticesPart3

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory SubmoduleModel

section Closed
variable (T : Closed2) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem Closed2.comap_equiv_mem {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.comap2 (selectionMatrix ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.map_eq_comap_of_inverse (selection_symm_mul_selection e) (by simpa using selection_symm_mul_selection e.symm)]
  exact T.mapMem _ X hX

def powerSublattice (ι : Type) [Fintype ι] : Sublattice ((T.toSubmoduleModel.power2 n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def powerShift (t : ℝ) {ι : Type} [Fintype ι] (A : (T.toSubmoduleModel.power2 n).Sub ι) : (T.toSubmoduleModel.power2 n).Sub ι :=
  flat.symm (T.scale2 t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem mem_powerSublattice_iff {A : (T.toSubmoduleModel.power2 n).Sub ι} : A ∈ powerSublattice T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem flat_powerShift (t : ℝ) (A : (T.toSubmoduleModel.power2 n).Sub ι) : flat (powerShift T n t A) = T.scale2 t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flat_powerShift_origin (t : ℝ) (ι : Type) [Fintype ι] :
    flat (powerShift T n t ((powerBase n T.o).pow ι)) = T.scale2 t (T.o.pow (ι × n)) := by
  rw [flat_powerShift, flat_power_lattice_base]

omit [DecidableEq n] [Nonempty n] in
theorem base_sublattice_le_powerSublattice (ι : Type) [Fintype ι] : powerSublattice2 T.toMeasuredLattice n ι ≤ powerSublattice T n ι :=
  fun _ hA => T.closure3 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem bot_mem_powerSublattice (ι : Type) [Fintype ι] : ⊥ ∈ powerSublattice T n ι := by
  rw [mem_powerSublattice_iff, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem map_mem_powerSublattice (t : Matrix κ ι ℤ) (A : (T.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice T n ι) :
    A.map t ∈ powerSublattice T n κ := by
  rw [mem_powerSublattice_iff, flat_map]
  exact T.mapMem _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem inf_comap_mem_powerSublattice (t : Matrix κ ι ℤ) (A : (T.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice T n ι)
    (B : (T.toSubmoduleModel.power2 n).Sub κ) (hB : B ∈ powerSublattice T n κ) : A ⊓ B.comap2 t ∈ powerSublattice T n ι := by
  rw [mem_powerSublattice_iff, OrderIso.map_inf, flat_comap]
  exact T.inf_comap _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem sum_mem_powerSublattice (A : (T.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice T n ι) (B :
    (T.toSubmoduleModel.power2 n).Sub κ)
    (hB : B ∈ powerSublattice T n κ) : A.blockSum B ∈ powerSublattice T n (ι ⊕ κ) := by
  rw [mem_powerSublattice_iff, flat_blockSum]
  exact Closed2.comap_equiv_mem T _ (T.sumMem _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_mem (t : ℝ) (A : (T.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice T n ι) :
    powerShift T n t A ∈ powerSublattice T n ι := by
  rw [mem_powerSublattice_iff, flat_powerShift]
  exact T.tensorPow_mem t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_eq_base_neg_shift (t : ℝ) (A : powerSublattice2 T.toMeasuredLattice n ι) :
    powerShift T n t A.1 = (powerShift2 T.toMeasuredLattice n (-t) ι A).1 := flat.injective <| by
  rw [flat_powerShift, flat_powerShift2]
  exact T.tensorPowEqShift t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_le_self (t : ℝ) (ht : 0 ≤ t) (A : (T.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice T n ι) :
    powerShift T n t A ≤ A := by
  rw [← flat.le_iff_le, flat_powerShift]
  exact T.pow_le_pow_of_le t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_sup_shifted_origin (t φ : ℝ) (A : (T.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice T n ι) :
    powerShift T n t A ⊔ powerShift T n φ ((powerBase n T.o).pow ι) =
      powerShift T n t (A ⊔ powerShift T n (φ - t) ((powerBase n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, flat_powerShift, flat_powerShift_origin, flat_powerShift, OrderIso.map_sup, flat_powerShift_origin]
  exact T.tensorPow_limit_sup_shiftedBase t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem sup_shifted_origin_mem_base (φ : ℝ) (A : (T.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice T n ι) :
    A ⊔ powerShift T n φ ((powerBase n T.o).pow ι) ∈ powerSublattice2 T.toMeasuredLattice n ι := by
  rw [mem_powerSublattice_iff2, OrderIso.map_sup, flat_powerShift_origin]
  exact T.supShiftedOriginMem φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem power_rel_eq_iSup_truncations (A : (T.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice T n ι)
    (B : (T.toSubmoduleModel.power2 n).Sub ι)
    (hB : B ∈ powerSublattice T n ι) : powerRel T.toStrictMeasuredSystem n A B = ⨆ φ : ℕ, powerRel T.toStrictMeasuredSystem n
      (A ⊔ B ⊔ powerShift T n φ ((powerBase n T.o).pow ι)) (B ⊔ powerShift T n φ ((powerBase n T.o).pow ι)) := by
  simp only [powerRel, OrderIso.map_sup, flat_powerShift_origin]
  rw [← ENNReal.iSup_div, T.rel_span_sup_level_pow _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem exists_power_truncation_limit (A : ℕ → (T.toSubmoduleModel.power2 n).Sub ι) (hA : ∀ k,
    A k ∈ powerSublattice2 T.toMeasuredLattice n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ powerShift T n k ((powerBase n T.o).pow ι)) :
    ∃ B ∈ powerSublattice T n ι, ∀ k : ℕ, B ⊔ powerShift T n k ((powerBase n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flat_powerShift_origin]
  refine ⟨flat.symm B, by rw [mem_powerSublattice_iff, OrderIso.apply_symm_apply]; exact hB, fun k => flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, flat_powerShift_origin]
  exact hk k

omit [DecidableEq n] in
theorem power_tails_tendsto_zero (A : (T.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice2 T.toMeasuredLattice n ι) :
    Tendsto (fun φ : ℝ => powerRel T.toStrictMeasuredSystem n A (powerShift T n (-φ) ((powerBase n T.o).pow ι)) +
      powerRel T.toStrictMeasuredSystem n (powerShift T n φ ((powerBase n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [powerRel, flat_powerShift_origin, ← ENNReal.add_div]
  exact (tendsto_div_card_zero_iff (n := n)).2 (T.tails _ hA)

def Closed2.power2 : Closed2 where
  toMeasuredLattice := MeasuredLattice.power2 T.toMeasuredLattice n
  C := powerSublattice T n
  closure3 := base_sublattice_le_powerSublattice T n
  bot_mem' := bot_mem_powerSublattice T n
  mapMem := fun {_ _} [_] [_] t A hA => map_mem_powerSublattice T n t A hA
  inf_comap := fun {_ _} [_] [_] t A hA B hB => inf_comap_mem_powerSublattice T n t A hA B hB
  sumMem := fun {_ _} [_] [_] A hA B hB => sum_mem_powerSublattice T n A hA B hB
  scale2 := powerShift T n
  tensorPow_mem := fun t {_} [_] A hA => powerShift_mem T n t A hA
  tensorPowEqShift := fun t {_} [_] A => powerShift_eq_base_neg_shift T n t A
  pow_le_pow_of_le := fun t ht {_} [_] A hA => powerShift_le_self T n t ht A hA
  tensorPow_limit_sup_shiftedBase := fun t φ {_} [_] A hA => powerShift_sup_shifted_origin T n t φ A hA
  supShiftedOriginMem := fun φ {_} [_] A hA => sup_shifted_origin_mem_base T n φ A hA
  rel_span_sup_level_pow := fun {_} [_] A hA B hB => power_rel_eq_iSup_truncations T n A hA B hB
  limit := fun {_} [_] A hA h => exists_power_truncation_limit T n A hA h
  tails := fun {_} [_] A hA => power_tails_tendsto_zero T n A hA

def Closed2.powerEquiv : TensorIdentityEquivalence T (Closed2.power2 T n) n where
  e _ _ := flat
  map t S := by rw [matrixTensorIdentity_eq_powerMatrix]; exact flat_map t S
  comap t S := by rw [matrixTensorIdentity_eq_powerMatrix]; exact flat_comap t S
  rel S S' := card_mul_div_card _
  o ι _ := flat_power_lattice_base ι
  mem _ := Iff.rfl
  scale2 t _ _ S := flat_powerShift T n t S
end Closed

theorem exists_closed_power : ClosedSystemPowerExistence := fun T n _ _ _ => ⟨Closed2.power2 T n, ⟨Closed2.powerEquiv T n⟩⟩

end ArithmeticCore.NumberFields
