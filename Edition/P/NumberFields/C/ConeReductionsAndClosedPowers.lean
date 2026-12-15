/- Reading edition
Chooses compatible reductions for cone inputs, transports closed structures to finite
powers and establishes local identities for multiplication by algebraic integers.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData
import P.NumberFields.S.ScalarRestrictionAndFrobeniusBaseChange
import P.NumberFields.N.NormalizedPowersOfMeasuredLattices
import P.NumberFields.A.AlgebraicIntegerPrimePowerSplitting
import P.NumberFields.I.IntegralScalarDefectsAndLogNormPart3

namespace ArithmeticCore.NumberFields
open AuxiliaryTheory

theorem exists_compatible_reduction (A : ArithmeticModel) (P : Nat.Primes) :
    ∃ r : FrobeniusPointReduction A.toEquivariantModel (A.placeEmbedding P) (algClosureZMod P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (algClosureZMod P)) (S : A.M.Sub ι),
      FiniteRankModel.size2 (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) =
          FiniteRankModel.size2 (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := exists_frobenius_base_change (K' := algClosureZMod P)
      (restrictFrobeniusPointReduction (ZMod P) (frobeniusPointReductionAtPrime A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def chosenReduction (A : ArithmeticModel) (P : Nat.Primes) :
    FrobeniusPointReduction A.toEquivariantModel (A.placeEmbedding P) (algClosureZMod P) :=
  (exists_compatible_reduction A P).choose

noncomputable def _root_.AuxiliaryTheory.ArithmeticModel.withChosenReductions (A : ArithmeticModel) : ArithmeticModel :=
  { A with
    res := fun P => (chosenReduction A P).res
    red := fun P => (chosenReduction A P).red
    dim_red := fun P => (chosenReduction A P).dim_red
    redStep := fun P => (chosenReduction A P).redStep
    map_renaming_eq_action := fun P => (chosenReduction A P).map_renaming_eq_action
    red_add := fun P => (chosenReduction A P).red_add
    red_shift_bounds := fun P => (chosenReduction A P).red_shift_bounds }

theorem chosen_reductions_compatible (A : ArithmeticModel) : FrobeniusInvariantImageDimension A.withChosenReductions :=
  fun P _ _ _ _ t S => (exists_compatible_reduction A P).choose_spec t S

def _root_.AuxiliaryTheory.DegreeTheory.withChosenReductions {A : ArithmeticModel} (d : DegreeTheory A) : DegreeTheory A.withChosenReductions :=
  { d with }

theorem exists_compatible_cone_input : FrobeniusInvariantConeExistence :=
  fun ⟨A⟩ => ⟨A.withChosenReductions, chosen_reductions_compatible A⟩

end ArithmeticCore.NumberFields

section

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
theorem flat_powerShift (t : ℝ) (A : (T.toSubmoduleModel.power2 n).Sub ι) : flat (powerShift T n t A) =
    T.scale2 t (flat A) :=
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
theorem sum_mem_powerSublattice (A : (T.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice T n ι)
    (B : (T.toSubmoduleModel.power2 n).Sub κ)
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
  rw [OrderIso.map_sup, flat_powerShift, flat_powerShift_origin, flat_powerShift, OrderIso.map_sup,
      flat_powerShift_origin]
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
      (A ⊔ B ⊔ powerShift T n φ ((powerBase n T.o).pow ι))
          (B ⊔ powerShift T n φ ((powerBase n T.o).pow ι)) := by
  simp only [powerRel, OrderIso.map_sup, flat_powerShift_origin]
  rw [← ENNReal.iSup_div, T.rel_span_sup_level_pow _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem exists_power_truncation_limit (A : ℕ → (T.toSubmoduleModel.power2 n).Sub ι) (hA : ∀ k, A k ∈ powerSublattice2 T.toMeasuredLattice n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ powerShift T n k ((powerBase n T.o).pow ι)) :
    ∃ B ∈ powerSublattice T n ι, ∀ k : ℕ, B ⊔ powerShift T n k ((powerBase n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, flat_powerShift_origin]
  refine ⟨flat.symm B, by rw [mem_powerSublattice_iff, OrderIso.apply_symm_apply]; exact hB, fun k =>
      flat.injective ?_⟩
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

end

end

section

open AuxiliaryTheory
open scoped ENNReal

namespace ArithmeticCore.NumberFields

private theorem block_reindex_eq_prod_reindex {ι κ : Type} (n : Type) [DecidableEq n] (f : κ → ι) :
    matrixTensorIdentity n (selectionMatrix ℤ f) = selectionMatrix ℤ (Prod.map f id : κ × n → ι × n) := by
  classical
  ext k i
  obtain ⟨k, j⟩ := k
  obtain ⟨i, j'⟩ := i
  by_cases hj : j = j' <;> by_cases hi : i =
      f k <;> simp [matrixTensorIdentity, selectionMatrix, Prod.ext_iff, hj, hi, eq_comm]

private theorem inf_comap_blocks_eq_sum_map {M : SubmoduleModel ℤ} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] (X : M.Sub (ι × n)) (Y : M.Sub (κ × n)) :
    X.comap2 (matrixTensorIdentity n (selectionMatrix ℤ Sum.inl)) ⊓ Y.comap2 (matrixTensorIdentity n (selectionMatrix ℤ Sum.inr)) =
      (X.blockSum Y).map (selectionMatrix ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [block_reindex_eq_prod_reindex, block_reindex_eq_prod_reindex]
  ext y
  simp only [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.mem_map_reindex,
      SubmoduleModel.Sub.mem_prod2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨y ∘ (Equiv.sumProdDistrib ι κ n).symm, ⟨h1, h2⟩, funext fun p => by simp⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩

section Power
variable {T T' : Closed2} {n : Type} [Fintype n] [DecidableEq n] (h : TensorIdentityEquivalence T T' n)
  (a : T.GroupAction2 (finiteRenamingGroup CoordSlot))

private def transportAction (g : finiteRenamingGroup CoordSlot) {ι : Type} [Fintype ι] (S : T'.Sub ι) : T'.Sub ι :=
  (h.e ι).symm (a.app g (h.e ι S))

private theorem equiv_transportAction (g : finiteRenamingGroup CoordSlot) {ι : Type} [Fintype ι] (S : T'.Sub ι) :
    h.e ι (transportAction h a g S) = a.app g (h.e ι S) :=
  (h.e ι).apply_symm_apply _

private theorem equiv_sum_eq_sum_map {ι κ : Type} [Fintype ι] [Fintype κ] (S : T'.Sub ι) (B : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.blockSum B) = ((h.e ι S).blockSum (h.e κ B)).map
        (selectionMatrix ℤ (Equiv.sumProdDistrib ι κ n)) := by
  rw [SubmoduleModel.Sub.prod_eq_inf_comap, OrderIso.map_inf, h.comap, h.comap, inf_comap_blocks_eq_sum_map]

end Power

theorem action_transports_to_power : PowerActionLift := by
  intro T T' n _ _ _ h a
  have card : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  have hC : ∀ {ι : Type} [Fintype ι] {S : T'.Sub ι}, S ∈ T'.C ι → h.e ι S ∈ T.C (ι × n) :=
    fun hS => (h.mem _).1 hS
  refine ⟨{
    app := transportAction h a
    mem := ?_, one := ?_, mul := ?_, rel := ?_, o := ?_, sup := ?_, map := ?_, inf_comap := ?_,
    blockSum := ?_, scale2 := ?_ }, fun g ι _ S => equiv_transportAction h a g S⟩
  · intro g ι _ S hS
    exact (h.mem _).2 (by rw [equiv_transportAction]; exact a.mem g _ (hC hS))
  · intro ι _ S hS
    apply (h.e ι).injective
    rw [equiv_transportAction, a.one _ (hC hS)]
  · intro g k ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_transportAction]
    exact a.mul g k _ (hC hS)
  · intro g ι _ S hS S' hS'
    have e := h.rel (transportAction h a g S) (transportAction h a g S')
    rw [equiv_transportAction, equiv_transportAction, a.rel g _ (hC hS) _ (hC hS'), ← h.rel S S'] at e
    exact (ENNReal.mul_right_inj card (ENNReal.natCast_ne_top _)).1 e
  · intro g ι _
    apply (h.e ι).injective
    rw [equiv_transportAction, h.o, a.o]
  · intro g ι _ S hS S' hS'
    apply (h.e ι).injective
    simp only [equiv_transportAction, OrderIso.map_sup]
    exact a.sup g _ (hC hS) _ (hC hS')
  · intro g ι κ _ _ t S hS
    apply (h.e κ).injective
    simp only [equiv_transportAction, h.map]
    exact a.map g _ _ (hC hS)
  · intro g ι κ _ _ t S hS B hB
    apply (h.e ι).injective
    simp only [equiv_transportAction, OrderIso.map_inf, h.comap]
    exact a.inf_comap g _ _ (hC hS) _ (hC hB)
  · intro g ι κ _ _ S hS B hB
    apply (h.e (ι ⊕ κ)).injective
    simp only [equiv_transportAction, equiv_sum_eq_sum_map]
    rw [a.map g _ _ (T.sumMem _ (hC hS) _ (hC hB)), a.blockSum g _ (hC hS) _ (hC hB)]
  · intro g t ι _ S hS
    apply (h.e ι).injective
    simp only [equiv_transportAction, h.scale2]
    exact a.scale2 g t _ (hC hS)

end ArithmeticCore.NumberFields

end

namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

section
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem local_term_zero_of_dvd_coprime (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (hNotDvd15 : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) :
        A.localMapDefect p (integralScalarMatrix ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := local_defect_integral_scalar_mul E S p hx hy0
  rw [← hy, local_defect_scalar_int_cast E S p hm, padicValInt.eq_zero_of_not_dvd hNotDvd15] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem local_term_pow (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.localMapDefect p (integralScalarMatrix ω ι (x ^ k)) (E.st.e ι S) =
        k * A.localMapDefect p (integralScalarMatrix ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := local_defect_scalar_int_cast E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, local_defect_integral_scalar_mul E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem local_multiplication_formula : GeneratedScalarDefectFromLogNorm := by
  intro char hChar A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.localMapDefect ℓ (integralScalarMatrix ω ι a) (E.st.e ι S) = _
  have hw : A.Generated (E.st.e ι S) := (hChar A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hFinrankPos : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have hLogEllPos : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, hFactorSpec, hβ⟩ := exists_pow_factorization_at_prime (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have hBetaNeZero : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := local_term_zero_of_dvd_coprime E S ℓ hBetaNeZero hm hFactorSpec hβ
  have hEllPowNeZero : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have hAlphaDvdEllPow : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.localMapDefect p (integralScalarMatrix ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine local_term_zero_of_dvd_coprime E S p hα0 hEllPowNeZero ?_ hAlphaDvdEllPow
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have hNormAlphaDvdEllPow : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := hAlphaDvdEllPow
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank,
      pow_mul]
  have hAbsNormAlphaDvdEllPow : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 hNormAlphaDvdEllPow
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 hAbsNormAlphaDvdEllPow
  have hNormAlphaValEq : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have hAbsNormAlphaEqPow : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have hAlphaLogEq : logNorm2 α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [logNorm2, integerLogHeight, hAbsNormAlphaEqPow, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)),
        Real.log_pow]
  have hτ := tau_integral_scalar_eq_log_norm_mul E S char hw hα0
  rw [ArithmeticModel.tau2, tsum_eq_single ℓ (fun p
      hp => by rw [ArithmeticModel.localDefect_eq_toReal, tα p hp, ENNReal.toReal_zero, mul_zero]),
    ArithmeticModel.localDefect_eq_toReal, hAlphaLogEq] at hτ
  have hα' : (A.localMapDefect ℓ (integralScalarMatrix ω ι α) (E.st.e ι S)).toReal = j * FiniteRankModel.size2 S := by
    field_simp at hτ
    nlinarith [hτ]
  have hFactorEq := local_term_pow E S ℓ ha h
  rw [hab, local_defect_integral_scalar_mul E S ℓ hα0 hBetaNeZero, tβ, add_zero] at hFactorEq
  have hScaledRealEq : (h : ℝ) * (A.localMapDefect ℓ (integralScalarMatrix ω ι a) (E.st.e ι S)).toReal = j * FiniteRankModel.size2 S := by
    rw [← hα', hFactorEq, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hEllNotDvdNormBeta : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
          RingOfIntegers.rank]
    exact hFactorSpec ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have hNormANeZero : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hMulNormValEq : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 hBetaNeZero), hNormAlphaValEq,
      padicValInt.eq_zero_of_not_dvd hEllNotDvdNormBeta, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.localMapDefect ℓ (integralScalarMatrix ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * FiniteRankModel.size2 S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast hMulNormValEq
    apply mul_left_cancel₀ hh'.ne'
    rw [hScaledRealEq, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (local_defect_integral_scalar_ne_top E S hw ℓ a)]

end ArithmeticCore.NumberFields
