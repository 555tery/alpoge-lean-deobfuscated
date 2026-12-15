/- Reading edition
Constructs finite nonempty powers of strict measured systems and measured lattices by
flattening coordinates, normalizing relative measures by cardinality and transporting
shifts.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData
import P.Auxiliary.F.FinitePowersOfMeasuredSystems

section

open scoped ENNReal
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory SubmoduleModel

section MatrixRing
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {ι κ μ : Type}

omit [Fintype n] in
theorem matrixTensorIdentity_eq_powerMatrix (t : Matrix κ ι R) : matrixTensorIdentity n t = powerMatrix n t := by
  ext k i
  by_cases h : k.2 = i.2
  · simp [matrixTensorIdentity, powerMatrix, h]
  · simp [matrixTensorIdentity, powerMatrix, h, Ne.symm h]

omit [Fintype n] in
theorem powerMatrix_eq_kronecker_one (t : Matrix κ ι R) :
    powerMatrix n t = Matrix.kroneckerMap (· * ·) t (1 : Matrix n n R) := by
  ext ⟨k, a⟩ ⟨i, b⟩
  by_cases h : a = b
  · subst h; simp [powerMatrix, Matrix.kroneckerMap_apply]
  · simp [powerMatrix, Matrix.kroneckerMap_apply, h, Ne.symm h]

theorem powerMatrix_mul [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    powerMatrix n (s * t) = powerMatrix n s * powerMatrix n t := by
  rw [powerMatrix_eq_kronecker_one, powerMatrix_eq_kronecker_one, powerMatrix_eq_kronecker_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one]

omit [Fintype n] in
theorem powerMatrix_one [DecidableEq ι] : powerMatrix n (1 : Matrix ι ι R) = 1 := by
  rw [powerMatrix_eq_kronecker_one, Matrix.one_kronecker_one]

theorem powerMatrix_mul_eq_one [Fintype κ] [DecidableEq ι] {s : Matrix ι κ R} {t : Matrix κ ι R}
    (h : s * t = 1) :
    powerMatrix n s * powerMatrix n t = 1 := by
  rw [← powerMatrix_mul, h, powerMatrix_one]
end MatrixRing

section Flat
variable {R : Type} [CommRing R] {M : SubmoduleModel R} {n : Type} [Fintype n] {ι κ : Type} [Fintype ι]
  [Fintype κ]

def powerBase (n : Type) [Fintype n] (U : M.Sub Unit) : (M.power2 n).Sub Unit :=
  flat.symm (U.pow (Unit × n))

theorem flat_powerBase_pow (U : M.Sub Unit) : flat ((powerBase n U).pow ι) = U.pow (ι × n) := by
  refine Sub.ext fun x => mem_flat.trans <|
      (Sub.mem_step_iff_fixed (M := M.power2 n) (x := fun i k => x (i, k))).trans ?_
  refine (forall_congr' fun i => (mem_flat_symm (B := U.pow (Unit × n))).trans Sub.mem_step_iff_fixed).trans ?_
  exact Iff.trans ⟨fun h (p : ι × n) => h p.1 ((), p.2), fun h i (p : Unit × n) => h (i, p.2)⟩
      Sub.mem_step_iff_fixed.symm

theorem flat_blockSum (A : (M.power2 n).Sub ι) (B : (M.power2 n).Sub κ) :
    flat (A.blockSum B) = ((flat A).blockSum (flat B)).comap2
        (selectionMatrix R (Equiv.sumProdDistrib ι κ n).symm) := by
  refine Sub.ext fun x => mem_flat.trans <|
      (Sub.mem_prod2 (M := M.power2 n) (x := fun i k => x (i, k))).trans ?_
  exact Iff.symm (Sub.mem_comap_reindex.trans Sub.mem_prod2)

omit [Fintype ι] in
theorem selection_symm_mul_selection [DecidableEq ι] (e : κ ≃ ι) : selectionMatrix R e.symm * selectionMatrix R e = 1 := by
  rw [selection_mul_selection, e.self_comp_symm, selection_id]
end Flat

end ArithmeticCore.NumberFields

end

section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory SubmoduleModel

section InfiniteDepthScaling
variable {n : Type} [Fintype n] [Nonempty n]

theorem card_cast_ne_zero3 : (Fintype.card n : ℝ≥0∞) ≠ 0 := by
  simp [Fintype.card_ne_zero]

omit [Nonempty n] in
theorem card_cast_ne_top : (Fintype.card n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _

omit [Nonempty n] in
theorem div_card_eq_zero_iff {a : ℝ≥0∞} : a / Fintype.card n = 0 ↔ a = 0 := by
  simp [ENNReal.div_eq_zero_iff]

theorem div_card_ne_top_iff {a : ℝ≥0∞} : a / Fintype.card n ≠ ∞ ↔ a ≠ ∞ := by
  simp [ENNReal.div_eq_top, card_cast_ne_zero3 (n := n)]

theorem card_mul_div_card (a : ℝ≥0∞) : (Fintype.card n : ℝ≥0∞) * (a / Fintype.card n) = a :=
  ENNReal.mul_div_cancel card_cast_ne_zero3 card_cast_ne_top

theorem tendsto_div_card_zero_iff {α : Type} {l : Filter α} {f : α → ℝ≥0∞} :
    Tendsto (fun x => f x / Fintype.card n) l (𝓝 0) ↔ Tendsto f l (𝓝 0) := by
  constructor
  · intro h
    simpa [card_mul_div_card] using ENNReal.Tendsto.const_mul h
        (Or.inr (card_cast_ne_top (n := n)))
  · intro h
    simpa using ENNReal.Tendsto.div_const h (Or.inr (card_cast_ne_zero3 (n := n)))
end InfiniteDepthScaling

section StrictMeasuredSystem
variable (N : StrictMeasuredSystem.{0} ℤ) (n : Type) [Fintype n] [Nonempty n]

def powerRel {ι : Type} [Fintype ι] (A B : (N.toSubmoduleModel.power2 n).Sub ι) : ℝ≥0∞ :=
  N.rel (flat A) (flat B) / Fintype.card n

omit [Nonempty n] in
theorem powerRel_isMeasuredSystem : IsMeasuredSystem (N.toSubmoduleModel.power2 n) (powerRel N n) where
  rel_eq_zero_of_le h := by rw [powerRel, N.rel_eq_zero_of_le (flat.monotone h), ENNReal.zero_div]
  rel_refl A B := by rw [powerRel, powerRel, OrderIso.map_inf, N.rel_refl]
  rel_add h h' := by
    rw [powerRel, powerRel, powerRel, N.rel_add (flat.monotone h) (flat.monotone h'),
        ENNReal.add_div]
  rel_map t A B := by rw [powerRel, powerRel, OrderIso.map_sup, flat_map, flat_comap, N.rel_map]

def StrictMeasuredSystem.power2 : StrictMeasuredSystem.{0} ℤ where
  toMeasuredSystem := MeasuredSystem.of_dist_le2 (N.toSubmoduleModel.power2 n) (powerRel N n) (powerRel_isMeasuredSystem N n)
  strict h := flat.le_iff_le.1 (N.strict (div_card_eq_zero_iff.1 h))
  complete :=
    { up := fun A mono fin => by
        have hRelFinite : (⨆ k, N.rel (flat (A k)) (flat (A 0))) ≠ ∞ :=
          (div_card_ne_top_iff (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.up (fun k => flat (A k)) (flat.monotone.comp mono) hRelFinite
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (flat.symm B)) (flat (A k)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_div_card_zero_iff.2 hB
      down := fun A anti fin => by
        have hRelFinite : (⨆ k, N.rel (flat (A 0)) (flat (A k))) ≠ ∞ :=
          (div_card_ne_top_iff (n := n)).1 (by rw [ENNReal.iSup_div]; exact fin)
        obtain ⟨B, h₀, hB⟩ := N.complete.down (fun k => flat (A k))
            (flat.monotone.comp_antitone anti) hRelFinite
        refine ⟨flat.symm B, fun k => ?_, ?_⟩
        · show N.rel _ _ / _ = 0
          rw [OrderIso.apply_symm_apply, h₀, ENNReal.zero_div]
        · show Tendsto (fun k => N.rel (flat (A k)) (flat (flat.symm B)) / (Fintype.card n : ℝ≥0∞))
              atTop (𝓝 0)
          rw [OrderIso.apply_symm_apply]
          exact tendsto_div_card_zero_iff.2 hB }

end StrictMeasuredSystem

section Equiv
variable (N : MeasuredLattice.{0} ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem MeasuredLattice.comap_equiv_mem (e : κ ≃ ι) {X : N.toSubmoduleModel.Sub κ} (hX : X ∈ N.L κ) :
    X.comap2 (selectionMatrix ℤ e) ∈ N.L ι := by
  classical
  exact (N.map_mem' _ _ (selection_symm_mul_selection e)).2 X hX

theorem MeasuredLattice.shift_comap_equiv (s : ℝ) (e : κ ≃ ι) (X : N.L κ) :
    (N.shift s ι ⟨_, MeasuredLattice.comap_equiv_mem N e X.2⟩).1 =
        (N.shift s κ X).1.comap2 (selectionMatrix ℤ e) := by
  classical
  exact (N.restrict3 s _ _ (selection_symm_mul_selection e) X).2

theorem MeasuredLattice.shift_val_congr (s : ℝ) {X Y : N.toSubmoduleModel.Sub ι} (h : X = Y) (hX : X ∈ N.L ι)
    (hY : Y ∈ N.L ι) :
    (N.shift s ι ⟨X, hX⟩).1 = (N.shift s ι ⟨Y, hY⟩).1 := by
  subst h; rfl
end Equiv

section MeasuredLattice
variable (N : MeasuredLattice.{0} ℤ) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

def powerSublattice2 (ι : Type) [Fintype ι] : Sublattice ((N.toSubmoduleModel.power2 n).Sub ι) where
  carrier := {A | flat A ∈ N.L (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (N.L _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (N.L _).infClosed hA hB

omit [DecidableEq n] [Nonempty n] in
theorem mem_powerSublattice_iff2 {ι : Type} [Fintype ι] {A : (N.toSubmoduleModel.power2 n).Sub ι} :
    A ∈ powerSublattice2 N n ι ↔ flat A ∈ N.L (ι × n) := Iff.rfl

def flatSublatticeEquiv (ι : Type) [Fintype ι] : powerSublattice2 N n ι ≃o N.L (ι × n) where
  toFun A := ⟨flat A.1, A.2⟩
  invFun B := ⟨flat.symm B.1, by
    show flat (flat.symm B.1) ∈ N.L (ι × n)
    rw [OrderIso.apply_symm_apply]
    exact B.2⟩
  left_inv A := Subtype.ext (flat.symm_apply_apply A.1)
  right_inv B := Subtype.ext (flat.apply_symm_apply B.1)
  map_rel_iff' := flat.le_iff_le

def powerShift2 (s : ℝ) (ι : Type) [Fintype ι] : powerSublattice2 N n ι ≃o powerSublattice2 N n ι :=
  (flatSublatticeEquiv N n ι).trans ((N.shift s (ι × n)).trans (flatSublatticeEquiv N n ι).symm)

variable {N n}

omit [DecidableEq n] [Nonempty n] in
theorem flat_powerShift2 (s : ℝ) {ι : Type} [Fintype ι] (A : powerSublattice2 N n ι) :
    flat (powerShift2 N n s ι A).1 = (N.shift s (ι × n) ⟨flat A.1, A.2⟩).1 :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flatSublatticeEquiv_powerShift (s : ℝ) {ι : Type} [Fintype ι] (A : powerSublattice2 N n ι) :
    flatSublatticeEquiv N n ι (powerShift2 N n s ι A) = N.shift s (ι × n) (flatSublatticeEquiv N n ι A) :=
  (flatSublatticeEquiv N n ι).apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem flat_power_lattice_base (ι : Type) [Fintype ι] : flat ((powerBase n N.o).pow ι) = N.o.pow (ι × n) :=
  flat_powerBase_pow N.o

variable (N n) {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem powerBase_pow_mem (ι : Type) [Fintype ι] : (powerBase n N.o).pow ι ∈ powerSublattice2 N n ι := by
  rw [mem_powerSublattice_iff2, flat_power_lattice_base]
  exact N.base_mem_closed _

omit [DecidableEq n] in
theorem powerRel_base_ne_top (A : (N.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice2 N n ι) :
    powerRel N.toStrictMeasuredSystem n A ((powerBase n N.o).pow ι) ≠ ∞ ∧
        powerRel N.toStrictMeasuredSystem n ((powerBase n N.o).pow ι) A ≠ ∞ := by
  rw [powerRel, powerRel, flat_power_lattice_base, div_card_ne_top_iff, div_card_ne_top_iff]
  exact N.fin _ hA

omit [DecidableEq n] [Nonempty n] in
theorem power_inf_comap_mem (t : Matrix κ ι ℤ) (A : (N.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice2 N n ι)
    (B : (N.toSubmoduleModel.power2 n).Sub κ) (hB : B ∈ powerSublattice2 N n κ) : A ⊓ B.comap2 t ∈ powerSublattice2 N n ι := by
  rw [mem_powerSublattice_iff2, OrderIso.map_inf, flat_comap]
  exact N.inf_comap_int_mem _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem power_map_sup_mem (t : Matrix κ ι ℤ) (A : (N.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice2 N n ι)
    (B : (N.toSubmoduleModel.power2 n).Sub κ) (hB : B ∈ powerSublattice2 N n κ) : A.map t ⊔ B ∈ powerSublattice2 N n κ := by
  rw [mem_powerSublattice_iff2, OrderIso.map_sup, flat_map]
  exact N.map3 _ _ hA _ hB

omit [Nonempty n] in
theorem power_map_comap_mem_of_mul_eq_one [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ powerSublattice2 N n ι, A.map t ∈ powerSublattice2 N n κ) ∧ ∀ A ∈ powerSublattice2 N n ι,
        A.comap2 s ∈ powerSublattice2 N n κ := by
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · rw [mem_powerSublattice_iff2, flat_map]
    exact (N.map_mem' _ _ (powerMatrix_mul_eq_one h)).1 _ hA
  · rw [mem_powerSublattice_iff2, flat_comap]
    exact (N.map_mem' _ _ (powerMatrix_mul_eq_one h)).2 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem power_blockSum_mem (A : (N.toSubmoduleModel.power2 n).Sub ι) (hA : A ∈ powerSublattice2 N n ι)
    (B : (N.toSubmoduleModel.power2 n).Sub κ)
    (hB : B ∈ powerSublattice2 N n κ) : A.blockSum B ∈ powerSublattice2 N n (ι ⊕ κ) := by
  rw [mem_powerSublattice_iff2, flat_blockSum]
  exact MeasuredLattice.comap_equiv_mem N _ (N.isClosed2 _ hA _ hB)

omit [DecidableEq n] in
theorem powerSublattice_closed (A : ℕ → (N.toSubmoduleModel.power2 n).Sub ι) (B : (N.toSubmoduleModel.power2 n).Sub ι)
    (hA : ∀ k, A k ∈ powerSublattice2 N n ι)
    (hB : Tendsto (fun k => powerRel N.toStrictMeasuredSystem n (A k) B + powerRel N.toStrictMeasuredSystem n B (A k)) atTop (𝓝 0)) :
    B ∈ powerSublattice2 N n ι := by
  refine N.closed (fun k => flat (A k)) (flat B) hA ((tendsto_div_card_zero_iff (n := n)).1 ?_)
  simpa only [powerRel, ENNReal.add_div] using hB

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_add (s t : ℝ) (ι : Type) [Fintype ι] (A : powerSublattice2 N n ι) :
    powerShift2 N n (s + t) ι A = powerShift2 N n s ι (powerShift2 N n t ι A) :=
  (flatSublatticeEquiv N n ι).injective <| by rw [flatSublatticeEquiv_powerShift, flatSublatticeEquiv_powerShift, flatSublatticeEquiv_powerShift,
                                                N.shift_add]

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_preserves_rel (s : ℝ) (ι : Type) [Fintype ι] (A B : powerSublattice2 N n ι) :
    powerRel N.toStrictMeasuredSystem n (powerShift2 N n s ι A).1 (powerShift2 N n s ι B).1 =
        powerRel N.toStrictMeasuredSystem n A.1 B.1 := by
  rw [powerRel, powerRel, flat_powerShift2, flat_powerShift2, N.shift5]

omit [DecidableEq n] in
theorem powerShift_base_of_nonneg (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    (powerBase n N.o).pow ι ≤ (powerShift2 N n s ι ⟨_, powerBase_pow_mem N n ι⟩).1 ∧
      powerRel N.toStrictMeasuredSystem n (powerShift2 N n s ι ⟨_, powerBase_pow_mem N n ι⟩).1 ((powerBase n N.o).pow ι) =
        ENNReal.ofReal (s * Fintype.card ι) := by
  have e : (N.shift s (ι × n) ⟨flat ((powerBase n N.o).pow ι), powerBase_pow_mem N n ι⟩).1 =
      (N.shift s (ι × n) ⟨N.o.pow (ι × n), N.base_mem_closed (ι × n)⟩).1 :=
          MeasuredLattice.shift_val_congr N s (flat_power_lattice_base ι) _ _
  refine ⟨flat.le_iff_le.1 ?_, ?_⟩
  · rw [flat_powerShift2, e, flat_power_lattice_base]
    exact (N.shift_closed s (ι × n) hs).1
  · rw [powerRel, flat_powerShift2, e, flat_power_lattice_base, (N.shift_closed s (ι × n) hs).2, Fintype.card_prod,
        Nat.cast_mul,
      ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.mul_div_cancel_right card_cast_ne_zero3 card_cast_ne_top]

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_map_sup (s : ℝ) (t : Matrix κ ι ℤ) (A : powerSublattice2 N n ι) (B : powerSublattice2 N n κ) :
    (powerShift2 N n s κ ⟨_, power_map_sup_mem N n t A.1 A.2 B.1 B.2⟩).1 =
      (powerShift2 N n s ι A).1.map t ⊔ (powerShift2 N n s κ B).1 := flat.injective <| by
  rw [flat_powerShift2]
  refine (MeasuredLattice.shift_val_congr N s (by rw [OrderIso.map_sup, flat_map]) _
    (N.map3 (powerMatrix n t) _ A.2 _ B.2)).trans
    ((N.shift_mul s (powerMatrix n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_sup, flat_map, flat_powerShift2, flat_powerShift2]

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_inf_comap (s : ℝ) (t : Matrix κ ι ℤ) (A : powerSublattice2 N n ι) (B : powerSublattice2 N n κ) :
    (powerShift2 N n s ι ⟨_, power_inf_comap_mem N n t A.1 A.2 B.1 B.2⟩).1 =
      (powerShift2 N n s ι A).1 ⊓ (powerShift2 N n s κ B).1.comap2 t := flat.injective <| by
  rw [flat_powerShift2]
  refine (MeasuredLattice.shift_val_congr N s (by rw [OrderIso.map_inf, flat_comap]) _
    (N.inf_comap_int_mem (powerMatrix n t) _ A.2 _ B.2)).trans
    ((N.mul2 s (powerMatrix n t) ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩).trans ?_)
  rw [OrderIso.map_inf, flat_comap, flat_powerShift2, flat_powerShift2]

omit [Nonempty n] in
theorem powerShift_map_comap_of_mul_eq_one (r : ℝ) [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ)
    (h : t * s = 1)
    (A : powerSublattice2 N n ι) :
    (powerShift2 N n r κ ⟨_, (power_map_comap_mem_of_mul_eq_one N n t s h).1 A.1 A.2⟩).1 =
        (powerShift2 N n r ι A).1.map t ∧
      (powerShift2 N n r κ ⟨_, (power_map_comap_mem_of_mul_eq_one N n t s h).2 A.1 A.2⟩).1 =
          (powerShift2 N n r ι A).1.comap2 s := by
  have h' := powerMatrix_mul_eq_one (n := n) h
  refine ⟨flat.injective ?_, flat.injective ?_⟩
  · rw [flat_powerShift2]
    refine (MeasuredLattice.shift_val_congr N r (flat_map t A.1) _ ((N.map_mem' _ _ h').1 _ A.2)).trans
      ((N.restrict3 r _ _ h' ⟨flat A.1, A.2⟩).1.trans ?_)
    rw [flat_map, flat_powerShift2]
  · rw [flat_powerShift2]
    refine (MeasuredLattice.shift_val_congr N r (flat_comap s A.1) _ ((N.map_mem' _ _ h').2 _ A.2)).trans
      ((N.restrict3 r _ _ h' ⟨flat A.1, A.2⟩).2.trans ?_)
    rw [flat_comap, flat_powerShift2]

omit [DecidableEq n] [Nonempty n] in
theorem powerShift_blockSum (r : ℝ) (A : powerSublattice2 N n ι) (B : powerSublattice2 N n κ) :
    (powerShift2 N n r (ι ⊕ κ) ⟨_, power_blockSum_mem N n A.1 A.2 B.1 B.2⟩).1 =
      (powerShift2 N n r ι A).1.blockSum (powerShift2 N n r κ B).1 := flat.injective <| by
  rw [flat_powerShift2]
  refine (MeasuredLattice.shift_val_congr N r (flat_blockSum A.1 B.1) _
    (MeasuredLattice.comap_equiv_mem N _ (N.isClosed2 (flat A.1) A.2 (flat B.1) B.2))).trans
    ((MeasuredLattice.shift_comap_equiv N r (Equiv.sumProdDistrib ι κ n).symm
      ⟨_, N.isClosed2 (flat A.1) A.2 (flat B.1) B.2⟩).trans ?_)
  rw [N.prod2 r ⟨flat A.1, A.2⟩ ⟨flat B.1, B.2⟩, flat_blockSum, flat_powerShift2, flat_powerShift2]

def MeasuredLattice.power2 : MeasuredLattice.{0} ℤ where
  toStrictMeasuredSystem := StrictMeasuredSystem.power2 N.toStrictMeasuredSystem n
  o := powerBase n N.o
  L := powerSublattice2 N n
  base_mem_closed := powerBase_pow_mem N n
  fin := powerRel_base_ne_top N n
  inf_comap_int_mem := power_inf_comap_mem N n
  map3 := power_map_sup_mem N n
  map_mem' := power_map_comap_mem_of_mul_eq_one N n
  isClosed2 := power_blockSum_mem N n
  closed := powerSublattice_closed N n
  shift := powerShift2 N n
  shift_add := powerShift_add N n
  shift5 := powerShift_preserves_rel N n
  shift_closed := powerShift_base_of_nonneg N n
  shift_mul := fun s {_ _} [_] [_] t A B => powerShift_map_sup N n s t A B
  mul2 := fun s {_ _} [_] [_] t A B => powerShift_inf_comap N n s t A B
  restrict3 := fun r {_ _} [_] [_] [_] t s h A => powerShift_map_comap_of_mul_eq_one N n r t s h A
  prod2 := fun r {_ _} [_] [_] A B => powerShift_blockSum N n r A B

end MeasuredLattice

end ArithmeticCore.NumberFields

end

end
