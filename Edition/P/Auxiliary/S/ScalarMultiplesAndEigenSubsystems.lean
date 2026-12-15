/- Reading edition
Studies scalar multiples of subsystems and subsystems whose scaling equals a shift,
proving closure under lattice operations and matrices, generation results, and that
coprime scalars act trivially.
-/

module

public import P.Auxiliary.B.BlockSpansAndShiftedUnitJoins
public import P.Auxiliary.A.AsymptoticOrderFromRelativeBounds

@[expose] public section

open Filter Topology Matrix
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

open Classical in
def smul (q : R) (S : M.Sub ι) : M.Sub ι := S.map (q • 1)

theorem smul_eq_map_smul_one [DecidableEq ι] (q : R) (S : M.Sub ι) : S.smul q = S.map (q • (1 : Matrix ι ι R)) := by
  unfold smul
  congr!
theorem mem_smul2 {q : R} {S : M.Sub ι} {y} : y ∈ (S.smul q).1 ↔ ∃ x ∈ S.1, q • x = y := by
  simp only [smul, mem_map2, arithmeticAction_smul_apply, arithmeticAction_one_apply]
theorem smul_le2 (q : R) (S : M.Sub ι) : S.smul q ≤ S := fun _ hy =>
  let ⟨_, hx, e⟩ := mem_smul2.1 hy
  e ▸ S.1.smul_mem q hx
theorem smul_sup2 (q : R) (S S' : M.Sub ι) : (S ⊔ S').smul q = S.smul q ⊔ S'.smul q := map_sup2 _ S S'
theorem smul_one2 (S : M.Sub ι) : S.smul 1 = S := by classical rw [smul_eq_map_smul_one, one_smul, map_one2]
theorem smul_mul2 (p q : R) (S : M.Sub ι) : S.smul (p * q) = (S.smul q).smul p := by
  classical simp only [smul_eq_map_smul_one, map_map2, Matrix.smul_mul, Matrix.one_mul, smul_smul]
theorem map_smul3 (q : R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).smul q = (S.smul q).map t := by
  classical simp only [smul_eq_map_smul_one, map_map2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
theorem blockSum_smul (q : R) (S : M.Sub ι) (B : M.Sub κ) : (S.blockSum B).smul q = (S.smul q).blockSum (B.smul q) := by
  classical
  rw [smul_eq_map_smul_one, smul_eq_map_smul_one, smul_eq_map_smul_one, ← map_blockSum_fromBlocks, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
theorem pow_smul (q : R) (U : M.Sub Unit) : (U.pow ι).smul q = (U.smul q).pow ι := by
  refine ext2 fun y => ?_
  simp only [mem_smul2, mem_step_iff_fixed]
  refine ⟨fun ⟨x, hx, e⟩ i => ⟨_, hx i, e ▸ rfl⟩, fun h => ?_⟩
  choose x hx e using h
  exact ⟨fun i => x i (), hx, funext fun i => congrFun (e i) ()⟩
theorem smul_inf_comap [DecidableEq κ] {q : R} (t : Matrix κ ι R) {S : M.Sub ι} {B : M.Sub κ}
    (h : (S.map t ⊔ B) ⊓ comap2 (q • (1 : Matrix κ κ R)) ⊥ = ⊥) :
    (S ⊓ B.comap2 t).smul q = S.smul q ⊓ (B.smul q).comap2 t := by
  refine ext2 fun y => ?_
  simp only [mem_smul2, mem_inf2, mem_comap2]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, _, hx', (map_smul _ _ _).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, b, hb, e⟩
    have : act2 M.W t x - b ∈ (⊥ : M.Sub κ).1 := h ▸ mem_inf2.2
      ⟨Submodule.sub_mem_sup ⟨x, hx, rfl⟩ hb, mem_comap2.2 (mem_bot2.2 (by
        rw [arithmeticAction_smul_apply, arithmeticAction_one_apply, smul_sub, e, map_smul, sub_self]))⟩
    exact ⟨x, ⟨hx, sub_eq_zero.1 (mem_bot2.1 this) ▸ hb⟩, rfl⟩
theorem le_smul_sup_of_coprime {p q : R} (h : IsCoprime p q) (S : M.Sub ι) : S ≤ S.smul p ⊔ S.smul q := by
  obtain ⟨a, b, e⟩ := h
  refine fun x hx => mem_sup2.2
    ⟨_, mem_smul2.2 ⟨_, S.1.smul_mem a hx, rfl⟩, _, mem_smul2.2 ⟨_, S.1.smul_mem b hx, rfl⟩, ?_⟩
  rw [smul_smul, smul_smul, ← add_smul, mul_comm p, mul_comm q, e, one_smul]
end SubmoduleModel.Sub

namespace Closed2
open SubmoduleModel.Sub
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι} {q : ℤ} {t : ℝ}

theorem smul_mem_C (q : ℤ) (hS : S ∈ T.C ι) : S.smul q ∈ T.C ι := T.mapMem _ S hS
theorem shift_smul (t : ℝ) (q : ℤ) (hS : S ∈ T.C ι) : T.scale2 t (S.smul q) = (T.scale2 t S).smul q := shift_map t _ hS

variable (T q t) in
structure IsEigen (S : T.Sub ι) : Prop where
  mem : S ∈ T.C ι
  eq : S.smul q = T.scale2 t S

namespace IsEigen
theorem scale2 (h : T.IsEigen q t S) (s : ℝ) : T.IsEigen q t (T.scale2 s S) :=
  ⟨T.tensorPow_mem s S h.mem, by rw [← shift_smul s q h.mem, h.eq, ← shift_add5 _ _ h.mem, ← shift_add5 _ _ h.mem, add_comm]⟩
theorem sup2 (h : T.IsEigen q t S) (h' : T.IsEigen q t S') : T.IsEigen q t (S ⊔ S') :=
  ⟨(T.C ι).sup_mem h.mem h'.mem, by rw [smul_sup2, h.eq, h'.eq, shift_sup t h.mem h'.mem]⟩
theorem map (h : T.IsEigen q t S) (g : Matrix κ ι ℤ) : T.IsEigen q t (S.map g) :=
  ⟨T.mapMem g S h.mem, by rw [map_smul3, h.eq, shift_map t g h.mem]⟩
theorem blockSum (h : T.IsEigen q t S) {B : T.Sub κ} (h' : T.IsEigen q t B) : T.IsEigen q t (S.blockSum B) :=
  ⟨T.sumMem S h.mem B h'.mem, by rw [blockSum_smul, h.eq, h'.eq, shift_blockSum t h.mem h'.mem]⟩
theorem pow {U : T.Sub Unit} (h : T.IsEigen q t U) (ι : Type) [Fintype ι] : T.IsEigen q t (U.pow ι) :=
  ⟨pow_mem_scaled_span h.mem, by rw [SubmoduleModel.Sub.pow_smul, h.eq, shift_pow t h.mem]⟩

variable (ho : T.IsEigen q t T.o)
include ho
theorem inf_kernel_eq_bot [DecidableEq ι] (h : T.IsEigen q t S) : S ⊓ comap2 (q • (1 : Matrix ι ι ℤ)) ⊥ = ⊥ := by
  refine le_bot_iff.1 (le_of_le_joinShiftedUnit (T.inf_comap _ S h.mem ⊥ (T.bot_mem' ι)) (T.bot_mem' ι) fun φ => ?_)
  have hB := (ho.pow ι).scale2 φ
  have hS := h.sup2 hB
  have e := T.rel_eq_rel_map_add_rel_kernel (q • (1 : Matrix ι ι ℤ)) (le_sup_right : T.scale2 φ (T.o.pow ι) ≤ S ⊔ _)
  rw [← smul_eq_map_smul_one, ← smul_eq_map_smul_one, hB.eq, hS.eq, rel_tensor_self t hS.mem hB.mem] at e
  have fin := rel_ne_top_of_mem_lattice (joinShiftedUnit_mem_lattice φ h.mem) (shift_mem_lattice φ (T.base_mem_closed ι))
  have e₀ := (ENNReal.add_right_inj fin).1 ((add_zero _).trans e)
  exact (inf_le_inf_right _ le_sup_left).trans ((T.strict e₀.symm).trans le_sup_right)
theorem inf_comap (h : T.IsEigen q t S) (g : Matrix κ ι ℤ) {B : T.Sub κ} (h' : T.IsEigen q t B) :
    T.IsEigen q t (S ⊓ B.comap2 g) := by
  classical
  exact ⟨T.inf_comap g S h.mem B h'.mem, by
    rw [smul_inf_comap g (ho.inf_kernel_eq_bot ((h.map g).sup2 h')), h.eq, h'.eq, shift_inf_comap t g h.mem h'.mem]⟩
theorem eval {A : Type} {U : A → T.Sub Unit} (hU : ∀ a, T.IsEigen q t (U a)) (e : BlockExpr ℤ A ι) :
    T.IsEigen q t (e.eval U) := by
  induction e with
  | gen a => exact hU a
  | blockSum _ _ ih ih' => exact ih.blockSum ih'
  | map g _ _ ih => exact ih.map g
  | infComap g _ _ ih ih' => exact ho.inf_comap ih g ih'
theorem of_generated_mem_L {A : Type} {U : A → T.Sub Unit} (gen : T.toMeasuredLattice.GeneratesByApproximation U) (hU : ∀ a, T.IsEigen q t (U a))
    (hS : S ∈ T.L ι) : T.IsEigen q t S := by
  have hC := T.closure3 ι hS
  refine ⟨hC, le_antisymm ?_ ?_⟩
  all_goals
    refine T.le_of_rel_small fun ε hε => ?_
    obtain ⟨e, he⟩ := gen.2 ι S hS ε hε
    have hE := ho.eval hU e
    refine (T.rel_triangle _ ((e.eval U).smul q) _).trans (le_trans (add_le_add ?_ ?_) he.le)
  · exact T.rel_map_le _ _ _
  · rw [hE.eq, rel_tensor_self t hE.mem hC]
  · rw [hE.eq, rel_tensor_self t hC hE.mem]
  · exact T.rel_map_le _ _ _
theorem of_generated_mem_C {A : Type} {U : A → T.Sub Unit} (gen : T.toMeasuredLattice.GeneratesByApproximation U) (hU : ∀ a, T.IsEigen q t (U a))
    (hS : S ∈ T.C ι) : T.IsEigen q t S := by
  have hw : ∀ φ, (T.joinShiftedUnit φ S).smul q = T.scale2 t (T.joinShiftedUnit φ S) := fun φ => (ho.of_generated_mem_L gen hU (joinShiftedUnit_mem_lattice φ hS)).eq
  have hq := smul_mem_C q hS
  have ht := T.tensorPow_mem t S hS
  refine ⟨hS, le_antisymm (le_of_le_joinShiftedUnit hq ht fun φ => ?_) (le_of_le_joinShiftedUnit ht hq fun φ => ?_)⟩
  · rw [joinShiftedUnit, T.tensorPow_limit_sup_shiftedBase t φ S hS, ← joinShiftedUnit, ← hw]
    exact map_mono2 _ (height_le_append_identity _ S)
  · refine ((shift_le_shift_iff t hS (joinShiftedUnit_mem_closed φ hS)).2 (height_le_append_identity φ S)).trans ?_
    rw [← hw, joinShiftedUnit, smul_sup2]
    exact sup_le_sup_left (smul_le2 _ _) _
end IsEigen

theorem tendsto_rel_shift (hS : S ∈ T.C ι) (φ : ℝ) :
    Tendsto (fun k : ℕ => T.rel (T.scale2 k S) (T.scale2 φ (T.o.pow ι))) atTop (𝓝 0) := by
  have h := (T.tails _ (joinShiftedUnit_mem_lattice 0 hS)).comp
    (tendsto_atTop_add_const_right _ (-φ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun k => ?_
  refine le_trans ?_ le_self_add
  rw [show φ = k + -(k + -φ) by ring, shift_add5 _ _ base_pow_mem_closed, rel_tensor_self _ hS (T.tensorPow_mem _ _ base_pow_mem_closed)]
  simpa using T.rel_mono_left (height_le_append_identity 0 S) _

section Prime
variable {ℓ : ℕ} (h : ∀ {ι : Type} [Fintype ι], ∀ S ∈ T.C ι, S.smul (ℓ : ℤ) = T.scale2 1 S)
include h
theorem smul_prime_pow (hS : S ∈ T.C ι) (k : ℕ) : S.smul ((ℓ : ℤ) ^ k) = T.scale2 k S := by
  induction k with
  | zero => rw [pow_zero, SubmoduleModel.Sub.smul_one2, Nat.cast_zero, shift_zero hS]
  | succ k ih => rw [pow_succ', SubmoduleModel.Sub.smul_mul2, ih, h _ (T.tensorPow_mem _ S hS), ← shift_add5 _ _ hS, Nat.cast_succ, add_comm]
theorem smul_coprime_eq (hq : IsCoprime q ℓ) (hS : S ∈ T.C ι) : S.smul q = S := by
  refine le_antisymm (smul_le2 q S) (le_of_le_joinShiftedUnit hS (smul_mem_C q hS) fun φ => T.strict (le_zero_iff.1 ?_))
  refine ge_of_tendsto' (tendsto_rel_shift hS φ) fun k => ?_
  have e := le_smul_sup_of_coprime (hq.pow_right (n := k)) S
  rw [smul_prime_pow h hS] at e
  refine (T.rel_mono_left e _).trans ((T.rel_sup_le_add _ _ _ _).trans ?_)
  rw [T.rel_self, zero_add]
theorem prime_property (hℓ : ℓ.Prime) : T.isPadicScaling ℓ := fun {ι} _ _ S hS q hq => by
  have := Fact.mk hℓ
  obtain ⟨q', e⟩ := padicValInt_dvd (p := ℓ) q
  have hq' : IsCoprime q' ℓ := ((Nat.prime_iff_prime_int.1 hℓ).coprime_iff_not_dvd.2 fun ⟨c, hc⟩ => by
    have : (ℓ : ℤ) ^ (padicValInt ℓ q + 1) ∣ q := ⟨c, by rw [pow_succ, mul_assoc, ← hc, ← e]⟩
    simpa [hq] using (padicValInt_dvd_iff _ q).1 this).symm
  rw [← smul_eq_map_smul_one, ← smul_prime_pow h hS]
  nth_rw 1 [e]
  rw [SubmoduleModel.Sub.smul_mul2, smul_coprime_eq h hq' hS]
end Prime
end Closed2

end AuxiliaryTheory
