/- Reading edition
Establishes reflection identities, compatibility equivalence laws, invariance of pair and
matrix evaluations, and projection limits for product ultrafilters.
-/

module

public import P.Auxiliary.P.PairingProductsAndRowComparison
public import P.Auxiliary.D.DiagonalUltrafilterLimitRelations

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionPathLevels

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem reflect_plane_involutive (p : EuclideanPlane) : reflectY (reflectY p) = p := by
  ext i
  fin_cases i <;> simp [reflectY]

theorem reflect_plane_smul (t : ℝ) (p : EuclideanPlane) : reflectY (t • p) = t • reflectY p := by
  ext i
  fin_cases i <;> simp [reflectY]

theorem reflect_reflect2 (e : Compatibility A) : e.reflect2.reflect2 = e :=
  congrArg (fun d => { e with d := d }) (funext fun l => reflect_plane_involutive (e.d l))

theorem reflect_scale (e : Compatibility A) (t : ℝ) : (e.scale_transfer_props t).reflect2 = e.reflect2.scale_transfer_props t :=
  congrArg (fun d => { e.scale_transfer_props t with d := d }) (funext fun l => reflect_plane_smul t (e.d l))

theorem reflect_mul2 (e : Compatibility A) (f : Compatibility B) : (e.mul f).reflect2 = e.reflect2.mul f.reflect2 := by
  have hd : (e.mul f).reflect2.d = (e.reflect2.mul f.reflect2).d := by
    funext l
    rcases l with l | l <;> rfl
  exact congrArg (fun d => { e.mul f with d := d }) hd

theorem up_zero (e : Compatibility A) : e.up 0 = e := congrArg (fun w => { e with w0 := w }) (add_zero e.w0)

theorem eqv_refl (e : Compatibility A) : e.Eqv e := ⟨Compatibility.Reaches.refl2 e, Compatibility.Reaches.refl2 e⟩

theorem eqv_symm {e e' : Compatibility A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem eqv_trans {e e' e'' : Compatibility A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem eqv_up {e e' : Compatibility A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) := ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem eqv_reflect {e e' : Compatibility A} (h : e.Eqv e') : e.reflect2.Eqv e'.reflect2 := ⟨h.1.reflect2, h.2.reflect2⟩

theorem eqv_mul {e e' : Compatibility A} {f f' : Compatibility B} (h : e.Eqv e') (h' : f.Eqv f') : (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem reflect_eqv_identity {e : Compatibility A} (h : e.IsBasis2) : e.reflect2.IsBasis2 :=
    eqv_trans (eqv_reflect h) Compatibility.identity_reflect_eqv_identity

theorem pair_ex_eq_of_eqv (hG : 0 < G) {t t' u u' : Compatibility A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (pair2 s t u).ex F G = (pair2 s t' u').ex F G :=
  le_antisymm ((pair_mono ht.1 hu.1).ex_le F hG) ((pair_mono ht.2 hu.2).ex_le F hG)

theorem matrix_ex_eq_of_eqv (hG : 0 < G) {b b' : κ → Compatibility A} {a a' : ι → Compatibility A} (hb : ∀ k, (b k).Eqv (b' k))
    (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) : (matrixPair s b a m).ex F G = (matrixPair s b' a' m).ex F G :=
  le_antisymm ((matrix_pair_mono (fun k => (hb k).1) (fun i => (ha i).1) m).ex_le F hG)
    ((matrix_pair_mono (fun k => (hb k).2) (fun i => (ha i).2) m).ex_le F hG)

theorem pair_ex_swap_of_mirror (hm : IsVerticalReflection F F') (t u : Compatibility A) : (pair2 s t u.reflect2).ex F G =
    (pair2 s u t.reflect2).ex F' G := by
  rw [← ex_unit_matrix_eq_pair, ← ex_unit_matrix_eq_pair, ex_matrix_pair_reflect_transpose hm, Matrix.transpose_one]
  simp only [reflect_reflect2]

theorem pair_ex_le_identity_of_nonpos (hG : 0 < G) {τ : Compatibility A} (hτ : τ.auxiliary_structure_of_components F ≤
    0) (u : Compatibility A) :
    (pair2 s τ u).ex F G ≤ (pair2 s (Compatibility.basis2 A) u).ex F G := by
  have hShiftEx : ((pair2 0 τ (Compatibility.basis2 A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold WeightedTensor.ex
    split_ifs with h
    · exact zero_le_one
    · rw [WeightedTensor.value_shift F (pair2 0 τ (Compatibility.basis2 A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  refine ((pair_reaches_product_zero_shift s τ u).ex_le F hG).trans ?_
  rw [WeightedTensor.ex_mul]
  exact mul_le_of_le_one_right (WeightedTensor.ex_nonneg F G _) hShiftEx

theorem tendsto_snd_product_ultrafilter {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (ultrafilterProd 𝒟 𝒱 : Filter (D × S)) 𝒱 :=
  fun _ hp => eventually_ultrafilterProd_iff.2 (Eventually.of_forall fun _ => hp)

theorem nat_hyperfilter_le_atTop : (hyperUltrafilter : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable {C R : Type} (r : TaggedMatrixRank C R)

theorem reflected_one_zero_tags (c : C) (k : R) : r.reflect2.one2 ⟨c, 0⟩ ⟨k, 0⟩ = r.one2 ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp only [OrderedMatrixRank.one2, OrderedMatrixRank.dual_rank_apply, Matrix.transpose_one, Function.comp_def, Tag.neg2, neg_zero]

end AuxiliaryTheory.PlanarValuation.PartitionPathLevels
