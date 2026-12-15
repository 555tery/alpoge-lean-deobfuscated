/- Reading edition
Defines when subspaces of two interval models arising from rank realizations with equal
ranks correspond, and proves this correspondence is preserved by lattice operations,
spans, jumps and generation.
-/

module

public import P.Auxiliary.I.IntervalModelReadDimensions

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.ProductRank
open SubmoduleModel.Sub RankRealization

variable {C R : Type} {r r' : TaggedMatrixRank C R} {ρ : RankRealization r} {ρ' : RankRealization r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def MutuallyComparable (k₀ : Tag R) (W : IntervalDimensionModel ρ.M A B) (W' : IntervalDimensionModel ρ'.M A' B')
    (ι : Type) [Fintype ι] (S : W.N.Sub ι)
    (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', CorrespondingSubmodules ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem low_unit_eq2 (ρ : RankRealization r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ :=
  le_antisymm (low_le ρ (fun _ : Unit => k₀) ()) (Finset.le_inf fun _ _ => le_rfl)

variable {W : IntervalDimensionModel ρ.M A B} {W' : IntervalDimensionModel ρ'.M A' B'}

namespace MutuallyComparable

theorem mass_eq (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      r'.N b a m = r.N b a m) {S S' T T'} (h : MutuallyComparable k₀ W W' ι S S') (h₀ : MutuallyComparable k₀ W W' ι T T') :
    W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hYPrimeLe, rfl⟩ := h₀
  rw [W.rel_read_eq ι _ _ h₁ h₂ h₃ h₄, W'.rel_read_eq ι _ _ h₁' h₂' h₃' hYPrimeLe,
    CorrespondingSubmodules.rel_eq_of_mem_graphClosure (c := 1) (fun b a m => by rw [hN, one_mul]) hX hY, ENNReal.coe_one, one_mul]

theorem sup2 {S S' T T'} (h : MutuallyComparable k₀ W W' ι S S') (h₀ : MutuallyComparable k₀ W W' ι T T') :
    MutuallyComparable k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hYPrimeLe, rfl⟩ := h₀
  exact ⟨X ⊔ Y, X' ⊔ Y', hX.sup hY, ⟨le_sup_of_le_left h₁, sup_le h₂ h₄, W.read_inf ι _ _ h₁ h₂ h₃ h₄⟩,
    le_sup_of_le_left h₁', sup_le h₂' hYPrimeLe, W'.read_inf ι _ _ h₁' h₂' h₃' hYPrimeLe⟩

theorem inf2 {S S' T T'} (h : MutuallyComparable k₀ W W' ι S S') (h₀ : MutuallyComparable k₀ W W' ι T T') :
    MutuallyComparable k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hYPrimeLe, rfl⟩ := h₀
  exact ⟨X ⊓ Y, X' ⊓ Y', hX.inf hY, ⟨le_inf h₁ h₃, inf_le_of_left_le h₂, W.read_inf_eq ι _ _ h₁ h₂ h₃ h₄⟩,
    le_inf h₁' h₃', inf_le_of_left_le h₂', W'.read_inf_eq ι _ _ h₁' h₂' h₃' hYPrimeLe⟩
end MutuallyComparable

structure SharedIntervalData (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace SharedIntervalData
variable {c₀ : Tag C} (L : SharedIntervalData c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : MutuallyComparable k₀ W W' ι S S') : MutuallyComparable k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  have hc := hX.map t
  rw [low_unit_eq2, low_unit_eq2, ← L.hB, ← L.hB'] at hc
  exact ⟨_, _, hc, ⟨le_sup_right, sup_le ((map_mono2 t h₂).trans (map_pow_le t A)) (pow_mono L.le),
    W.read_map t X h₁ h₂⟩, le_sup_right, sup_le ((map_mono2 t h₂').trans (map_pow_le t A')) (pow_mono L.le'),
    W'.read_map t X' h₁' h₂'⟩

theorem top_unit : MutuallyComparable k₀ W W' Unit ⊤ ⊤ := by
  have hc := CorrespondingSubmodules.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀) (Empty.elim : Empty → _)
    (1 : Matrix Unit Unit ℚ) 0 (1 : Matrix Unit Unit ℚ)
  have e : ∀ {s : TaggedMatrixRank C R} (σ : RankRealization s), σ.U ∘ (fun _ : Unit => c₀) = fun _ => σ.U c₀ := fun _ => rfl
  simp only [cutOut_of_isEmpty, inf_top_eq, SubmoduleModel.Sub.map_one2, low_unit_eq2, pow_unit, e, span_one,
      row_constraints_one_const2] at hc
  rw [← L.hA, ← L.hA'] at hc
  exact ⟨_, _, hc, ⟨(pow_unit B).le.trans L.le, (pow_unit A).ge, (congrArg _ (pow_unit A).symm).trans (W.read_pow_top _)⟩,
    (pow_unit B').le.trans L.le', (pow_unit A').ge, (congrArg _ (pow_unit A').symm).trans (W'.read_pow_top _)⟩

theorem map_const_bot (ι : Type) [Fintype ι] : MutuallyComparable k₀ W W' ι ⊥ ⊥ := by
  have h := L.map (W := W) (W' := W') (0 : Matrix ι Unit ℚ) L.top_unit
  have e : ∀ (M : SubmoduleModel.{0} ℚ), (⊤ : M.Sub Unit).map (0 : Matrix ι Unit ℚ) = ⊥ := fun M =>
    le_bot_iff.1 (map_le_iff_le_comap3.2 (comap_zero2 _).ge)
  rwa [e, e] at h

theorem finset_sup3 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, MutuallyComparable k₀ W W' ι (S j) (S' j)) : MutuallyComparable k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.map_const_bot ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).sup2 ih

theorem span2 (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, MutuallyComparable k₀ W W' Unit (U i) (U' i)) : MutuallyComparable k₀ W W' μ (span2 q U) (span2 q U') :=
  L.finset_sup3 univ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : MutuallyComparable k₀ W W' ι ⊤ ⊤ := by
  classical
  have h := L.span2 (W := W) (W' := W') (1 : Matrix ι ι ℚ) fun _ => L.top_unit
  rwa [span_one, span_one, row_constraints_one_const2, row_constraints_one_const2, pow_top, pow_top] at h

theorem comap2 (t : Matrix κ ι ℚ) {T T'} (h : MutuallyComparable k₀ W W' κ T T') : MutuallyComparable k₀ W W' ι
    (T.comap2 t) (T'.comap2 t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, e⟩, h₁', h₂', e'⟩ := L.top (W := W) (W' := W') ι
  obtain rfl : X = pow ι A := h₂.antisymm (ρ.M.strict (by
    rw [← W.rel_read_eq ι _ _ (pow_mono L.le) le_rfl h₁ h₂, e]; exact W.N.rel_eq_zero_of_le le_top))
  obtain rfl : X' = pow ι A' := h₂'.antisymm (ρ'.M.strict (by
    rw [← W'.rel_read_eq ι _ _ (pow_mono L.le') le_rfl h₁' h₂', e']; exact W'.N.rel_eq_zero_of_le le_top))
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', hYPrimeLe, rfl⟩ := h
  exact ⟨_, _, hX.comap t hY,
    ⟨le_inf h₁ (map_le_iff_le_comap3.1 ((map_pow_le t B).trans h₃)), inf_le_left, W.read_comap t Y h₃ h₄⟩,
    le_inf h₁' (map_le_iff_le_comap3.1 ((map_pow_le t B').trans h₃')), inf_le_left, W'.read_comap t Y' h₃' hYPrimeLe⟩

theorem finset_inf2 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, MutuallyComparable k₀ W W' ι (S j) (S' j)) : MutuallyComparable k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).inf2 ih

theorem importedIteratedJumpAckermannBound (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, MutuallyComparable k₀ W W' Unit (K k) (K' k)) : MutuallyComparable k₀ W W' μ
        (importedIteratedJumpAckermannBound p K) (importedIteratedJumpAckermannBound p K') :=
  L.finset_inf2 univ fun k => L.comap2 _ (h k)

theorem vectorTimesRow {S S' T T'} (hS : MutuallyComparable k₀ W W' ι S S') (hT : MutuallyComparable k₀ W W' κ T T') :
    MutuallyComparable k₀ W W' (ι × κ) (S.vectorTimesRow T) (S'.vectorTimesRow T') := by
  rw [product_eq_left_inf_right, product_eq_left_inf_right]
  exact (L.finset_inf2 univ fun _ => L.comap2 _ hS).inf2 (L.finset_inf2 univ fun _ => L.comap2 _ hT)

theorem mass_eq {S S'} (h : MutuallyComparable k₀ W W' ι S S') : FiniteRankModel.size2 S = FiniteRankModel.size2 S' := by
  rw [FiniteRankModel.size2, FiniteRankModel.size2, h.mass_eq L.hN (L.map_const_bot ι)]

theorem exists_generated_comparable {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', MutuallyComparable k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : BasicGenerated 𝒰 ι S) :
    ∃ S', MutuallyComparable k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit), (∀ k, Q (U' k)) ∧
      ((∃ q, S' = PlanarValuation.span2 q U') ∨ ∃ p, S' = PlanarValuation.importedIteratedJumpAckermannBound p U') := by
  obtain ⟨κ, _, U, hU, hFamilyProperty⟩ := basic_generated_sum_or_preimage hS
  have : ∀ k, ∃ U', MutuallyComparable k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    · exact h𝒰 _ h
    · exact ⟨⊤, h ▸ L.top_unit, ht⟩
    · exact ⟨⊥, h ▸ L.map_const_bot Unit, hb⟩
  choose U' hU' hQ using this
  rcases hFamilyProperty with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, L.span2 q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩
  · exact ⟨_, L.importedIteratedJumpAckermannBound p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩
end SharedIntervalData

theorem K_le_cut_out_le_sup (ρ : RankRealization r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.cut2 k₀ γ c b ∧ ρ.cut2 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ :=
  ⟨(ρ.isGLB_ray_cut k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right,
    (ρ.isGLB_ray_cut k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero]⟩⟩

theorem SharedIntervalData.cut2 {γ : ℝ → C} {c : ℝ} (L : SharedIntervalData ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    MutuallyComparable k₀ W W' Unit (W.read Unit (ρ.cut2 k₀ γ c b)) (W'.read Unit (ρ'.cut2 k₀ γ c b)) := by
  refine ⟨_, _, ρ.ray_cuts_correspond ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;> rw [pow_unit]
  · rw [L.hB]; exact (K_le_cut_out_le_sup ρ k₀ γ c b).1
  · rw [L.hA]; exact (K_le_cut_out_le_sup ρ k₀ γ c b).2
  · rw [L.hB']; exact (K_le_cut_out_le_sup ρ' k₀ γ c b).1
  · rw [L.hA']; exact (K_le_cut_out_le_sup ρ' k₀ γ c b).2

end AuxiliaryTheory.PlanarValuation.ProductRank
