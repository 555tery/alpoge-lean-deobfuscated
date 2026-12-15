/- Reading edition
Characterizes uniformity of pairs and finite families through independence, proves
independence from disjoint coordinate sets, and shows how transformations preserve
probability laws.
-/

module

public import P.PrimeCoordinates.L.LocalityOfRandomVariables

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable {Γ Δ Θ : Type}

theorem coordinate_restriction_nondegenerate (I : Finset CoordSlot) : Uniform2 (restrictTo I) := by
  refine ⟨Locality.loc_restrict I, fun c => ?_⟩
  rw [← Locality.map_restrict_singleton I c, map_measureReal_apply (Locality.measurable_restrict I) MeasurableSet.of_discrete]
  rfl

theorem Uniform2.rename2 [Fintype Γ] {E : SampleDomain → Γ} (h : Uniform2 E) (g : RenamingGroup) : Uniform2 (rename2 g E) :=
  ⟨h.1.rename2 g, fun c => (prob_rename g (h.1.comp (· = c))).trans (h.2 c)⟩

theorem Uniform2.comp [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (h : Uniform2 E) {f : Γ → Δ} (hf : isBalancedMap f) :
    Uniform2 (f ∘ E) := by
  classical
  refine ⟨h.1.comp f, fun c => (Locality.prob_uniform_pred h (f · = c)).trans ?_⟩
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E 0⟩).ne'
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  rw [FiniteEntropy.prob, div_eq_div_iff hΓ hΔ, one_mul, ← hf c, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uniform_fibers_equiv [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : isBalancedMap e := fun c => by
  have : Unique {a // e a = c} :=
    ⟨⟨⟨e.symm c, e.apply_symm_apply c⟩⟩, fun a => Subtype.ext (e.eq_symm_apply.2 a.2)⟩
  rw [Nat.card_unique, one_mul, Fintype.card_congr e]

theorem uniform_fibers_surjective_add_hom [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : isBalancedMap f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

namespace Locality
theorem nondegenerate_comp_equiv [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (h : Uniform2 E) (e : Γ ≃ Δ) :
    Uniform2 fun ω => e (E ω) :=
  h.comp (uniform_fibers_equiv e)

theorem prob_and_eq_mul_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    prob (fun ω => P (Z ω) ∧ Q (Z' ω)) = prob (fun ω => P (Z ω)) * prob fun ω => Q (Z' ω) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_range h.1
  obtain ⟨t, ht⟩ := exists_finset_range h.2.1
  rw [prob_pred_eq_sum (h.1.pair2 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t) fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩,
    prob_pred_eq_sum h.1 P hs, prob_pred_eq_sum h.2.1 Q ht, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product]
  refine Finset.sum_congr (by congr) fun x _ => ?_
  rw [← h.2.2]
  exact prob_congr fun ω => Prod.ext_iff

theorem factors_through_self (Z : SampleDomain → Γ) : determinedBy Z Z := fun _ _ e => e
theorem fst_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z (pair2 Z Z') :=
    fun _ _ e => congrArg Prod.fst e
theorem snd_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z' (pair2 Z Z') :=
    fun _ _ e => congrArg Prod.snd e

theorem nondegenerate_fst_of_pair [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} {E' : SampleDomain →
    Δ} (h : Uniform2 (pair2 E E')) : Uniform2 E := by
  refine ⟨h.1.of_determined (fst_factors_through_pair E E'), fun c => ?_⟩
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E' 0⟩).ne'
  rw [← sum_prob_eq_and_eq_prob (h.1.of_determined (snd_factors_through_pair E E')) (A := fun ω => E ω =
      c) (h.1.comp (·.1 = c)) (s := Finset.univ)
    fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun z _ => (prob_congr fun ω => and_comm.trans Prod.ext_iff.symm).trans (h.2 (c, z)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_one_div,
    div_mul_cancel_right₀ hΔ, one_div]

theorem nondegenerate_snd_of_pair [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} {E' : SampleDomain →
    Δ} (h : Uniform2 (pair2 E E')) : Uniform2 E' :=
  nondegenerate_fst_of_pair (nondegenerate_comp_equiv h (Equiv.prodComm Γ Δ))
end Locality

theorem nondegenerate_pair_iff [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} {E' : SampleDomain → Δ} :
    Uniform2 (pair2 E E') ↔ Uniform2 E ∧ Uniform2 E' ∧ Indep E E' := by
  have card : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  constructor
  · intro h
    have h₁ := Locality.nondegenerate_fst_of_pair h
    have h₂ := Locality.nondegenerate_snd_of_pair h
    refine ⟨h₁, h₂, h₁.1, h₂.1, fun c z => ?_⟩
    rw [h₁.2, h₂.2, ← card, ← h.2 (c, z)]
    exact Locality.prob_congr fun ω => (Prod.mk_inj).symm
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁.1.pair2 h₂.1, fun c => ?_⟩
    rw [card, ← h₁.2 c.1, ← h₂.2 c.2, ← h.2.2]
    exact Locality.prob_congr fun ω => Prod.ext_iff

theorem nondegenerate_family_iff {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, SampleDomain → Γ α} : Uniform2 (fun ω α => E α ω) ↔ (∀ α, Uniform2 (E α)) ∧ mutuallyIndep E := by
  have card : (1 : ℝ) / Fintype.card (∀ α, Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by simp
  constructor
  · intro h
    have h₁ : ∀ α, Uniform2 (E α) := fun α => Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_comp_equiv h
        (Equiv.piSplitAt α Γ))
    refine ⟨h₁, fun α => (h₁ α).1, fun c => ?_⟩
    rw [Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← card, ← h.2 c]
    exact Locality.prob_congr fun ω => funext_iff.symm
  · rintro ⟨h₁, h⟩
    refine ⟨Loc.stack h.1, fun c => ?_⟩
    rw [card, ← Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← h.2]
    exact Locality.prob_congr fun ω => funext_iff

theorem Indep.symm {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [mul_comm, ← h.2.2]; exact Locality.prob_congr fun ω => and_comm⟩

theorem Indep.rename2 {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') (g : RenamingGroup) :
    Indep (rename2 g Z) (rename2 g Z') := by
  refine ⟨h.1.rename2 g, h.2.1.rename2 g, fun c z => ?_⟩
  have e := prob_rename g ((h.1.pair2 h.2.1).comp fun x => x.1 = c ∧ x.2 = z)
  have e₁ := prob_rename g (h.1.comp (· = c))
  have e₂ := prob_rename g (h.2.1.comp (· = z))
  exact e.trans ((h.2.2 c z).trans (congrArg₂ (· * ·) e₁ e₂).symm)

theorem Indep.mono {Γ' Δ' : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Y : SampleDomain →
    Γ'} {Y' : SampleDomain → Δ'} (h : Indep Z Z')
    (hY : determinedBy Y Z) (hY' : determinedBy Y' Z') : Indep Y Y' := by
  refine ⟨h.1.of_determined hY, h.2.1.of_determined hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := Locality.exists_pred_of_determined (Z := Z) (A := fun ω => Y ω = c) fun ω ω' e => congrArg (· = c) (hY ω ω' e)
  obtain ⟨Q, hQ⟩ := Locality.exists_pred_of_determined (Z := Z') (A := fun ω => Y' ω = z) fun ω ω' e => congrArg (· = z) (hY' ω ω' e)
  rw [hP, hQ, ← Locality.prob_and_eq_mul_of_indep h]
  exact Locality.prob_congr fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem indep_of_disjoint_supports {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {I I' : Finset CoordSlot} (h :
    DependsOn Z (I : Set CoordSlot))
    (h' : DependsOn Z' (I' : Set CoordSlot)) (hd : Disjoint I I') : Indep Z Z' :=
  ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => Locality.prob_and_of_disjoint (Locality.dependsOn_of_determined h (Locality.determined_comp Z (· = c)))
    (Locality.dependsOn_of_determined h' (Locality.determined_comp Z' (· = z))) hd⟩

theorem Indep.box_assoc2 {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} {Z₃ : SampleDomain →
    Θ} (h : Indep Z₁ (pair2 Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep (pair2 Z₁ Z₂) Z₃ ∧ Indep Z₂ (pair2 Z₁ Z₃) := by
  have all : ∀ a b c, prob (fun ω => Z₁ ω = a ∧ pair2 Z₂ Z₃ ω = (b, c)) =
      prob (fun ω => Z₁ ω = a) * (prob (fun ω => Z₂ ω = b) * prob fun ω => Z₃ ω = c) := fun a b c => by
    rw [h.2.2, ← h'.2.2]
    exact congrArg _ (Locality.prob_congr fun ω => Prod.ext_iff)
  have h₂ := h.mono (Locality.factors_through_self Z₁) (Locality.fst_factors_through_pair Z₂ Z₃)
  have h₃ := h.mono (Locality.factors_through_self Z₁) (Locality.snd_factors_through_pair Z₂ Z₃)
  refine ⟨⟨h.1.pair2 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩, h'.1, h.1.pair2 h'.2.1, fun b ⟨a, c⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₂.2.2, mul_assoc, ← all]
    exact Locality.prob_congr fun ω => and_assoc
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₃.2.2, mul_left_comm, ← all]
    exact Locality.prob_congr fun ω => and_left_comm

theorem Indep.shearMatrix [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    Uniform2 (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have loc : Loc fun ω => e (Z ω) (E ω) := (h.1.pair2 h.2.1).comp fun x => e x.2 x.1
  have hJointEq : ∀ c z, prob (fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) = 1 / Fintype.card Γ * prob fun ω => Z ω = z := by
    intro c z
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact Locality.prob_congr fun ω => and_congr_left fun hz => by rw [hz, Equiv.eq_symm_apply]
  have hNondeg : Uniform2 fun ω => e (Z ω) (E ω) := by
    refine ⟨loc, fun c => ?_⟩
    obtain ⟨s, hs⟩ := Locality.exists_finset_range h.2.1
    rw [← Locality.sum_prob_eq_and_eq_prob h.2.1 (A := fun ω => e (Z ω) (E ω) = c) (loc.comp (· = c)) fun ω _ => hs ω,
      Finset.sum_congr rfl fun z _ => (Locality.prob_congr fun ω => and_comm).trans (hJointEq c z),
      ← Finset.mul_sum, Locality.sum_projections_eq_self h.2.1 hs, mul_one]
  exact ⟨hNondeg, loc, h.2.1, fun c z => by rw [hJointEq, hNondeg.2]⟩

namespace Locality
theorem joint_indep_of_disjoint_supports {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} {I : σ → Finset CoordSlot}
    (h : ∀ α, DependsOn (Z α) (I α : Set CoordSlot)) (hd : Pairwise fun α β => Disjoint (I α) (I β)) : mutuallyIndep Z := by
  classical
  refine ⟨fun α => ⟨I α, h α⟩, fun c => ?_⟩
  have key : ∀ s : Finset σ, prob (fun ω => ∀ α ∈ s, Z α ω = c α) = ∏ α ∈ s, prob fun ω => Z α ω = c α := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using prob_eq_one fun _ => trivial
    | insert α s hα ih =>
      have dep : DependsOn (fun ω => ∀ β ∈ s, Z β ω = c β) ((s.biUnion I : Finset CoordSlot) : Set CoordSlot) :=
        fun ω ω' e => propext (forall₂_congr fun β hβ => by
          rw [h β fun n hn => e n (Finset.mem_biUnion.2 ⟨β, hβ, hn⟩)])
      rw [Finset.prod_insert hα, ← ih, ← prob_and_of_disjoint (dependsOn_of_determined (h α) (determined_comp _ (· = c α))) dep
        ((Finset.disjoint_biUnion_right ..).2 fun β hβ => hd fun e => hα (e ▸ hβ))]
      exact prob_congr fun ω => Finset.forall_mem_insert ..
  simpa using key Finset.univ

theorem same_law_of_action {Z : SampleDomain → Γ} (h : Loc Z) (g : RenamingGroup) : ApproxEqualJointLaws
    (rename2 g Z) Z := fun c => prob_rename g (h.comp (· = c))

theorem same_law_of_nondegenerate [Fintype Γ] {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') : ApproxEqualJointLaws E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm

theorem same_law_pair_of_indep {Z Y : SampleDomain → Γ} {Z' Y' : SampleDomain → Δ} (h : Indep Z Z') (h' :
    Indep Y Y') (l : ApproxEqualJointLaws Z Y)
    (l' : ApproxEqualJointLaws Z' Y') : ApproxEqualJointLaws (pair2 Z Z') (pair2 Y Y') := fun ⟨c, z⟩ => by
  simp only [Prod.mk.injEq]
  rw [h.2.2, h'.2.2, l, l']
end Locality

end AuxiliaryTheory.PrimeCoordinates
