/- Reading edition
Constructs lifts of derivations across independent differential extensions, proves
compatibility with Lie brackets, and describes the complementary coordinate derivations.
-/

module
public import P.Vojta.C.ContactFrameAtlasStatements
public import P.Vojta.C.CutWeightAndSizedElementBasics

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.V.AbcCriteria
open Fintype (card)

namespace DerivationFrameExtensionReduction

section Bracket
variable {K : Type} [Field K] [CharZero K]

theorem sum_derivation_apply8 {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K) (x : K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

theorem lie_smul_left_derivation (f : K) (a b : Derivation ℚ K K) : ⁅f • a, b⁆ = f • ⁅a, b⁆ - b f • a := by
  ext x
  simp [Derivation.commutator_apply]
  ring

theorem lie_smul_right_derivation (f : K) (a b : Derivation ℚ K K) : ⁅a, f • b⁆ = f • ⁅a, b⁆ + a f • b := by
  ext x
  simp [Derivation.commutator_apply]

theorem bracket_closed_span_of_generators {ι : Type} (g : ι → Derivation ℚ K K)
    (h : ∀ a b, ⁅g a, g b⁆ ∈ Submodule.span K (Set.range g)) :
    IsLieClosed (Submodule.span K (Set.range g)) := by
  set W := Submodule.span K (Set.range g)
  have gen : ∀ a, ∀ y ∈ W, ⁅g a, y⁆ ∈ W := by
    intro a y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, rfl⟩ := hy; exact h a b
    | zero => simp
    | add y z _ _ hy hz => rw [lie_add]; exact W.add_mem hy hz
    | smul c y hy ih => rw [lie_smul_right_derivation]; exact W.add_mem (W.smul_mem _ ih) (W.smul_mem _ hy)
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact gen a y hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_lie]; exact W.add_mem hx hz
  | smul c x hx ih => rw [lie_smul_left_derivation]; exact W.sub_mem (W.smul_mem _ ih) (W.smul_mem _ hx)

end Bracket

theorem exists_embedding_complement {s s' : ℕ} (e : Fin s ↪ Fin s') : ∃ c : Fin (s' - s) → Fin s', Function.Injective c ∧
    (∀ m, c m ∉ Set.range e) ∧ ∀ l ∉ Set.range e, ∃ m, c m = l := by
  classical
  let S : Finset (Fin s') := (Finset.univ.map e)ᶜ
  have hS : S.card = s' - s := by simp [S, Finset.card_compl]
  let σ := S.equivFinOfCardEq hS
  refine ⟨fun m => (σ.symm m).1, fun m m' hm => σ.symm.injective (Subtype.ext hm), fun m => ?_, fun l hl => ?_⟩
  · have := (σ.symm m).2
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists] at this
    rintro ⟨k, hk⟩
    exact this k hk
  · refine ⟨σ ⟨l, ?_⟩, by simp⟩
    simp only [S, Finset.mem_compl, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact fun k hk => hl ⟨k, hk⟩

variable (hInput52 : GermBasicProperties)
include hInput52

theorem derivation_ext_on_coordinates (𝒢 : Germ ℚ) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) : d = d' := by
  rw [(hInput52 ℚ 𝒢 0 0 0).2.2.1 d, (hInput52 ℚ 𝒢 0 0 0).2.2.1 d']
  simp only [h]

theorem top_le_span_coordinate_derivations (𝒢 : Germ ℚ) : ⊤ ≤ Submodule.span 𝒢.K (Set.range 𝒢.D) := fun d _ => by
  rw [(hInput52 ℚ 𝒢 0 0 0).2.2.1 d]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def derivationBasis2 (𝒢 : Germ ℚ) : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) :=
  Module.Basis.mk ((hInput52 ℚ 𝒢 0 2 0).2.1 le_rfl).1.1 (top_le_span_coordinate_derivations hInput52 𝒢)

theorem finrank_derivations_eq_dim (𝒢 : Germ ℚ) : Module.finrank 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) = 𝒢.s := by
  rw [Module.finrank_eq_card_basis (derivationBasis2 hInput52 𝒢), Fintype.card_fin]

omit hInput52 in
def lift {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.Extension3 𝒢') (d : Derivation ℚ 𝒢.K 𝒢.K) : Derivation ℚ 𝒢'.K 𝒢'.K :=
  ∑ k, ε.j (d (𝒢.T k)) • 𝒢'.D (ε.e k)

variable {𝒢 𝒢' : Germ ℚ} (ε : 𝒢.Extension3 𝒢')

omit hInput52 in
theorem lift_apply_embedded_coord (d : Derivation ℚ 𝒢.K 𝒢.K) (k : Fin 𝒢.s) : lift ε d (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k)) := by
  simp [lift, 𝒢'.dual, ε.e.injective.eq_iff]

omit hInput52 in
theorem lift_apply_complement_coord (d : Derivation ℚ 𝒢.K 𝒢.K) {l : Fin 𝒢'.s} (hl : l ∉ Set.range ε.e) :
    lift ε d (𝒢'.T l) = 0 := by
  rw [lift, sum_derivation_apply8]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp [𝒢'.dual, show ε.e k ≠ l from fun h => hl ⟨k, h⟩]

omit hInput52 in
theorem lift_coord_mem_weighted_simplex (el : GermEmbeddingBase) {X L : ℕ} (hX : 1 ≤ X) {d : Derivation ℚ 𝒢.K 𝒢.K}
    (h : ∀ k, 𝒢.weightedSimplex X L (d (𝒢.T k))) (l : Fin 𝒢'.s) : 𝒢'.weightedSimplex X L (lift ε d (𝒢'.T l)) := by
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [lift_apply_embedded_coord]
    exact el.1 ℚ ℚ 𝒢 𝒢' ε X L _ (h k)
  · rw [lift_apply_complement_coord ε d hl]
    exact CutWeightBasics.weighted_simplex_zero hX

theorem lift_apply_field_embedding (d : Derivation ℚ 𝒢.K 𝒢.K) (x : 𝒢.K) : lift ε d (ε.j x) = ε.j (d x) := by
  conv_rhs => rw [(hInput52 ℚ 𝒢 0 0 0).2.2.1 d]
  simp [lift, (ε.deriv x).1, map_sum]

theorem eq_lift_of_coord_values (d : Derivation ℚ 𝒢.K 𝒢.K) (d' : Derivation ℚ 𝒢'.K 𝒢'.K)
    (h₁ : ∀ k, d' (𝒢'.T (ε.e k)) = ε.j (d (𝒢.T k))) (h₂ : ∀ l ∉ Set.range ε.e, d' (𝒢'.T l) = 0) : d' = lift ε d := by
  refine derivation_ext_on_coordinates hInput52 𝒢' fun l => ?_
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [h₁, lift_apply_embedded_coord]
  · rw [h₂ l hl, lift_apply_complement_coord ε d hl]

theorem lift_sum_smul {α : Type} [Fintype α] (p : α → 𝒢.K) (w : α → Derivation ℚ 𝒢.K 𝒢.K) :
    lift ε (∑ a, p a • w a) = ∑ a, ε.j (p a) • lift ε (w a) := by
  refine (eq_lift_of_coord_values hInput52 ε _ _ (fun k => ?_) fun l hl => ?_).symm
  · simp [lift_apply_embedded_coord, map_sum]
  · simp [lift_apply_complement_coord ε _ hl]

theorem lie_lift_eq_lift_lie (d₁ d₂ : Derivation ℚ 𝒢.K 𝒢.K) : ⁅lift ε d₁, lift ε d₂⁆ = lift ε ⁅d₁, d₂⁆ := by
  refine eq_lift_of_coord_values hInput52 ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [Derivation.commutator_apply, Derivation.commutator_apply, lift_apply_embedded_coord, lift_apply_embedded_coord, lift_apply_field_embedding hInput52,
      lift_apply_field_embedding hInput52, map_sub]
  · rw [Derivation.commutator_apply, lift_apply_complement_coord ε _ hl, lift_apply_complement_coord ε _ hl, map_zero, map_zero,
      sub_zero]

omit hInput52 in
theorem derivation_apply_dual_coord_eq_zero (d : Derivation ℚ 𝒢'.K 𝒢'.K) (k l : Fin 𝒢'.s) : d (𝒢'.D k (𝒢'.T l)) = 0 := by
  rw [𝒢'.dual]
  split_ifs
  · exact d.map_one_eq_zero
  · exact map_zero d

theorem lie_lift_complement_eq_zero (d : Derivation ℚ 𝒢.K 𝒢.K) {m : Fin 𝒢'.s} (hm : m ∉ Set.range ε.e) :
    ⁅lift ε d, 𝒢'.D m⁆ = 0 := by
  refine derivation_ext_on_coordinates hInput52 𝒢' fun l => ?_
  rw [Derivation.commutator_apply, derivation_apply_dual_coord_eq_zero, Derivation.zero_apply]
  by_cases hl : l ∈ Set.range ε.e
  · obtain ⟨k, rfl⟩ := hl
    rw [lift_apply_embedded_coord, (ε.deriv _).2 m hm, sub_zero]
  · rw [lift_apply_complement_coord ε d hl, map_zero, sub_zero]

theorem lie_coordinate_derivations_eq_zero (k m : Fin 𝒢'.s) : ⁅𝒢'.D k, 𝒢'.D m⁆ = 0 :=
  derivation_ext_on_coordinates hInput52 𝒢' fun l => by
    rw [Derivation.commutator_apply, derivation_apply_dual_coord_eq_zero, derivation_apply_dual_coord_eq_zero, sub_zero, Derivation.zero_apply]

theorem embedded_derivation_eq_lift (i : Fin 𝒢.s) : 𝒢'.D (ε.e i) = lift ε (𝒢.D i) := by
  refine eq_lift_of_coord_values hInput52 ε _ _ (fun k => ?_) fun l hl => ?_
  · rw [𝒢'.dual, 𝒢.dual]
    by_cases h : i = k
    · subst h
      simp
    · simp [h, ε.e.injective.ne h]
  · simp [𝒢'.dual, show ε.e i ≠ l from fun h => hl ⟨i, h⟩]

end DerivationFrameExtensionReduction

open DerivationFrameExtensionReduction in
theorem assemble_derivation_lift_extension : DerivationFrameExtensionReduction := by
  intro hInput52 el 𝒢 𝒢' ε X L κ β _ _ v u hX hb
  obtain ⟨c, of_injective3, hCSpec7, hCBound10⟩ := exists_embedding_complement ε.e
  have hle : 𝒢.s ≤ 𝒢'.s := by simpa using Fintype.card_le_of_embedding ε.e
  let v' : κ ⊕ Fin (𝒢'.s - 𝒢.s) → Derivation ℚ 𝒢'.K 𝒢'.K := Sum.elim (fun i => lift ε (v i)) fun m => 𝒢'.D (c m)
  let u' : β → Derivation ℚ 𝒢'.K 𝒢'.K := fun b => lift ε (u b)
  refine ⟨𝒢'.s - 𝒢.s, v', u', ⟨⟨?_, ?_⟩, ?_⟩, fun x => ⟨fun i => lift_apply_field_embedding hInput52 ε _ x,
    fun m => (ε.deriv x).2 _ (hCSpec7 m), fun i => lift_apply_field_embedding hInput52 ε _ x⟩, fun hinv => ?_⟩
  · have : FiniteDimensional 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis (derivationBasis2 hInput52 𝒢)
    have htop : Submodule.span 𝒢.K (Set.range (Sum.elim v u)) = ⊤ :=
      hb.1.1.span_eq_top_of_card_eq_finrank' (by rw [finrank_derivations_eq_dim hInput52, Fintype.card_sum, hb.2])
    refine linearIndependent_of_top_le_span_of_card_eq_finrank
      ((top_le_span_coordinate_derivations hInput52 𝒢').trans (Submodule.span_le.2 ?_)) ?_
    · rintro _ ⟨l, rfl⟩
      by_cases hl : l ∈ Set.range ε.e
      · obtain ⟨i, rfl⟩ := hl
        have hi : 𝒢.D i ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) := htop ▸ Submodule.mem_top
        obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hi
        rw [embedded_derivation_eq_lift hInput52 ε, ← hp, lift_sum_smul hInput52 ε]
        refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rcases a with i' | b'
        · exact ⟨.inl (.inl i'), rfl⟩
        · exact ⟨.inr b', rfl⟩
      · obtain ⟨m, rfl⟩ := hCBound10 l hl
        exact Submodule.subset_span ⟨.inl (.inr m), rfl⟩
    · rw [finrank_derivations_eq_dim hInput52]
      simp only [Fintype.card_sum, Fintype.card_fin]
      have := hb.2
      omega
  · rintro ((i | m) | b) l
    · exact lift_coord_mem_weighted_simplex ε el (by omega) (fun k => hb.1.2 (.inl i) k) l
    · exact ((hInput52 ℚ 𝒢' 0 X L).2.1 hX).1.2 (c m) l
    · exact lift_coord_mem_weighted_simplex ε el (by omega) (fun k => hb.1.2 (.inr b) k) l
  · simp only [Fintype.card_sum, Fintype.card_fin]
    have := hb.2
    omega
  · refine bracket_closed_span_of_generators v' fun a b => ?_
    rcases a with i | m <;> rcases b with i' | m'
    · obtain ⟨p, hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (hinv _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨i', rfl⟩))
      change ⁅lift ε (v i), lift ε (v i')⁆ ∈ _
      rw [lie_lift_eq_lift_lie hInput52 ε, ← hp, lift_sum_smul hInput52 ε]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl a, rfl⟩)
    · change ⁅lift ε (v i), 𝒢'.D (c m')⁆ ∈ _
      rw [lie_lift_complement_eq_zero hInput52 ε _ (hCSpec7 m')]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), lift ε (v i')⁆ ∈ _
      rw [← lie_skew, lie_lift_complement_eq_zero hInput52 ε _ (hCSpec7 m), neg_zero]
      exact zero_mem _
    · change ⁅𝒢'.D (c m), 𝒢'.D (c m')⁆ ∈ _
      rw [lie_coordinate_derivations_eq_zero hInput52]
      exact zero_mem _

end ArithmeticCore.V.AtlasAssembly
