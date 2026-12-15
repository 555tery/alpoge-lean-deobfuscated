/- Reading edition
Defines subobjects presented by matrices over generators from a given family and shows
this class contains generators and zero and is closed under images, preimages, joins and
meets, with finite normal forms.
-/

module

public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.LinearGraph
open SubmoduleModel
universe u
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {𝒰 : Set (M.Sub Unit)}

def MatchedGenerated (𝒰 : Set (M.Sub Unit)) {ι : Type} (A : M.Sub ι) : Prop :=
  ∃ (n m : Type) (_ : Fintype n) (_ : Fintype m) (U : n → M.Sub Unit) (k : Matrix m n R)
    (p : Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ act2 M.W k x = 0 ∧ act2 M.W p x = y

private theorem sum_elim_eq_zero {α β : Type} {f : α → M.W} {g : β → M.W} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]

theorem MatchedGenerated.gen {U} (hU : U ∈ 𝒰) : MatchedGenerated 𝒰 U :=
  ⟨Unit, Empty, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => by
    simp; exact ⟨fun h _ => h, (· ())⟩⟩

theorem MatchedGenerated.map_const_bot : MatchedGenerated 𝒰 (⊥ : M.Sub ι) :=
  ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, 0, 0, (·.elim), fun y => by
    simp [eq_comm]⟩

theorem MatchedGenerated.map (t : Matrix κ ι R) {A : M.Sub ι} (h : MatchedGenerated 𝒰 A) : MatchedGenerated 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  exact ⟨n, m, inferInstance, inferInstance, U, k, t * p, hU, fun y => by
    simp [hA, arithmeticAction_mul_apply, and_assoc]⟩

theorem MatchedGenerated.comap2 (t : Matrix κ ι R) {B : M.Sub κ} (h : MatchedGenerated 𝒰 B) : MatchedGenerated 𝒰 (B.comap2 t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨n ⊕ ι, m ⊕ κ, inferInstance, inferInstance, Sum.elim U fun _ => ⊤,
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols p (-t)), selectionMatrix R Sum.inr,
    Sum.forall.2 ⟨hU, fun _ => .inr rfl⟩, fun y => ?_⟩
  simp only [Sub.mem_comap2, hB, arithmeticAction_fromRows, arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_neg_apply, add_zero,
    add_neg_eq_zero, arithmeticAction_selection_apply, sum_elim_eq_zero, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Sub.val_top, Submodule.mem_top, implies_true, and_true]
  constructor
  · rintro ⟨x, hx, hk, hp⟩
    exact ⟨Sum.elim x y, hx, ⟨hk, hp⟩, Sum.elim_comp_inr _ _⟩
  · rintro ⟨w, hw, ⟨hk, hp⟩, rfl⟩
    exact ⟨_, hw, hk, hp⟩

theorem MatchedGenerated.sup2 {A B : M.Sub ι} (h : MatchedGenerated 𝒰 A) (h' : MatchedGenerated 𝒰 B) : MatchedGenerated 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'), Matrix.fromCols p p',
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.val_sup, Submodule.mem_sup, hA, hB, arithmeticAction_fromRows, arithmeticAction_fromCols, arithmeticAction_zero_apply, add_zero,
    zero_add, sum_elim_eq_zero, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, hw, hk, rfl⟩, _, ⟨_, hw', hk', rfl⟩, rfl⟩

theorem MatchedGenerated.inf2 {A B : M.Sub ι} (h : MatchedGenerated 𝒰 A) (h' : MatchedGenerated 𝒰 B) : MatchedGenerated 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromRows (Matrix.fromCols k 0) (Matrix.fromCols 0 k'))
      (Matrix.fromCols p (-p')), Matrix.fromCols p 0, Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.val_inf, Submodule.mem_inf, hA, hB, arithmeticAction_fromRows, arithmeticAction_fromCols, arithmeticAction_zero_apply, arithmeticAction_neg_apply,
    add_zero, zero_add, add_neg_eq_zero, sum_elim_eq_zero, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', hp⟩
    exact ⟨Sum.elim x x', ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, hp.symm⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hw'⟩, ⟨⟨hk, hk'⟩, hp⟩, rfl⟩
    exact ⟨⟨_, hw, hk, rfl⟩, _, hw', hk', hp.symm⟩

theorem matched_generated_of_generated {A : M.Sub ι} (h : Generated 𝒰 ι A) : MatchedGenerated 𝒰 A := by
  induction h with
  | gen hU => exact MatchedGenerated.gen hU
  | bot => exact MatchedGenerated.map_const_bot
  | inf _ _ ha hb => exact ha.inf2 hb
  | sup _ _ ha hb => exact ha.sup2 hb
  | map t _ ha => exact ha.map t
  | comap t _ hb => exact hb.comap2 t

theorem MatchedGenerated.fin {A : M.Sub ι} (h : MatchedGenerated 𝒰 A) :
    ∃ (n m : ℕ) (U : Fin n → M.Sub Unit) (k : Matrix (Fin m) (Unit × Fin n) R)
      (p : Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.stack U ⊓ Sub.comap2 k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let e := Fintype.equivFin n
  let e' := Fintype.equivFin m
  let g : n → Unit × Fin (Fintype.card n) := fun j => ((), e j)
  refine ⟨_, _, U ∘ e.symm, selectionMatrix R e'.symm * k * selectionMatrix R g, p * selectionMatrix R g, fun j => hU _, ?_⟩
  ext y
  rw [hA, Sub.mem_map2]
  simp only [Sub.val_inf, Submodule.mem_inf, Sub.mem_pi2, Sub.mem_comap2, Sub.val_bot2,
    Submodule.mem_bot, arithmeticAction_mul_apply, arithmeticAction_selection_apply]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    exact ⟨fun q => x (e.symm q.2), ⟨fun j => hx _, by simp [g, Function.comp_def, hk]; rfl⟩,
      by simp [g, Function.comp_def]⟩
  · rintro ⟨z, ⟨hz, hk⟩, rfl⟩
    refine ⟨z ∘ g, fun j => by simpa [g] using hz (e j), funext fun j => ?_, rfl⟩
    simpa using congrFun hk (e' j)

end AuxiliaryTheory.LinearGraph
