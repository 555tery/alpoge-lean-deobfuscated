/- Reading edition
Assembles two cell assignments and a delta into a line input, shows shift invariance holds
exactly when the assignments agree, and derives translation-invariant size bounds for
scaled indicator corrections.
-/

module

public import P.Auxiliary.L.LayeredLayoutAndWirings
public import P.Auxiliary.L.LocalCircuitsWithAdvice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section
variable {𝓛 : LayeredLayout}

abbrev LineDelta (𝓛 : LayeredLayout) := BinaryVector 𝓛.T → BinaryVector (𝓛.l + 1) × Fin 𝓛.layoutScale → F

def assembleLine (δ : LineDelta 𝓛) (xl rightPoint : 𝓛.CellAssignment) : BinaryVector 𝓛.T → 𝓛.Place2 → F := fun g p =>
  p.2.elim (fun q => (if (𝓛.ε.symm g).2 0 = 0 then xl else rightPoint) (𝓛.ε ((𝓛.ε.symm g).1, p.1))
    (q, Fin.tail (𝓛.ε.symm g).2)) fun a => δ g (p.1, a)

def cmFieldPropertiesProof (δ : LineDelta 𝓛) (a : BinaryVector 𝓛.T × Fin 𝓛.layoutScale) : LatticeExpression (𝓛.l + 1) :=
  fun j => δ (𝓛.ε ((𝓛.ε.symm a.1).1, j)) ((𝓛.ε.symm a.1).2, a.2)

lemma wireValue_assembleLine (δ : LineDelta 𝓛) (xl rightPoint : 𝓛.CellAssignment) : (fun a =>
    𝓛.wireValue (assembleLine δ xl rightPoint) (a.1, .inr a.2)) = cmFieldPropertiesProof δ := rfl

lemma half_assembleLine (δ : LineDelta 𝓛) (xl rightPoint : 𝓛.CellAssignment) (s : F) : 𝓛.cellsFromWires s
    (assembleLine δ xl rightPoint) = if s = 0 then xl else rightPoint := by
  funext g p
  simp [LayeredLayout.cellsFromWires, LayeredLayout.wireValue, assembleLine]

def IsShiftInvariant (x : BinaryVector 𝓛.T → 𝓛.Place2 → F) : Prop :=
  ∀ g (p : BinaryVector (𝓛.l + 1) × 𝓛.Cell2), x g (p.1, .inl p.2) = x (g + 𝓛.ε (0, Pi.single 0 1)) (p.1, .inl p.2)

lemma shiftInvariant_assembleLine_iff (δ : LineDelta 𝓛) (xl rightPoint : 𝓛.CellAssignment) : IsShiftInvariant
    (assembleLine δ xl rightPoint) ↔ xl = rightPoint := by
  have ht : ∀ j : BinaryVector (𝓛.l + 1), Fin.tail (j + Pi.single 0 1 : BinaryVector (𝓛.l + 1)) = Fin.tail j := fun j =>
    funext fun k => by simp [Fin.tail]
  refine ⟨fun H => funext₂ fun g p => ?_, ?_⟩
  · have := H (𝓛.ε ((𝓛.ε.symm g).1, Fin.cons 0 p.2)) ((𝓛.ε.symm g).2, p.1)
    simpa [assembleLine, ht] using this
  · rintro rfl g p
    simp [assembleLine, ht]

lemma sizeBound_shiftInvariant : @hasTranslationInvariantSize Val.empty2 _ _ (card 𝓛.Place2) fun x : BinaryVector 𝓛.T →
    𝓛.Place2 → F => indicator2 (IsShiftInvariant x) := by
  let _ := Val.empty2
  refine translated_mono_congr (translated_product_of_local (indicator_forall fun p : BinaryVector (𝓛.l + 1) × 𝓛.Cell2 =>
    atom_relation (DependsOnOneCoord.coord3 (0, (p.1, .inl p.2))) (DependsOnOneCoord.coord3 (𝓛.ε (0, Pi.single 0 1), (p.1, .inl p.2)))
      (DependsOnOneCoord.coord3 (0, (p.1, .inl p.2))) fun a b _ => a = b)) ?_ fun x => ?_
  · rw [mul_one]
    exact Fintype.card_le_of_injective (fun p => (p.1, .inl p.2)) fun p q e => by
      simpa [Prod.ext_iff] using e
  · simp only [prod_boolIndicator, add_zero, IsShiftInvariant]

lemma scaled_translationSize {T s h₀ : ℕ} {ι : Type} {Θ : (BinaryVector T → ι → F) → LaurentPoly} (H :
    @hasTranslationInvariantSize Val.empty2 _ _ s Θ) :
    @hasTranslationInvariantSize Val.empty2 _ _ (h₀ + s) fun x => 2 ^ (h₀ * 2 ^ T) * Θ x := by
  let _ := Val.empty2
  refine translated_mono_congr (translated_sum_aux (B := Fin h₀) (translated_comp_coordwise (f := fun x i =>
      x (.inl i)) H fun _ => DependsOnOneCoord.coord3 _)) (by simp)
    fun x => ?_
  simp [pow_mul]

lemma exists_uniform_diagonal_perturbation {I : Type} {s α h₀ y : ℕ} {Ψ : I → (BinaryVector 𝓛.T → 𝓛.Place2 → F) → ℤ}
    (H : @hasFamilySizeWithAdvice Val.empty2 _ _ _ s α fun i x => (Ψ i x : LaurentPoly)) (hα : α ≤ 2 ^ (𝓛.l + 1) * 𝓛.layoutScale)
    (hy : 10 * (h₀ + card 𝓛.Place2 + s) + 𝓛.T + 1 ≤ y) :
    ∃ U : (BinaryVector 𝓛.T → 𝓛.Place2 → F) → LaurentPoly, @hasTranslationInvariantSize Val.empty2 _ _ y U ∧
        ∀ i, ∃ δ : LineDelta 𝓛, ∀ xl rightPoint, U (assembleLine δ xl rightPoint) =
      ((2 ^ (h₀ * 2 ^ 𝓛.T) * indicator2 (xl = rightPoint) + Ψ i (assembleLine δ xl rightPoint) : ℤ) : LaurentPoly) := by
  let _ := Val.empty2
  obtain ⟨D, _, Θ, d, hD, hΘ, hd⟩ := H
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := BinaryVector (𝓛.l + 1) × Fin 𝓛.layoutScale)
    (by simpa using hD.trans hα)
  have hThetaComp := translated_comp_coordwise (f := fun x : 𝓛.Place2 → F => Sum.elim (fun a => x ((em a).1, .inr (em a).2)) x) hΘ
    (by rintro (_ | _) <;> exact DependsOnOneCoord.coord3 _)
  refine ⟨_, translated_mono_congr (translated_add (scaled_translationSize (h₀ :=
      h₀) sizeBound_shiftInvariant) hThetaComp) hy fun _ => rfl,
    fun i => ⟨fun g => Function.extend em (d i g) 0, fun xl rightPoint => ?_⟩⟩
  have e : ∀ g a, assembleLine (fun g => Function.extend em (d i g) 0) xl rightPoint g ((em a).1, .inr (em a).2) = d i g a :=
    fun g a => em.injective.extend_apply ..
  simp only [e, hd, shiftInvariant_assembleLine_iff]
  by_cases q : xl = rightPoint <;> simp [q]

end
end AuxiliaryTheory.SignedSumProduct.LayeredLineFamily
