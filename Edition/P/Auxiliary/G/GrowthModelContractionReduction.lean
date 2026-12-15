/- Reading edition
Expands tensor powers of the growth model and identifies their weighted fiber contractions
with a construction applied directly to the original tensor power.
-/

module

public import P.Auxiliary.G.GrowthModelValuationLowerBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowth
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : PlanarGrowthData B}

theorem exists_restriction_of_pullback (t : Decoration D Z' W') {S : StructuralData B Z' W' V X'} {T :
    StructuralData B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : Decoration D Z W, (∀ b, t'.nodeEntropy b = t.nodeEntropy b) ∧ (∀ i, t'.componentEntropy i = t.componentEntropy i) ∧
      RatRestricts (t.weightedLabelSum S) (t'.weightedLabelSum T) := by
  let t' : Decoration D Z W :=
    { ExtendedLabel := t.ExtendedLabel, Db := t.Db, Dc := t.Dc, η := t.η
      u := fun b l z => k (t.u b l (e.symm z))
      θ := fun b l z => t.θ b l (e.symm z) }
  let r : ∀ p, sumFamily X' t.auxFibers p → sumFamily X t'.auxFibers p := fun p => match p with
    | .inl v => g v
    | .inr _ => id
  refine ⟨t', fun _ => rfl, fun _ => rfl, RatRestricts.sub' r fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg _ ?_) rfl
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => ?_
  simp only [h, t', r, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
  rfl

variable {ExtendedLabel Db : Type} {Dc : D.J → Type} [Fintype ExtendedLabel] [Nonempty ExtendedLabel] [Fintype Db] [Nonempty Db]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def fillSegmentVertices (l : B → Fin n → ExtendedLabel) (x : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) :
    ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i => (l (D.segmentNode j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem growth_model_tensor_pow_apply (T : StructuralData B Z W V X) (z : B → Fin n → Z × ExtendedLabel) (w : B → Fin n → W)
    (x : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) : (extendGradedFamily D ExtendedLabel Db Dc T).scale2 n z w x =
      if x = fillSegmentVertices (fun b i => (z b i).2) x ∧
          ∀ a, D.indexOf a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.scale2 n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  simp only [StructuralData.scale2, extendGradedFamily, Fintype.prod_ite_zero]
  refine ite_congr (propext ⟨fun h => ⟨funext ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩)
    (fun _ => rfl) fun _ => rfl
  rintro (p | j)
  · rfl
  · exact funext fun i => (h i).2 j

open Classical in
def contractionDataOfTensorPower (u : B → (Fin n → Z × ExtendedLabel) → Fin n → W) (θ : B → (Fin n → Z × ExtendedLabel) → ℚ)
    (φ : D.J → (∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) → ℚ) (x₀ : ∀ p, Fin n →
        growthModelFiber D ExtendedLabel Db Dc X p) :
    Decoration D (Fin n → Z) (Fin n → W) where
  ExtendedLabel := Fin n → ExtendedLabel
  Db := Fin n → Db
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def contractionFiberMap (u : B → (Fin n → Z × ExtendedLabel) → Fin n → W) (θ : B → (Fin n → Z × ExtendedLabel) → ℚ)
    (φ : D.J → (∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) → ℚ) (x₀ : ∀ p, Fin n →
        growthModelFiber D ExtendedLabel Db Dc X p) :
    ∀ p, (Fin n → growthModelFiber D ExtendedLabel Db Dc X (.inl p)) → sumFamily (fun v => Fin n →
        X v) (contractionDataOfTensorPower u θ φ x₀).auxFibers p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def importedSplittingProperties : (B → Fin n → ExtendedLabel) × (B → Fin n → Z) ≃ (B → Fin n → Z × ExtendedLabel) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem ite_sum_zero_eq_sum_ite {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℚ) :
    (if c then ∑ z, f z else 0) = ∑ z, if c then f z else 0 := by
  split_ifs <;> simp

theorem contract_growth_model_tensor_pow {P₀ : Type} (T : StructuralData B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × ExtendedLabel) → Fin n → W) (θ : B → (Fin n → Z × ExtendedLabel) → ℚ)
    {φ : D.J → (∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) → ℚ} (hφ : DependsOnFibers (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p) :
    contractFibers (Sum.map pl id) φ (((extendGradedFamily D ExtendedLabel Db Dc T).scale2 n).weightedContraction u θ) x =
      (contractionDataOfTensorPower u θ φ x₀).weightedLabelSum (T.scale2 n) fun p => contractionFiberMap u θ φ x₀ p (x (.inl p)) := by
  classical
  have hForAllInputs : ∀ (l : B → Fin n → ExtendedLabel) (x' : ∀ p, Fin n → growthModelFiber D ExtendedLabel Db Dc X p),
      (∀ p, (Sum.map pl id p).isLeft → x' p = x p) → x' = fillSegmentVertices l x' → x' = fillSegmentVertices l x := fun l x' h1 h2 => by
    have h3 : ∀ p, x' (.inl p) = x (.inl p) := fun p => h1 _ rfl
    rw [h2]
    funext p
    rcases p with p | j
    · exact h3 p
    · simp only [fillSegmentVertices, h3]
  have hnew : ∀ (l : B → Fin n → ExtendedLabel) p, (Sum.map pl id p).isLeft → fillSegmentVertices l x p = x p := fun l p hp => by
    rcases p with p | j
    · rfl
    · simp at hp
  have hφ' : ∀ (l : B → Fin n → ExtendedLabel) j, φ j (fillSegmentVertices l x) =
      (contractionDataOfTensorPower u θ φ x₀).η j (l (D.segmentNode j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) := fun l j => hφ j _ _ fun p hp => by
    rcases p with p | j'
    · simp at hp
    · obtain rfl : j' = j := by simpa using hp
      rw [Function.update_self]
      rfl
  simp only [contractFibers, StructuralData.weightedContraction, mul_sum, Decoration.weightedLabelSum]
  simp only [ite_sum_zero_eq_sum_ite]
  rw [sum_comm, ← (importedSplittingProperties (B := B) (Z := Z) (ExtendedLabel := ExtendedLabel) (n :=
      n)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fillSegmentVertices l x) _ (by simp), ite_eq_left (hnew l), growth_model_tensor_pow_apply,
      mul_ite, mul_ite, mul_zero, mul_zero]
  · refine @if_ctx_congr _ _ _ _ (_) _ _ _ _ ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ (fun _ => ?_) fun _ => rfl
    · funext p
      rcases p with p | j <;> rfl
    · rw [prod_congr rfl fun j _ => hφ' l j]
      rfl
  · intro x' _ hx
    split_ifs with h1
    · rw [growth_model_tensor_pow_apply, ite_eq_right fun h => hx (hForAllInputs l x' h1 h.1), mul_zero, mul_zero]
    · rfl

end AuxiliaryTheory.PlanarValuation.PlanarGrowth
