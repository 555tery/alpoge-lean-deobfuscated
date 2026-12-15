/- Reading edition
Establishes computability of recursive height thresholds and auxiliary size bounds, then
derives computable number field abc constants from computable uniform counting inputs.
-/

module
public import P.Arithmetic.S.SharpInequalityFromModelTranslation
public import P.Arithmetic.C.ComputabilityOfUniformAbcBounds

@[expose] public section

namespace ArithmeticCore.UniformSelection.Height4
open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms ArithmeticCore.UniformSelection.PolyNorms.RelationOrModelAssembly

section Calculus
variable {α : Type} [Primcodable α]

theorem comp_same_of_exactWeight : Computable fun a : ℕ => a := Computable.id

theorem computable_factorial4 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) k = k.factorial := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => (k + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => (q.2.1 + 1) * q.2.2 :=
    computable_nat_mul (computable_nat_add (Computable.fst.comp Computable.snd) (computable_nat_const 1)) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (h := fun _ p => (p.1 + 1) * p.2) hf (computable_nat_const 1) step.to₂).of_eq fun _ => key _

theorem computable_iterate2 {G : ℕ → ℕ} {m n : α → ℕ} (hG : Computable G) (hm : Computable m) (hn : Computable n) :
    Computable fun a => G^[m a] (n a) := by
  have key : ∀ k a : ℕ, Nat.rec (motive := fun _ => ℕ) a (fun _ IH => G IH) k = G^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg G ih).trans (Function.iterate_succ_apply' G k a).symm
  exact (Computable.nat_rec (h := fun _ p => G p.2) hm hn
    (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ => key _ _

theorem computable_partial_sum {f : ℕ → ℕ} (hf : Computable f) : Computable fun b => ∑ i ∈ Finset.range (b + 1), f i := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) k = ∑ i ∈ Finset.range k, f i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (fun x => x + f k) ih).trans (Finset.sum_range_succ f k).symm
  have step : Computable fun q : ℕ × ℕ × ℕ => q.2.2 + f q.2.1 :=
    computable_nat_add (Computable.snd.comp Computable.snd) (hf.comp (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec (h := fun _ p => p.2 + f p.1) (computable_nat_add comp_same_of_exactWeight (computable_nat_const 1)) (computable_nat_const 0) step.to₂).of_eq
    fun b => key (b + 1)

end Calculus

theorem computable_recursive_height_threshold {G : ℕ → ℕ} {dyadicThreshold : ℕ → ℕ → ℕ} (hG : Computable G) (ht : Computable₂ dyadicThreshold) :
    Computable₂ (descentBound2 G dyadicThreshold) := by
  have key : ∀ s b j : ℕ, j ≤ s → Nat.rec (motive := fun _ => ℕ) (G (G^[4 * s] b))
      (fun y IH => dyadicThreshold (G (G^[4 * (s - (y + 1))] b)) (2 * IH) + 4 * IH + 2 * G (G (G^[4 * (s - (y + 1))] b))) j =
      descentBound2 G dyadicThreshold j (G^[4 * (s - j)] b) := by
    intro s b j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro h
      have e : 4 + 4 * (s - (j + 1)) = 4 * (s - j) := by omega
      have e' : G^[4] (G^[4 * (s - (j + 1))] b) = G^[4 * (s - j)] b := by rw [← Function.iterate_add_apply, e]
      rw [descentBound2, e']
      exact congrArg (fun x => dyadicThreshold (G (G^[4 * (s - (j + 1))] b)) (2 * x) + 4 * x +
        2 * G (G (G^[4 * (s - (j + 1))] b))) (ih (by omega))
  have hs : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  have hb : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have hy : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
  have hq : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd
  have hsub : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 - (q.2.1 + 1) :=
    Primrec.nat_sub.to_comp.comp hs (computable_nat_add hy (computable_nat_const 1))
  have hβ : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2) :=
    hG.comp (computable_iterate2 hG (computable_nat_mul (computable_nat_const 4) hsub) hb)
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => dyadicThreshold (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) (2 * q.2.2) +
      4 * q.2.2 + 2 * G (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) :=
    computable_nat_add (computable_nat_add (ht.comp hβ (computable_nat_mul (computable_nat_const 2) hq)) (computable_nat_mul (computable_nat_const 4) hq)) (computable_nat_mul (computable_nat_const 2) (hG.comp hβ))
  have base : Computable fun a : ℕ × ℕ => G (G^[4 * a.1] a.2) :=
    hG.comp (computable_iterate2 hG (computable_nat_mul (computable_nat_const 4) Computable.fst) Computable.snd)
  refine Computable₂.mk ((Computable.nat_rec (h := fun (a : ℕ × ℕ) (p : ℕ × ℕ) =>
    dyadicThreshold (G (G^[4 * (a.1 - (p.1 + 1))] a.2)) (2 * p.2) + 4 * p.2 + 2 * G (G (G^[4 * (a.1 - (p.1 + 1))] a.2)))
    Computable.fst base step.to₂).of_eq fun a => (key a.1 a.2 a.1 le_rfl).trans ?_)
  rw [Nat.sub_self, Nat.mul_zero, Function.iterate_zero_apply]

theorem computable_auxiliary_height_bounds : Computable heightExponent ∧ Computable HeightBounds8.coordinateHeightFactor2 ∧
    Computable QuantitativeMatrixDescent.relationHeightExponent ∧ Computable primitiveElementSizeBound ∧ Computable FactorizationLift.rootDegreeBound ∧
    Computable JacobianRelations.partialsBound ∧ Computable PrimitiveRep.primitiveRepBound ∧
    Computable DerivationBounds.combinedDerivationBound ∧ Computable fourMulFactorialCube ∧ Computable frameLabelCardBound ∧ Computable modelTranslationInputSize := by
  delta heightExponent HeightBounds8.coordinateHeightFactor2 QuantitativeMatrixDescent.relationHeightExponent QuantitativeMatrixDescent.scaledIntegralSizeBound QuantitativeMatrixDescent.generatorSizeExponent
    QuantitativeMatrixDescent.integralSizeExponent QuantitativeMatrixDescent.constantCoeffExponent primitiveElementSizeBound FactorizationLift.rootDegreeBound JacobianRelations.partialsBound
    JacobianRelations.relationBound2 JacobianRelations.coeffSizeBound JacobianRelations.coeffSizeBoundAux
    JacobianRelations.fibreCountBound PrimitiveRep.primitiveRepBound PrimitiveRep.numeratorSizeBound
    PrimitiveRep.traceSizeBound DerivationBounds.combinedDerivationBound DerivationBounds.derivDetBound DerivationBounds.polyEvalBound DerivationBounds.derivQuotientBound
    DerivationBounds.derivIntegralBound fourMulFactorialCube modelTranslationInputSize frameLabelCardBound frameLabelCardBound2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  repeat' first
    | with_reducible exact comp_same_of_exactWeight
    | with_reducible exact computable_nat_const _
    | with_reducible apply computable_nat_add
    | with_reducible apply computable_nat_mul
    | with_reducible apply computable_nat_pow
    | with_reducible apply computable_factorial4

theorem computable_minimum_size : Computable uniformSizeBound := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := computable_auxiliary_height_bounds
  have field : Computable (FactorizationLift.liftedSizeBound primitiveElementSizeBound) := computable_nat_add ((computable_partial_sum hP).comp hI) hI
  have values : Computable orbitQuotientSize := hF.comp (computable_nat_add (computable_nat_add (computable_nat_mul (computable_nat_const 2) comp_same_of_exactWeight) (computable_nat_const 1)) hS)
  have u₁ : Computable fun b => orbitQuotientSize b + 2 * b + 2 := computable_nat_add (computable_nat_add values (computable_nat_mul (computable_nat_const 2) comp_same_of_exactWeight)) (computable_nat_const 2)
  have secondVolume := computable_nat_add (hF.comp u₁) u₁
  have family : Computable (SlotSmallness.slotSizeBound DerivationBounds.combinedDerivationBound orbitQuotientSize) := computable_nat_add (hF.comp secondVolume) secondVolume
  have v₀ : Computable fun b : ℕ => 2 * (b * b + b) := computable_nat_mul (computable_nat_const 2) (computable_nat_add (computable_nat_mul comp_same_of_exactWeight comp_same_of_exactWeight) comp_same_of_exactWeight)
  have v₁ := computable_nat_add (computable_nat_add comp_same_of_exactWeight v₀) (computable_nat_mul comp_same_of_exactWeight v₀)
  have v₂ := computable_nat_add (hC.comp v₁) v₁
  have v₃ : Computable fun b : ℕ => b + 1 := computable_nat_add comp_same_of_exactWeight (computable_nat_const 1)
  have rep : Computable (presentationBound PrimitiveRep.primitiveRepBound) :=
    computable_nat_mul v₃ (computable_nat_mul v₃ (computable_nat_add v₂ (computable_nat_mul comp_same_of_exactWeight (hC.comp v₂))))
  have parts : Computable (relationOrModelInputSize (FactorizationLift.liftedSizeBound primitiveElementSizeBound) JacobianRelations.partialsBound
      PrimitiveRep.primitiveRepBound) := computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add field hE) rep) values) family
  delta uniformSizeBound
  generalize relationOrModelInputSize (FactorizationLift.liftedSizeBound primitiveElementSizeBound) JacobianRelations.partialsBound
    PrimitiveRep.primitiveRepBound = G at parts ⊢
  have step : Computable (addGrowthBound G) := computable_nat_add comp_same_of_exactWeight parts
  exact computable_nat_add (step.comp (computable_nat_add (step.comp (step.comp (step.comp step))) hN)) (computable_factorial4 (computable_nat_add parts comp_same_of_exactWeight))

theorem computable_abc_bound {ackermannBound2 : ℕ → ℕ} {dyadicThreshold : ℕ → ℕ → ℕ} (hk : Computable ackermannBound2) (ht : Computable₂ dyadicThreshold) :
    Computable₂ (sharpHeightThreshold ackermannBound2 dyadicThreshold) := by
  obtain ⟨hDataZ, hH, hD, -, -, -, -, -, -, -, hF⟩ := computable_auxiliary_height_bounds
  have hG : Computable (cumulativeBound3 QuantitativeMatrixDescent.relationHeightExponent HeightBounds8.coordinateHeightFactor2 uniformSizeBound
      fun b => ackermannBound2 (modelTranslationInputSize b)) :=
    computable_partial_sum (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_add hD hDataZ) hH) computable_minimum_size) (hk.comp hF))
      (computable_nat_mul (computable_nat_const 100) (computable_nat_pow (computable_nat_add comp_same_of_exactWeight (computable_nat_const 1)) (computable_nat_const 5))))
  have hF₁ : Computable fun p : ℕ × ℕ => modelTranslationInputSize p.1 := hF.comp Computable.fst
  have hT : Computable₂ fun b m => 2 * rescaledThreshold modelTranslationInputSize dyadicThreshold b m :=
    Computable₂.mk (computable_nat_mul (computable_nat_const 2) (computable_nat_mul (computable_nat_add (ht.comp hF₁ Computable.snd) (computable_nat_const 1)) hF₁))
  have hb : Computable fun p : ℕ × ℕ => p.1 + 2 * p.2 + 5 :=
    computable_nat_add (computable_nat_add Computable.fst (computable_nat_mul (computable_nat_const 2) Computable.snd)) (computable_nat_const 5)
  exact Computable₂.mk ((computable_recursive_height_threshold hG hT).comp Computable.fst hb)

theorem computable_abc_of_uniform_bounds {ackermannBound2 : ℕ → ℕ} {dyadicThreshold : ℕ → ℕ → ℕ} (hV : uniformModelTranslationBound ackermannBound2 dyadicThreshold) (hk : Computable ackermannBound2)
    (ht : Computable₂ dyadicThreshold) : StatementData.ComputableNumberFieldAbc :=
  ⟨sharpHeightThreshold ackermannBound2 dyadicThreshold, computable_abc_bound hk ht, sharp_inequality_of_model_translation hV⟩

end ArithmeticCore.UniformSelection.Height4
