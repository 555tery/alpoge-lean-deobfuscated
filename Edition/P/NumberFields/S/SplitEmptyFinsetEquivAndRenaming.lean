/- Reading edition
Defines an equivalence splitting functions on pairs with finite sets into their empty-set
part and nonempty part, alongside the prime-unit lemma, and proves the layered shear
renaming reduction.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.NumberFields.R.RelabelingAndModularDistance
import P.Arithmetic.W.WittCoordinateLawAssembly
import P.Arithmetic.I.IndependentApproximationAndNearFixedness

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace RenamedShearBound

theorem is_unit_prime_cast_zmod_prime_pow {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have hQNeP : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 hQNeP)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

def emptyNonemptySplitEquiv (σ M : Type) (r : ℕ) :
    (σ → M) × ({l : σ × Finset (Fin r) // l.2 ≠ ∅} → M) ≃ (σ × Finset (Fin r) → M) where
  toFun p l := if h : l.2 = ∅ then p.1 l.1 else p.2 ⟨l, h⟩
  invFun f := (fun α => f (α, ∅), fun s => f s.1)
  left_inv _ := Prod.ext (funext fun _ => by simp) (funext fun s => dif_neg s.2)
  right_inv f := funext fun l => by
    dsimp only
    split_ifs with h
    exacts [congrArg f (Prod.ext rfl h.symm), rfl]

end RenamedShearBound

theorem layered_shear_renaming_reduction : chainShearConsequence2 := by
  intro hMost hNames hInitApp hInput2 hMainApp A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨hEmbedding, -, -, -, hComponentSpec, -, -, -, -, -, -, -, -, -, -, -, -, scaleBound, hComponent,
    -, -, -, -, offsetBound3, -, hRenameBound, -⟩ := witt_coordinate_laws
  have hAux : HasBoundedFibers.IndependentApproximation := HasBoundedFibers.isWindowWeight.PrimePowerApproximation.exists_indep_modular_approximation witt_coordinate_laws
  have hInit := hInitApp K dep τ hN hS
  have sl := hInput2 K dep τ hN hS
  have hπ : 0 < K.π := hN.piBound2.1
  have hFiniteFieldBound := PrimeCoordinates.Locality.restrict_dependsOn
  have card : Fintype.card (IsPlaneNorm dep) ≤ K.Q ^ 60 :=
    hInit.card.2.2.trans (Nat.pow_le_pow_right (by linarith [hN.Q_lower_bound]) (by norm_num))
  have hEmptyCase := ((hMainApp K hN).1 _ _ 1 (hEmbedding R.Z _ 0 R.hCoordFamily ⟨fun α : IsPlaneNorm dep => (.inr α, ∅), fun _ _ h => by simpa using h⟩)
    (fun _ => le_max_left _ _) (card.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) le_rfl).1
  have hNonemptyCase := ((hMainApp K hN).1 _ _ 1 (hEmbedding _ _ 0 R.hFrameFixed2 (Function.Embedding.subtype fun l => l.2 ≠ ∅))
    (fun _ => le_max_left _ _) ((Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ card)) le_rfl).1
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : IsPlaneNorm dep × K.C → IntegerObservable := fun β ω => map_mem2 (mapEmptyColumn (chainPowerSum K dep τ u)) R.Z (base_proof K dep τ β.1, β.2) ω
  have hEst : IsAdapted L (renameFamily2 g R.F) (K.π / 4) :=
    offsetBound3 _ _ _ (hComponentSpec _ _ _ hoff fun (β : IsPlaneNorm dep × K.C) v => v (base_proof K dep τ β.1, β.2))
  have L₀ : ∀ α ω, L (α, ∅) ω = chainPowerSum K dep τ u (fun x => R.Z (x, ∅) ω) (base_proof K dep τ α) := fun _ _ => by
    simp [L, map_mem2, mapEmptyColumn]
  have L₁ : ∀ l ω, l.2 ≠ ∅ → L l ω = R.F l ω := fun _ _ h => if_neg h
  change K.S.ForMostGoodPrimes 1 _
  refine (hMost K.S).mono ((hMost K.S).ne q) le_rfl fun P hP hPMost => ?_
  obtain ⟨S₀, hSZero⟩ := hNonemptyCase P hP
  obtain ⟨S, J, hS₁, carryDifference, digitVectorSum⟩ := hNames _ _ (R.I \ R.I₀ ∪ R.I') R.I₀ S₀ _ (fun l => R.side.2.1 _ _ l.2)
    (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, (R.hDisjoint7.mono_left R.side.1).symm⟩) hSZero
  rw [Finset.disjoint_union_left] at carryDifference
  obtain ⟨E₀, hEZero⟩ := hEmptyCase P hP
  obtain ⟨E, hE, hind⟩ := hAux _ _ (R.I ∪ J) R.I' E₀ _ R.hFinrankEq7 (Finset.disjoint_union_left.2 ⟨R.hDisjoint7, carryDifference.2.symm⟩) hEZero
  have hq : IsUnit ((q : ℕ) : ZMod ((P.1 : ℕ) ^ n)) := RenamedShearBound.is_unit_prime_cast_zmod_prime_pow hPMost n
  choose fs hFrameEstimate using sl.integralCoeffs u
  let e : PrimeCoordinates.Locality.localConfig (R.I ∪ J) → (IsPlaneNorm dep → ZMod ((P.1 : ℕ) ^ n)) ≃ (IsPlaneNorm dep → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => if α.2 then Equiv.refl _ else
      (Units.mulLeft ((hq.unit ^ m) ^ top K τ (G.SignedDigitExpansion.slot α.1))).trans
        (Equiv.addLeft (fs α.1 fun x => R.Z (.inl x, ∅) (extend2 (R.I ∪ J) c) : ℤ))
  obtain ⟨hU, hI⟩ := PrimeCoordinates.Indep.shearMatrix hE.1 hind e
  generalize hWithin : (fun ω => e (PrimeCoordinates.restrictTo (R.I ∪ J) ω) fun α => E α ω) = E₁ at hU hI
  have key : ∀ ω, (∀ α, E α ω = (R.Z (.inr α, ∅) ω : ℤ)) → ∀ α, E₁ ω α = (L (α, ∅) ω : ℤ) := by
    rintro ω h ⟨β, _ | _⟩
    · have hY : (fun x => R.Z (.inl x, ∅) (extend2 (R.I ∪ J) (PrimeCoordinates.restrictTo (R.I ∪ J) ω))) =
          (fun α => R.Z (α, ∅) ω) ∘ Sum.inl := funext fun x => PrimeCoordinates.Locality.apply_extend_restrict
            ((R.hBasis16 x ∅).mono (Finset.coe_subset.2 Finset.subset_union_left)) ω
      rw [L₀, hFrameEstimate, ← hWithin, ← hY]
      simp [e, u, h]
    · rw [L₀, ← hWithin]
      exact h _
  have hFamily17 : PrimeCoordinates.determinedBy (fun ω l => S l ω) (PrimeCoordinates.restrictTo (R.I ∪ J)) := fun _ _ e => funext fun l =>
    pair_index_mutual_dependence ((digitVectorSum l).mono (Finset.coe_subset.2 Finset.subset_union_right)) _ _ e
  let H : IsPlaneNorm dep × K.C → SampleDomain → ZMod ((P.1 : ℕ) ^ n) := fun l ω => RenamedShearBound.emptyNonemptySplitEquiv _ _ _ (E₁ ω, fun l => S l ω) l
  have hH : ModApprox ((P.1 : ℕ) ^ n) L H ((1 : ℕ) * K.π + (1 : ℕ) * K.π) := by
    refine ⟨PrimeCoordinates.Locality.nondegenerate_comp_equiv (PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hU, hS₁.1, hI.mono (fun _ _ e => e) hFamily17⟩)
      (RenamedShearBound.emptyNonemptySplitEquiv _ _ _), le_trans (le_trans (MeasureTheory.measureReal_mono fun ω hω => ?_)
        (MeasureTheory.measureReal_union_le _ _)) (add_le_add hE.2 hS₁.2)⟩
    by_contra hc
    obtain ⟨h₁, h₂⟩ := not_or.1 hc
    obtain ⟨⟨α, c⟩, hl⟩ := hω
    by_cases h : c = ∅
    · subst h
      exact hl (by simpa [H, RenamedShearBound.emptyNonemptySplitEquiv] using key ω (fun α => not_not.1 fun hα => h₁ ⟨α, hα⟩) α)
    · exact h₂ ⟨⟨(α, c), h⟩, fun hs => hl ((dif_neg h).trans (hs.trans (congrArg _ (L₁ (α, c) ω h).symm)))⟩
  have hESecond := scaleBound _ _ _ H _ (K.π / 4) hH hEst
  have hloc : ∀ β, Loc (renameFamily2 g R.F β) := fun β => (R.hCoordFamily.1 (base_proof K dep τ β.1, β.2)).rename2 g
  have hEcThree := hComponent _ (renameFamily2 g R.F) H _ hESecond hloc g⁻¹
  have hRenameInv : renameFamily2 g⁻¹ (renameFamily2 g R.F) = R.F := by
    funext β
    change rename2 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [hRenameInv] at hEcThree
  refine ⟨fun l => rename2 g⁻¹ (H l), hRenameBound _ _ _ _ _ hEcThree (by push_cast; linarith), _,
    PrimeCoordinates.pair2 E₁ (PrimeCoordinates.restrictTo (J \ R.I)), ((hI.mono (fun _ _ e => e) fun _ _ e => Prod.ext
      (pair_index_mutual_dependence ((hFiniteFieldBound _).mono (Finset.coe_subset.2 (Finset.sdiff_subset.trans Finset.subset_union_right))) _ _ e)
      (pair_index_mutual_dependence ((hFiniteFieldBound _).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)).box_assoc2
      (PrimeCoordinates.indep_of_disjoint_supports (hFiniteFieldBound _) (hFiniteFieldBound _) Finset.sdiff_disjoint)).1, fun h k hV l => ?_⟩
  have hCancel : CancelsOnSteps J h := funext fun ω => funext fun x => by
    by_cases hx : x.1 ∈ R.I
    · exact congrFun (congrFun k ω) ⟨x, not_not.1 fun h₀ =>
        Finset.disjoint_left.1 carryDifference.1 (Finset.mem_sdiff.2 ⟨hx, h₀⟩) x.2⟩
    · exact congrFun (congrArg Prod.snd (congrFun hV ω)) ⟨x, Finset.mem_sdiff.2 ⟨x.2, hx⟩⟩
  rw [show rename2 g (rename2 g⁻¹ (H l)) = H l from congrArg (rename2 · (H l)) (mul_inv_cancel g)]
  exact funext fun ω => congrArg (RenamedShearBound.emptyNonemptySplitEquiv _ _ _ · l)
    (Prod.ext (congrArg Prod.fst (congrFun hV ω) :) (funext fun s => congrFun (hCancel.rename_eq_of_disjoint (digitVectorSum s)) ω))

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
