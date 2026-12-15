/- Reading edition
Defines a function field with scalars twisted by a field automorphism, with semilinear
identifications, transported derivation and frame, and shows pluricanonical spaces and
canonical degrees transport, giving conjugate frames.
-/

import P.Arithmetic.P.PairArgumentStepStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

namespace ScalarTwist

variable {k F : Type} [Field k] [Field F] [Algebra k F]

@[nolint unusedArguments]
def twistedField (k F : Type) [Field k] [Field F] [Algebra k F] (_σ : k ≃+* k) : Type := F

instance twistedFieldField (σ : k ≃+* k) : Field (twistedField k F σ) := inferInstanceAs (Field F)

instance twistedFieldAlgebra (σ : k ≃+* k) : Algebra k (twistedField k F σ) :=
  @RingHom.toAlgebra k (twistedField k F σ) _ _ ((algebraMap k F).comp σ.symm.toRingHom)

def twistRingEquiv (σ : k ≃+* k) : F ≃+* twistedField k F σ := RingEquiv.refl F

def toTwistedSemilinear (σ : k ≃+* k) : SemilinearFieldIso k F (twistedField k F σ) where
  σ := twistRingEquiv σ
  τ := σ
  comm c := by
    show algebraMap k F c = algebraMap k F (σ.symm (σ c))
    rw [RingEquiv.symm_apply_apply]

def fromTwistedSemilinear (σ : k ≃+* k) : SemilinearFieldIso k (twistedField k F σ) F where
  σ := (twistRingEquiv σ).symm
  τ := σ.symm
  comm _ := rfl

def twistedDerivation3 (σ : k ≃+* k) (D : Derivation k F F) :
    Derivation k (twistedField k F σ) (twistedField k F σ) where
  toFun f := twistRingEquiv σ (D ((twistRingEquiv σ).symm f))
  map_add' a b := D.map_add a b
  map_smul' c f := by
    show twistRingEquiv σ (D (algebraMap k F (σ.symm c) * (twistRingEquiv σ).symm f)) =
      twistRingEquiv σ (algebraMap k F (σ.symm c) * D ((twistRingEquiv σ).symm f))
    rw [D.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' a b := D.leibniz a b

def twistFrame (σ : k ≃+* k) (X : Frame k F) : Frame k (twistedField k F σ) where
  x := twistRingEquiv σ X.x
  D := twistedDerivation3 σ X.D
  hD := X.hD

variable {F' : Type} [Field F'] [Algebra k F']

theorem upper_tail_map_iff (hT : orderTransport) [IsCurveFunctionField k F] (φ : SemilinearFieldIso k F F') (P : Place5 k F)
    (n : ℤ) (f : F) : (P.mapPlace φ).OrderAtLeast3 n (φ.σ f) ↔ P.OrderAtLeast3 n f := by
  unfold Place5.OrderAtLeast3
  rw [(hT k F F' φ P f).1, map_eq_zero_iff φ.σ φ.σ.injective]

theorem canonical_order_map (L : FunctionFieldInputs) [IsCurveFunctionField k F] [IsCurveFunctionField k F'] (φ : SemilinearFieldIso k F F')
    (X : Frame k F) (X' : Frame k F') (hD : ∀ f, φ.σ (X.D f) = X'.D (φ.σ f)) (P : Place5 k F) :
    X'.K (P.mapPlace φ) = X.K P := by
  obtain ⟨z, hz⟩ := L.valNeZero k F P
  have hz' : (P.mapPlace φ).order3 (φ.σ z) = 1 := by rw [(L.inertiaBase k F F' φ P z).1, hz]
  rw [L.valSub2 k F' X' _ _ hz', L.valSub2 k F X P z hz, ← hD, (L.inertiaBase k F F' φ P _).1]

theorem mem_R_of_semilinear_transport (L : FunctionFieldInputs) [IsCurveFunctionField k F] [IsCurveFunctionField k F'] (φ : SemilinearFieldIso k F F')
    (ψ : SemilinearFieldIso k F' F) (hψφ : ∀ f, ψ.σ (φ.σ f) = f) (X : Frame k F) (X' : Frame k F')
    (hD : ∀ f, ψ.σ (X'.D f) = X.D (ψ.σ f)) (n : ℤ) (q : F) (hq : q ∈ X.R n 0) :
    φ.σ q ∈ X'.R n 0 := by
  unfold Frame.R at hq ⊢
  rw [L.spaceMono] at hq ⊢
  intro P'
  have h := hq (P'.mapPlace ψ)
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul] at h ⊢
  rw [canonical_order_map L ψ X' X hD P', ← hψφ q] at h
  exact (upper_tail_map_iff L.inertiaBase ψ P' _ _).1 h

end ScalarTwist

open ScalarTwist in
theorem conjugate_frame_exists : LocalPointDataOfCurveFacts := by
  intro L k F _ _ _ _ X σ
  have hG := L.inertiaAux k F (twistedField k F σ) (toTwistedSemilinear σ)
  have := hG.1
  refine ⟨twistedField k F σ, inferInstance, inferInstance, hG.1, twistFrame σ X, twistRingEquiv σ,
    (toTwistedSemilinear σ).comm, hG.2, fun n q => ⟨mem_R_of_semilinear_transport L (toTwistedSemilinear σ) (fromTwistedSemilinear σ)
      (fun _ => rfl) X (twistFrame σ X) (fun _ => rfl) n q, fun h => ?_⟩⟩
  exact mem_R_of_semilinear_transport L (fromTwistedSemilinear σ) (toTwistedSemilinear σ) (fun _ => rfl) (twistFrame σ X) X
    (fun _ => rfl) n _ h

end ArithmeticCore.ValuedFunctionFields.Pair
