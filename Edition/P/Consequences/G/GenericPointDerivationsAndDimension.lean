/- Reading edition
Constructs the generic point of a prime polynomial ideal, realises tangent vectors as
derivations, and bounds independent tangent families by transcendence degree.
-/

module
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.GenericFrameRigidity
open MvPolynomial TrivSqZeroExt

variable {k : Type} [Field k] {r : ℕ}

abbrev CoordinateFractionField (J : Ideal (MvPolynomial (Fin (r + 1)) k)) : Type :=
  FractionRing (MvPolynomial (Fin (r + 1)) k ⧸ J)

def genericCoords (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime] : Fin (r + 1) → CoordinateFractionField J :=
  fun l => algebraMap _ _ (Ideal.Quotient.mk J (X l))

variable (J : Ideal (MvPolynomial (Fin (r + 1)) k)) [J.IsPrime]

theorem aeval_generic_coords (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (genericCoords J) p = algebraMap _ (CoordinateFractionField J) (Ideal.Quotient.mk J p) := by
  have h : aeval (genericCoords J) =
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin (r + 1)) k ⧸ J) (CoordinateFractionField J)).comp
        (Ideal.Quotient.mkₐ k J) :=
    algHom_ext fun l => by simp [genericCoords]
  exact DFunLike.congr_fun h p

theorem aeval_generic_point_zero_iff_mem (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (genericCoords J) p = 0 ↔ p ∈ J := by
  rw [aeval_generic_coords, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem adjoin_generic_point_eq_top : IntermediateField.adjoin k (Set.range (genericCoords J)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  have hmem : ∀ a : MvPolynomial (Fin (r + 1)) k ⧸ J,
      algebraMap _ (CoordinateFractionField J) a ∈ IntermediateField.adjoin k (Set.range (genericCoords J)) := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aeval_generic_coords]
    refine IntermediateField.algebra_adjoin_le_adjoin k _ ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin (r + 1)) k ⧸ J) z
  exact div_mem (hmem a) (hmem b)

private theorem exists_derivation_of_tangent_vector [CharZero k] {L : Type} [Field L] [Algebra k L]
    [Algebra (MvPolynomial (Fin (r + 1)) k ⧸ J) L] [IsScalarTower k (MvPolynomial (Fin (r + 1)) k ⧸ J) L]
        [IsFractionRing (MvPolynomial (Fin (r + 1)) k ⧸ J) L]
    (x : Fin (r + 1) → L) (hxl : ∀ l, x l = algebraMap _ L (Ideal.Quotient.mk J (X l))) (φ : Fin (r + 1) → L)
    (h : ∀ s ∈ J, ∑ l, aeval x (pderiv l s) * φ l = 0) :
    ∃ D : Derivation k L L, ∀ l, D (x l) = φ l := by
  classical
  have hx : ∀ p, aeval x p = algebraMap _ L (Ideal.Quotient.mk J p) := by
    have h' : aeval x = (IsScalarTower.toAlgHom k (MvPolynomial (Fin (r + 1)) k ⧸ J) L).comp (Ideal.Quotient.mkₐ k J) :=
      algHom_ext fun l => by simp [hxl]
    exact fun p => DFunLike.congr_fun h' p
  let σ₀ : MvPolynomial (Fin (r + 1)) k →ₐ[k] TrivSqZeroExt L L := aeval fun l => inl (x l) + inr (φ l)
  have hSigmaFst : ∀ p, (σ₀ p).fst = algebraMap _ L (Ideal.Quotient.mk J p) := by
    have hcomp : (fstHom k L L).comp σ₀ = aeval x := algHom_ext fun l => by simp [σ₀]
    exact fun p => (DFunLike.congr_fun hcomp p).trans (hx p)
  have hSigmaSnd : ∀ p, (σ₀ p).snd = ∑ l, aeval x (pderiv l p) * φ l := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [σ₀, algebraMap_eq_inl']
    | add p q hp hq => simp only [map_add, snd_add, hp, hq, add_mul, Finset.sum_add_distrib]
    | mul_X p i hp =>
      have hX : (σ₀ (X i)).snd = φ i := by simp [σ₀]
      have hd : ∀ l, aeval x (pderiv l (p * X i)) =
          (if i = l then aeval x p else 0) + x i * aeval x (pderiv l p) := by
        intro l
        rw [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          aeval_X]
        split_ifs <;> simp [mul_comm]
      rw [map_mul, snd_mul, hp, hSigmaFst, hSigmaFst, hX, ← hx, ← hxl, op_smul_eq_mul, smul_eq_mul, Finset.sum_mul]
      simp only [hd, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
  have hKer : ∀ s ∈ J, σ₀ s = 0 := fun s hs => by
    ext
    · rw [hSigmaFst, fst_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hs, map_zero]
    · rw [hSigmaSnd, snd_zero]
      exact h s hs
  let σA : (MvPolynomial (Fin (r + 1)) k ⧸ J) →ₐ[k] TrivSqZeroExt L L := Ideal.Quotient.liftₐ J σ₀ hKer
  have hSigmaAux4 : ∀ p, σA (Ideal.Quotient.mk J p) = σ₀ p := fun p => rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J), IsUnit (σA y) := by
    intro y
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (y : MvPolynomial (Fin (r + 1)) k ⧸ J)
    rw [isUnit_iff_isUnit_fst, ← hp, hSigmaAux4, hSigmaFst, isUnit_iff_ne_zero, hp]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr (nonZeroDivisors.coe_ne_zero y)
  let sigmaLift : L →+* TrivSqZeroExt L L :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J)) (g := σA.toRingHom) hunit
  have hLAux5 : ∀ a, sigmaLift (algebraMap _ L a) = σA a := fun a => IsLocalization.lift_eq _ _
  have hfst : ∀ z, (sigmaLift z).fst = z := by
    have key : (fstHom k L L).toRingHom.comp sigmaLift = RingHom.id _ := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin (r + 1)) k ⧸ J)) (RingHom.ext fun a => ?_)
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      change (sigmaLift (algebraMap _ L _)).fst = algebraMap _ L _
      rw [hLAux5, hSigmaAux4, hSigmaFst]
    exact fun z => RingHom.congr_fun key z
  have hk : ∀ c : k, sigmaLift (algebraMap k L c) = inl (algebraMap k L c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (r + 1)) k ⧸ J) L, hLAux5, σA.commutes, algebraMap_eq_inl']
    exact congrArg inl (IsScalarTower.algebraMap_apply k _ L c)
  let f : L →ₗ[k] L :=
    { toFun := fun z => (sigmaLift z).snd
      map_add' := fun a b => by simp
      map_smul' := fun c z => by
        change (sigmaLift (c • z)).snd = c • (sigmaLift z).snd
        rw [Algebra.smul_def, map_mul, hk, snd_mul, fst_inl, snd_inl, smul_zero, add_zero, smul_eq_mul,
          Algebra.smul_def] }
  refine ⟨Derivation.mk' f fun a b => ?_, fun l => ?_⟩
  · simp [f, snd_mul, hfst, smul_eq_mul]
    ring
  · change (sigmaLift (x l)).snd = φ l
    rw [hxl, hLAux5, hSigmaAux4]
    simp [σ₀]

theorem exists_derivation_of_tangent_relations [CharZero k] (φ : Fin (r + 1) → CoordinateFractionField J)
    (h : ∀ s ∈ J, ∑ l, aeval (genericCoords J) (pderiv l s) * φ l = 0) :
    ∃ D : Derivation k (CoordinateFractionField J) (CoordinateFractionField J), ∀ l, D (genericCoords J l) = φ l :=
  exists_derivation_of_tangent_vector J (genericCoords J) (fun _ => rfl) φ h

theorem card_tangent_family_le_trdeg [CharZero k] {ι₀ : Type} [Fintype ι₀] (v : ι₀ → Fin (r + 1) → CoordinateFractionField J)
    (hWitness : LinearIndependent (CoordinateFractionField J) v)
    (h : ∀ j, ∀ s ∈ J, ∑ l, aeval (genericCoords J) (pderiv l s) * v j l = 0) :
    (Fintype.card ι₀ : Cardinal) ≤
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (genericCoords J))) := by
  classical
  choose D hD using fun j => exists_derivation_of_tangent_relations J (v j) (h j)
  have hli : LinearIndependent (CoordinateFractionField J) D := by
    rw [Fintype.linearIndependent_iff] at hWitness ⊢
    intro g hg
    refine hWitness g (funext fun l => ?_)
    have hl := congrArg (fun d : Derivation k (CoordinateFractionField J) (CoordinateFractionField J) => d (genericCoords J l)) hg
    simpa [hD, Finset.sum_apply] using hl
  obtain ⟨n, y, hy⟩ := FieldDerivations.exists_finite_transcendence_basis (C := CoordinateFractionField J)
    (K := CoordinateFractionField J) (adjoin_generic_point_eq_top J)
  obtain ⟨b, -⟩ := FieldDerivations.exists_dual_derivation_basis2 (K := CoordinateFractionField J) hy
  have : Module.Finite (CoordinateFractionField J) (Derivation k (CoordinateFractionField J) (CoordinateFractionField J)) :=
    Module.Finite.of_basis b
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at hcard
  rw [adjoin_generic_point_eq_top, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast hcard

end ArithmeticResults.LogCotangent2.GenericFrameRigidity
