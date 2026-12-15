/- Reading edition
Defines substitution by a matrix of indeterminates, computes its coefficient derivatives,
and identifies the selected Jacobian determinant at the identity with the transformation
determinant.
-/

import P.Hypersurfaces.H.HypersurfaceReductionFrames
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces2

def matrixOfEntries {n : ℕ} {A : Type} (x : Fin n × Fin n → A) : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => x (i, j)

def universalSubstitution {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  subst (matrixOfEntries (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)

theorem eval_variable_matrix {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) :
    (matrixOfEntries (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).map (eval x) = matrixOfEntries x := by
  ext i j
  simp [matrixOfEntries]

theorem map_eval_map_constant {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) (F : MvPolynomial (Fin n) R) :
    map (eval x) (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = F := by
  rw [map_map]
  have h : (eval x).comp (C : R →+* MvPolynomial (Fin n × Fin n) R) = RingHom.id R := by
    ext a
    simp
  rw [h, map_id]

theorem eval_universal_substitution (specializeParams4 : SubstitutionLaws) {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R)
    (F : MvPolynomial (Fin n) R) : map (eval x) (universalSubstitution F) = subst (matrixOfEntries x) F := by
  have h := ((specializeParams4 n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.1 R (eval x)).1
    (matrixOfEntries (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  rw [eval_variable_matrix, map_eval_map_constant] at h
  exact h

theorem pderiv_universal_substitution_coeff (specializeParams4 : SubstitutionLaws) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (r : Fin n × Fin n) (α : MultiIndex n) :
    pderiv r ((universalSubstitution F).coeff α) = (X r.2 * universalSubstitution (pderiv r.1 F)).coeff α := by
  classical
  have h1 := ((specializeParams4 n (MvPolynomial (Fin n × Fin n) R) (universalSubstitution F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (specializeParams4 n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : coeffDerivation2 (pderiv r : Derivation R (MvPolynomial (Fin n × Fin n) R) (MvPolynomial (Fin n × Fin n) R))
      (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (matrixOfEntries (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  have h5 : subst (matrixOfEntries (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
      (0 : MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)) = 0 := by
    unfold subst
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold universalSubstitution
  rw [h4]
  congr 1
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (matrixOfEntries (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 r.2) = 1 :=
      pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (matrixOfEntries (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 j) = 0 :=
      pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (matrixOfEntries (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) i j) = 0 :=
      pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem eval_universal_det_product (specializeParams4 : SubstitutionLaws) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → MultiIndex n) (x : Fin n × Fin n → R) :
    eval x ((matrixOfEntries (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).det * (trans I (universalSubstitution F)).det) =
      (matrixOfEntries x).det * (trans I (subst (matrixOfEntries x) F)).det := by
  have h := ((specializeParams4 n (MvPolynomial (Fin n × Fin n) R) (universalSubstitution F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [eval_universal_substitution specializeParams4] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, eval_variable_matrix, h]

theorem eval_jacobian_det_at_identity (specializeParams4 : SubstitutionLaws) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → MultiIndex n) (x : Fin n × Fin n → R) (hx : matrixOfEntries x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((universalSubstitution F).coeff (I q))).det = (trans I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((universalSubstitution F).coeff (I q))) = (X r.2 * pderiv r.1 F).coeff (I q)
  rw [pderiv_universal_substitution_coeff specializeParams4, ← coeff_map, map_mul, map_X, eval_universal_substitution specializeParams4, hx, (specializeParams4 n R (pderiv r.1 F)).1]

theorem exists_substitution_of_trans_and_lift : SubstitutionLaws → NonzeroTransDet → Lift → NormalizedFrameExists := by
  intro specializeParams4 tr li n d k L _ _ _ _ _ O F hd hO hF hG
  classical
  obtain ⟨F₀, rfl, hs⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  have hF₀ : F₀.IsHomogeneous d := IsHomogeneous.of_map O.subtype_injective hF
  haveI : CharZero (IsLocalRing.ResidueField O) :=
    charZero_of_injective_ringHom ((IsLocalRing.residue O).comp f).injective
  have hb := (specializeParams4 n O F₀).2.2.2.2.2.1 (IsLocalRing.ResidueField O) (IsLocalRing.residue O)
  obtain ⟨I, hI⟩ := tr n d (IsLocalRing.ResidueField O) (map (IsLocalRing.residue O) F₀) hd
    (hF₀.map _) (hb.2.2.2.2 hs)
  have hu : IsUnit (trans I F₀).det := by
    rw [hb.2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hI
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hI
  let x₀ : Fin n × Fin n → O := fun r => (1 : Matrix (Fin n) (Fin n) O) r.1 r.2
  have hx₀ : matrixOfEntries x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin n × Fin n) (fun q => (universalSubstitution F₀).coeff (I q))
    ((matrixOfEntries (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) O)).det * (trans I (universalSubstitution F₀)).det) x₀ (by
      rw [map_mul, eval_universal_det_product specializeParams4, eval_jacobian_det_at_identity specializeParams4 F₀ I x₀ hx₀, hx₀, (specializeParams4 n O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [eval_universal_det_product specializeParams4] at hx2
  have h1 : IsUnit (matrixOfEntries x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (trans I (subst (matrixOfEntries x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin n) O := Matrix.GeneralLinearGroup.mk'' (matrixOfEntries x) h1
  let g : GL (Fin n) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (matrixOfEntries x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : subst g.val (map O.subtype F₀) = map O.subtype (subst (matrixOfEntries x) F₀) := by
    rw [hg]
    exact (((specializeParams4 n O F₀).2.2.2.2.2.1 L O.subtype).1 (matrixOfEntries x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (matrixOfEntries x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← eval_universal_substitution specializeParams4, coeff_map, ← hc]
    rfl
  · rw [hsub, ((specializeParams4 n O (subst (matrixOfEntries x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end SmoothHypersurfaces2
