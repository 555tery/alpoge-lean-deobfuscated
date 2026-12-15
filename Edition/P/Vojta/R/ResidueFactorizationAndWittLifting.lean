/- Reading edition
Normalizes irreducible factors, proves their irreducibility over Witt coordinate fraction
fields, and lifts residue roots to Witt frames with compatibility under truncation.
-/

module
public import P.Vojta.L.LaurentFrameFrobeniusDecompositions
public import P.Vojta.W.WittVectorHenselLifting
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses.WittLifting
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.WittConstruction ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section ImportedGeneralCase
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem comp_evalParamsVars2 (φ : S →+* S') (c : γ → S) (x : ι → S) :
    φ.comp (evaluationHom2 c x) = evaluationHom2 (φ ∘ c) (φ ∘ x) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evaluationHom2]
  · intro i; cases i <;> simp [evaluationHom2]

theorem map_evalParamsVars2 (φ : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    φ (evaluationHom2 c x f) = evaluationHom2 (φ ∘ c) (φ ∘ x) f := by
  rw [← comp_evalParamsVars2]; rfl

theorem map_evalCoeffPoly3 (φ : S →+* S') (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    φ (evalCoeffPoly c x Θ a) = evalCoeffPoly (φ ∘ c) (φ ∘ x) (φ Θ) a := by
  simp only [evalCoeffPoly, Polynomial.hom_eval₂, comp_evalParamsVars2]

theorem vanishesOnIdeal_comp2 {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (φ : S →+* S')
    (h : VanishesOnIdeal I c) : VanishesOnIdeal I (φ ∘ c) := by
  intro g hg
  have e : aeval (φ ∘ c) g = φ.toIntAlgHom (aeval c g) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; rfl
  rw [e, h g hg, map_zero]

theorem isPoint_map2 {Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (φ : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S} {v : Φ → S} (h : IsPoint2 𝓜 c T Θ v) :
    IsPoint2 𝓜 (φ ∘ c) (φ ∘ T) (φ Θ) (φ ∘ v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [← map_evalParamsVars2]; exact h1.map φ, by rw [← map_evalCoeffPoly3, h2, map_zero], fun f => ?_⟩
  simp only [Function.comp_apply]
  rw [← map_evalParamsVars2, ← map_evalCoeffPoly3, ← map_mul, h3 f]

end ImportedGeneralCase

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem iterate_verschiebung_mul2 (j : ℕ) (z u : WittVector p R) :
    WittVector.verschiebung^[j] z * u =
      WittVector.verschiebung^[j] (z * WittVector.frobenius^[j] u) := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, ← WittVector.verschiebung_mul_frobenius,
      ← Function.iterate_succ_apply' WittVector.frobenius]
    exact (Function.iterate_succ_apply _ _ _).symm

theorem coeff_zero_iterate_frobenius7 [CharP R p] (u : WittVector p R) (j : ℕ) :
    (WittVector.frobenius^[j] u).coeff 0 = u.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem eq_zero_of_mul_eq_zero_of_isUnit_coeff_zero [CharP R p] {e u : WittVector p R} (he : e * u = 0)
    (hu : IsUnit (u.coeff 0)) : e = 0 := by
  have key : ∀ j, ∀ i < j, e.coeff i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih i hi
      · have h1 : (e * u).coeff i = e.coeff i * u.coeff 0 ^ p ^ i := by
          rw [WittVector.eq_iterate_verschiebung ih, iterate_verschiebung_mul2]
          have h2 :=
            WittVector.iterate_verschiebung_coeff (e.shift i * WittVector.frobenius^[i] u) i 0
          rw [zero_add] at h2
          rw [h2, WittVector.mul_coeff_zero, coeff_zero_iterate_frobenius7, WittVector.shift_coeff,
            add_zero, ← WittVector.eq_iterate_verschiebung ih]
        rw [he, WittVector.zero_coeff] at h1
        exact ((hu.pow _).mul_left_eq_zero).mp h1.symm
  ext i
  rw [WittVector.zero_coeff]
  exact key (i + 1) i (Nat.lt_succ_self i)

theorem witt_root_unique_of_isUnit_derivative [CharP R p] (g : Polynomial (WittVector p R)) {a b : WittVector p R}
    (ha : g.eval a = 0) (hb : g.eval b = 0) (h0 : a.coeff 0 = b.coeff 0)
    (hu : IsUnit (((Polynomial.derivative g).eval a).coeff 0)) : b = a := by
  obtain ⟨r, hr⟩ := Polynomial.binomExpansion g a (b - a)
  rw [add_sub_cancel, hb, ha] at hr
  have hz : (b - a).coeff 0 = 0 := by
    have := map_sub (WittVector.constantCoeff (p := p) (R := R)) b a
    simp only [WittVector.constantCoeff_apply] at this
    rw [this, h0, sub_self]
  have hm : (b - a) * ((Polynomial.derivative g).eval a + r * (b - a)) = 0 := by
    linear_combination -hr
  refine sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_isUnit_coeff_zero hm ?_)
  rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hz, mul_zero, add_zero]
  exact hu

theorem isUnit_of_isUnit_coeff_zero [CharP R p] {x : WittVector p R}
    (h : IsUnit (x.coeff 0)) : IsUnit x :=
  ⟨WittVector.mkUnit (a := h.unit) (A := x) rfl, rfl⟩

theorem coeff_eq_below_of_truncate_eq {n : ℕ} {a b : WittVector p R}
    (h : WittVector.truncate n a = WittVector.truncate n b) : WittCoeffAgreement n a b := by
  intro j hj
  have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this

theorem truncate_eq_of_coeff_eq_below {n : ℕ} {a b : WittVector p R} (h : WittCoeffAgreement n a b) :
    WittVector.truncate n a = WittVector.truncate n b :=
  TruncatedWittVector.ext fun i => by
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i i.2]

end Witt

section Factors
variable {k : Type} [Field k] {s : ℕ}

def factorList (q : Polynomial (MvPolynomial (Fin s) k)) :
    List (Polynomial (MvPolynomial (Fin s) k)) :=
  (UniqueFactorizationMonoid.factors q).toList

def monicFactor (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (factorList q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  (factorList q).get i * Polynomial.C (Ring.inverse ((factorList q).get i).leadingCoeff)

def cofactor2 (q : Polynomial (MvPolynomial (Fin s) k)) (i : Fin (factorList q).length) :
    Polynomial (MvPolynomial (Fin s) k) :=
  ∏ j ∈ Finset.univ.erase i, monicFactor q j

variable {q : Polynomial (MvPolynomial (Fin s) k)}

theorem get_factor_dvd (i : Fin (factorList q).length) : (factorList q).get i ∣ q :=
  UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toList.mp (List.get_mem _ _))

theorem irreducible_get_factor (i : Fin (factorList q).length) :
    Irreducible ((factorList q).get i) :=
  UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.mp (List.get_mem _ _))

theorem isUnit_factor_leadingCoeff (hq : q.Monic) (i : Fin (factorList q).length) :
    IsUnit ((factorList q).get i).leadingCoeff := by
  obtain ⟨r, hr⟩ := get_factor_dvd i
  have h := congrArg Polynomial.leadingCoeff hr
  rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h.symm⟩

theorem isUnit_C_inverse_factor_leadingCoeff (hq : q.Monic) (i : Fin (factorList q).length) :
    IsUnit (Polynomial.C (Ring.inverse ((factorList q).get i).leadingCoeff)) :=
  Polynomial.isUnit_C.mpr (Ring.inverse_unit (isUnit_factor_leadingCoeff hq i).unit ▸
    (isUnit_factor_leadingCoeff hq i).unit⁻¹.isUnit)

theorem monicFactor_monic (hq : q.Monic) (i : Fin (factorList q).length) :
    (monicFactor q i).Monic := by
  have hu := isUnit_factor_leadingCoeff hq i
  unfold monicFactor Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Ring.mul_inverse_cancel _ hu]

theorem monicFactor_irreducible (hq : q.Monic) (i : Fin (factorList q).length) :
    Irreducible (monicFactor q i) :=
  (associated_mul_unit_right ((factorList q).get i) _ (isUnit_C_inverse_factor_leadingCoeff hq i)).irreducible_iff.mp
    (irreducible_get_factor i)

theorem prod_monicFactor_eq (hq : q.Monic) : ∏ i, monicFactor q i = q := by
  refine Polynomial.eq_of_monic_of_associated
    (Polynomial.monic_prod_of_monic _ _ fun i _ => monicFactor_monic hq i) hq ?_
  have h1 : Associated (∏ i, monicFactor q i) (∏ i, (factorList q).get i) :=
    Associated.prod _ _ _ fun i _ => associated_mul_unit_left _ _ (isUnit_C_inverse_factor_leadingCoeff hq i)
  have h2 : ∏ i, (factorList q).get i = (UniqueFactorizationMonoid.factors q).prod := by
    rw [← List.prod_ofFn, List.ofFn_get, factorList, Multiset.prod_toList]
  rw [h2] at h1
  exact h1.trans (UniqueFactorizationMonoid.factors_prod hq.ne_zero)

theorem monicFactor_mul_cofactor (hq : q.Monic) (i : Fin (factorList q).length) :
    monicFactor q i * cofactor2 q i = q := by
  rw [cofactor2, Finset.mul_prod_erase _ _ (Finset.mem_univ i), prod_monicFactor_eq hq]

end Factors

section Degrees
variable {k : Type} [Field k]

theorem totalDegree_aeval_le_of_degree_le_one {R σ τ : Type} [CommRing R] [Algebra R k]
    (g : σ → MvPolynomial τ k) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ R) :
    (aeval g f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (g i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i :=
        Finset.sum_le_sum fun i _ =>
          (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ f.totalDegree := le_totalDegree hd

theorem totalDegree_evalParamsVars_le {γ σ : Type} (e : γ → k) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    (evaluationHom2 (fun g => C (e g)) (X : σ → MvPolynomial σ k) f).totalDegree ≤ f.totalDegree := by
  have h : evaluationHom2 (fun g => C (e g)) (X : σ → MvPolynomial σ k) f =
      aeval (Sum.elim (fun g => C (e g)) X) f := by
    simp only [evaluationHom2, aeval_def, coe_eval₂Hom]
    exact congrArg (fun φ => eval₂ φ _ f) (algebraMap_int_eq _).symm
  rw [h]
  exact totalDegree_aeval_le_of_degree_le_one _ (fun i => by cases i <;> simp [totalDegree_C, totalDegree_X]) f

theorem totalDegree_optionEquivLeft_symm_le {s : ℕ} (q : Polynomial (MvPolynomial (Fin s) k)) (g : ℕ)
    (h1 : q.natDegree ≤ g) (h2 : ∀ i, (q.coeff i).totalDegree ≤ g) :
    ((optionEquivLeft k (Fin s)).symm q).totalDegree ≤ 2 * g := by
  rw [optionEquivLeft_symm_apply]
  conv_lhs => rw [q.as_sum_support]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aevalTower_C,
    Polynomial.aevalTower_X]
  refine (totalDegree_mul _ _).trans ?_
  have h3 := totalDegree_rename_le (R := k) Option.some (q.coeff i)
  have h4 := totalDegree_pow (X none : MvPolynomial (Option (Fin s)) k) i
  rw [totalDegree_X, mul_one] at h4
  have h5 : i ≤ g := (Polynomial.le_natDegree_of_mem_supp i hi).trans h1
  have := h2 i
  omega

theorem aeval_optionEquivLeft_symm {R σ : Type} [CommRing R] [Algebra k R] (y : Option σ → R)
    (P : Polynomial (MvPolynomial σ k)) :
    aeval y ((optionEquivLeft k σ).symm P) =
      (P.map (aeval (y ∘ some) : MvPolynomial σ k →ₐ[k] R).toRingHom).eval (y none) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, Polynomial.map_add, Polynomial.eval_add]
  | monomial i x =>
    rw [optionEquivLeft_symm_apply, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aevalTower_C, Polynomial.aevalTower_X, map_mul, map_pow, aeval_rename,
      aeval_X, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rfl

end Degrees

theorem irreducible_map_of_monic_of_leftInverse {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] (ι : A →+* B) (ρ : B →+* A) (hρ : ρ.comp ι = RingHom.id A) {f : Polynomial A}
    (hm : f.Monic) (hf : Irreducible f) : Irreducible (f.map ι) := by
  have hm' : (f.map ι).Monic := hm.map ι
  have hMapMapEq : ∀ q : Polynomial A, (q.map ι).map ρ = q := fun q => by
    rw [Polynomial.map_map, hρ, Polynomial.map_id]
  have key : ∀ x : Polynomial B, IsUnit x.leadingCoeff → IsUnit (x.map ρ) → IsUnit x := by
    intro x hx hxu
    have hMapLeadingCoeffNeZero : ρ x.leadingCoeff ≠ 0 := (hx.map ρ).ne_zero
    have hd : (x.map ρ).natDegree = x.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero ρ hMapLeadingCoeffNeZero
    have h0 : x.natDegree = 0 := hd ▸ Polynomial.natDegree_eq_zero_of_isUnit hxu
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.leadingCoeff, h0] at hx
    exact Polynomial.isUnit_C.mpr hx
  refine ⟨fun hu => hf.not_isUnit ?_, fun a b hab => ?_⟩
  · have := hu.map (Polynomial.mapRingHom ρ)
    rwa [Polynomial.coe_mapRingHom, hMapMapEq] at this
  · have hab' : f = a.map ρ * b.map ρ := by rw [← Polynomial.map_mul, ← hab, hMapMapEq]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hm'.leadingCoeff]
    rcases hf.isUnit_or_isUnit hab' with h | h
    · exact Or.inl (key a (isUnit_iff_exists_inv.mpr ⟨_, hlead⟩) h)
    · exact Or.inr (key b (isUnit_iff_exists_inv'.mpr ⟨_, hlead⟩) h)

section CombinationSystem
variable (k : Type) [Field k] (s n : ℕ)

abbrev TruncatedWittCoordPolynomial : Type := CoordPolynomial k fun _ : Fin s => n

abbrev LevelFractionField : Type := FractionRing (TruncatedWittCoordPolynomial k s n)

def zeroCoordIdx6 (hn : 0 < n) (l : Fin s) : CoordIndex fun _ : Fin s => n := ⟨(l, 0), hn⟩

def renameToZeroCoord (hn : 0 < n) : MvPolynomial (Fin s) k →ₐ[k] TruncatedWittCoordPolynomial k s n :=
  rename (zeroCoordIdx6 s n hn)

def levelProjection : TruncatedWittCoordPolynomial k s n →ₐ[k] MvPolynomial (Fin s) k :=
  aeval fun v : CoordIndex (fun _ : Fin s => n) => if v.1.2 = 0 then X v.1.1 else 0

theorem levelProjection_comp_levelInclusion (hn : 0 < n) :
    (levelProjection k s n).toRingHom.comp (renameToZeroCoord k s n hn).toRingHom =
      RingHom.id _ := by
  have h : (levelProjection k s n).comp (renameToZeroCoord k s n hn) = AlgHom.id k _ :=
    MvPolynomial.algHom_ext fun l => by
      rw [AlgHom.comp_apply, renameToZeroCoord, rename_X, levelProjection, aeval_X]
      simp [zeroCoordIdx6]
  exact RingHom.ext fun x => AlgHom.congr_fun h x

theorem levelInclusion_injective (hn : 0 < n) : Function.Injective (renameToZeroCoord k s n hn) :=
  rename_injective _ fun l l' h => by
    simpa [zeroCoordIdx6] using congrArg (fun v : CoordIndex (fun _ : Fin s => n) => v.1.1) h

def levelFractionHom (hn : 0 < n) : MvPolynomial (Fin s) k →+* LevelFractionField k s n :=
  (algebraMap (TruncatedWittCoordPolynomial k s n) (LevelFractionField k s n)).comp (renameToZeroCoord k s n hn).toRingHom

def mappedMonicFactor (q : Polynomial (MvPolynomial (Fin s) k)) (hn : 0 < n)
    (i : Fin (factorList q).length) : Polynomial (LevelFractionField k s n) :=
  (monicFactor q i).map (levelFractionHom k s n hn)

theorem mappedMonicFactor_irreducible {q : Polynomial (MvPolynomial (Fin s) k)} (hq : q.Monic)
    (hn : 0 < n) (i : Fin (factorList q).length) : Irreducible (mappedMonicFactor k s n q hn i) := by
  rw [mappedMonicFactor, levelFractionHom, ← Polynomial.map_map]
  exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map
    ((monicFactor_monic hq i).map _)).mp
    (irreducible_map_of_monic_of_leftInverse _ _ (levelProjection_comp_levelInclusion k s n hn) (monicFactor_monic hq i)
      (monicFactor_irreducible hq i))

end CombinationSystem

section ModelLemmas
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ Unit)
  (c : γ → WittVector p (PrimeFieldClosure p))

def residueParamHom : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) (PrimeFieldClosure p) :=
  evaluationHom2 (fun g => C ((c g).coeff 0)) X

def residueDenominator2 : MvPolynomial (Fin s) (PrimeFieldClosure p) := residueParamHom (s := s) c 𝓜.dl

def residuePolynomial2 : Polynomial (MvPolynomial (Fin s) (PrimeFieldClosure p)) := 𝓜.W.map (residueParamHom c)

theorem residuePolynomial_monic : (residuePolynomial2 𝓜 c).Monic := 𝓜.monic.1.map _

theorem comp_residue_params_eq_algebra_map {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S) :
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S) ∘ (fun g => C ((c g).coeff 0)) =
      fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0) := by
  funext g
  simp only [Function.comp_apply, RingHom.coe_coe]
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

theorem evalParamsVars_residue_eq {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S) (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evaluationHom2 (fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0)) (fun l => ψ (X l)) f =
      ψ (residueParamHom c f) := by
  have h := map_evalParamsVars2 (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S) (fun g => C ((c g).coeff 0)) X f
  rw [comp_residue_params_eq_algebra_map] at h
  rw [residueParamHom]
  exact h.symm

theorem evalCoeffPoly_residue_eq_eval_map {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S) (θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalCoeffPoly (fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0)) (fun l => ψ (X l)) θ a =
      ((a.map (residueParamHom c)).map (ψ : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S)).eval θ := by
  rw [Polynomial.map_map, Polynomial.eval_map, evalCoeffPoly, residueParamHom, comp_evalParamsVars2, comp_residue_params_eq_algebra_map]
  rfl

abbrev baseChangeParams (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] : γ → WittVector p S :=
  fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)

theorem constantCoeff_comp_baseChangeParams (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] :
    WittVector.constantCoeff ∘ baseChangeParams c S = fun g => algebraMap (PrimeFieldClosure p) S ((c g).coeff 0) := by
  funext g; simp [WittVector.map_coeff]

def evalResidueVars {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S) :
    MvPolynomial (Fin s) (PrimeFieldClosure p) →ₐ[PrimeFieldClosure p] S :=
  aeval fun l => (T l).coeff 0

theorem coeff_zero_eval_params_vars {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (evaluationHom2 (baseChangeParams c S) T f).coeff 0 = evalResidueVars T (residueParamHom c f) := by
  have h := map_evalParamsVars2 WittVector.constantCoeff (baseChangeParams c S) T f
  rw [constantCoeff_comp_baseChangeParams] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => evalResidueVars T (X l) := by
    funext l; simp [evalResidueVars]
  rw [← WittVector.constantCoeff_apply, h, hx, evalParamsVars_residue_eq]

theorem coeff_zero_evalCoeffPoly {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (T : CoordinateFamily p (Fin s) S) (θ : WittVector p S) (a : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    (evalCoeffPoly (baseChangeParams c S) T θ a).coeff 0 =
      ((a.map (residueParamHom c)).map (evalResidueVars T : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* S)).eval
        (θ.coeff 0) := by
  have h := map_evalCoeffPoly3 WittVector.constantCoeff (baseChangeParams c S) T θ a
  rw [constantCoeff_comp_baseChangeParams] at h
  have hx : (⇑WittVector.constantCoeff ∘ T) = fun l => evalResidueVars T (X l) := by
    funext l; simp [evalResidueVars]
  rw [← WittVector.constantCoeff_apply, h, hx, evalCoeffPoly_residue_eq_eval_map, WittVector.constantCoeff_apply]

variable {c}

theorem exists_wittFrameRealization_of_residue_root {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelRelationsHold 𝓜 I)
    (hc : VanishesOnIdeal I c) {F : Type} [Field F] [Algebra (PrimeFieldClosure p) F] (T : CoordinateFamily p (Fin s) F) (r : F)
    (hd : evalResidueVars T (residueDenominator2 𝓜 c) ≠ 0)
    (hr : ((residuePolynomial2 𝓜 c).map (evalResidueVars T : MvPolynomial (Fin s) (PrimeFieldClosure p) →+* F)).eval r = 0) :
    ∃ (Θ : WittVector p F) (v : CoordinateFamily p Φ F), Θ.coeff 0 = r ∧ IsWittPoint 𝓜 p c T Θ v := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (PrimeFieldClosure p) F).injective p
  have hInIdeal : VanishesOnIdeal I (fun g => algebraMap (PrimeFieldClosure p) F ((c g).coeff 0)) :=
    vanishesOnIdeal_comp2 ((algebraMap (PrimeFieldClosure p) F).comp WittVector.constantCoeff) hc
  have hUnit : IsUnit (evaluationHom2 (fun g => algebraMap (PrimeFieldClosure p) F ((c g).coeff 0))
      (fun l => evalResidueVars T (X l)) 𝓜.dl) := by
    rw [evalParamsVars_residue_eq]; exact hd.isUnit
  have hEvalEq : evalCoeffPoly (fun g => algebraMap (PrimeFieldClosure p) F ((c g).coeff 0)) (fun l => evalResidueVars T (X l)) r
      𝓜.W = 0 := by
    rw [evalCoeffPoly_residue_eq_eval_map]; exact hr
  have hLift29 := (hM F _ _ r (fun f => ↑hUnit.unit⁻¹ * evalCoeffPoly (fun g => algebraMap (PrimeFieldClosure p) F
    ((c g).coeff 0)) (fun l => evalResidueVars T (X l)) r (𝓜.el f)) hInIdeal hUnit hEvalEq
    (fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])).1
  rw [evalCoeffPoly_residue_eq_eval_map] at hLift29
  obtain ⟨Θ, hΘ, hTheta⟩ := PolynomialRootLifting.polynomial_root_lifting p F 1 (𝓜.W.map (evaluationHom2 (baseChangeParams c F) T))
    (WittVector.teichmuller p r) one_pos
    (by
      intro j hj
      obtain rfl : j = 0 := by omega
      rw [Polynomial.eval_map, WittVector.zero_coeff]
      change (evalCoeffPoly (baseChangeParams c F) T _ 𝓜.W).coeff 0 = 0
      rw [coeff_zero_evalCoeffPoly, WittVector.teichmuller_coeff_zero]
      exact hr)
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit ((evalCoeffPoly (baseChangeParams c F) T _ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [coeff_zero_evalCoeffPoly, WittVector.teichmuller_coeff_zero]
      exact hLift29)
  have hdl : IsUnit (evaluationHom2 (baseChangeParams c F) T 𝓜.dl) :=
    isUnit_of_isUnit_coeff_zero (by rw [coeff_zero_eval_params_vars]; exact hd.isUnit)
  refine ⟨Θ, fun f => ↑hdl.unit⁻¹ * evalCoeffPoly (baseChangeParams c F) T Θ (𝓜.el f),
    (hTheta 0 one_pos).trans (WittVector.teichmuller_coeff_zero _ _), hdl, ?_, fun f => ?_⟩
  · rw [Polynomial.eval_map] at hΘ; exact hΘ
  · rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

def truncateFamily {F : Type} [CommRing F] (n : ℕ) (T : CoordinateFamily p (Fin s) F) : CoordinateFamily p (Fin s) F :=
  fun l => WittVector.mk p fun j => if j < n then (T l).coeff j else 0

theorem exists_glb_finite_approx {I : Ideal (MvPolynomial γ ℤ)} (hM : ModelRelationsHold 𝓜 I)
    (hc : VanishesOnIdeal I c) {n : ℕ} (hn : 0 < n) {F : Type} [Field F] [Algebra (PrimeFieldClosure p) F]
    {T : CoordinateFamily p (Fin s) F} {Θ : WittVector p F} {v : CoordinateFamily p Φ F} (h : IsWittPoint 𝓜 p c T Θ v) :
    ∃ (thetaBase2 : WittVector p F) (v' : CoordinateFamily p Φ F), IsWittPoint 𝓜 p c (truncateFamily n T) thetaBase2 v' ∧
      thetaBase2.coeff 0 = Θ.coeff 0 ∧ ∀ f, WittCoeffAgreement n (v' f) (v f) := by
  have : CharP F p := charP_of_injective_ringHom (algebraMap (PrimeFieldClosure p) F).injective p
  obtain ⟨hdl, hW, hPointAux⟩ := h
  let tr : WittVector p F →+* TruncatedWittVector p n F := WittVector.truncate n
  have hT : tr ∘ truncateFamily n T = tr ∘ T := funext fun l =>
    truncate_eq_of_coeff_eq_below fun j hj => by simp [truncateFamily, hj]
  have hInIdeal : VanishesOnIdeal I (baseChangeParams c F) :=
    vanishesOnIdeal_comp2 (WittVector.map (algebraMap (PrimeFieldClosure p) F)) hc
  have hTrace : ∀ θ a, tr (evalCoeffPoly (baseChangeParams c F) (truncateFamily n T) θ a) =
      tr (evalCoeffPoly (baseChangeParams c F) T θ a) := fun θ a => by
    rw [map_evalCoeffPoly3, map_evalCoeffPoly3, hT]
  have hat : ∀ f, tr (evaluationHom2 (baseChangeParams c F) (truncateFamily n T) f) =
      tr (evaluationHom2 (baseChangeParams c F) T f) := fun f => by
    rw [map_evalParamsVars2, map_evalParamsVars2, hT]
  have h0 : ∀ {a b : WittVector p F}, tr a = tr b → a.coeff 0 = b.coeff 0 := fun h =>
    coeff_eq_below_of_truncate_eq h 0 hn
  have hLift29 := (hM _ (baseChangeParams c F) T Θ v hInIdeal hdl hW hPointAux).1
  obtain ⟨thetaBase2, hThetaSpec, hThetaTr⟩ := PolynomialRootLifting.polynomial_root_lifting p F n
    (𝓜.W.map (evaluationHom2 (baseChangeParams c F) (truncateFamily n T))) Θ hn
    (by
      rw [Polynomial.eval_map]
      apply coeff_eq_below_of_truncate_eq
      change tr (evalCoeffPoly (baseChangeParams c F) (truncateFamily n T) Θ 𝓜.W) = tr 0
      rw [hTrace, hW])
    (by
      rw [Polynomial.derivative_map, Polynomial.eval_map]
      change IsUnit
        ((evalCoeffPoly (baseChangeParams c F) (truncateFamily n T) Θ (Polynomial.derivative 𝓜.W)).coeff 0)
      rw [h0 (hTrace Θ _)]
      exact hLift29.map WittVector.constantCoeff)
  have hUnitN : IsUnit (evaluationHom2 (baseChangeParams c F) (truncateFamily n T) 𝓜.dl) :=
    isUnit_of_isUnit_coeff_zero (by rw [h0 (hat _)]; exact hdl.map WittVector.constantCoeff)
  have hTrEq : tr thetaBase2 = tr Θ := truncate_eq_of_coeff_eq_below hThetaTr
  refine ⟨thetaBase2, fun f => ↑hUnitN.unit⁻¹ * evalCoeffPoly (baseChangeParams c F) (truncateFamily n T) thetaBase2 (𝓜.el f),
    ⟨hUnitN, by rw [Polynomial.eval_map] at hThetaSpec; exact hThetaSpec,
      fun f => by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩, hThetaTr 0 hn, fun f => ?_⟩
  apply coeff_eq_below_of_truncate_eq
  apply (hdl.map tr).mul_left_cancel
  have e1 : evaluationHom2 (baseChangeParams c F) (truncateFamily n T) 𝓜.dl * (↑hUnitN.unit⁻¹ *
      evalCoeffPoly (baseChangeParams c F) (truncateFamily n T) thetaBase2 (𝓜.el f)) =
        evalCoeffPoly (baseChangeParams c F) (truncateFamily n T) thetaBase2 (𝓜.el f) := by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have e2 : tr (evalCoeffPoly (baseChangeParams c F) (truncateFamily n T) thetaBase2 (𝓜.el f)) =
      tr (evalCoeffPoly (baseChangeParams c F) T Θ (𝓜.el f)) := by
    rw [map_evalCoeffPoly3, map_evalCoeffPoly3, hT, hTrEq]
  calc tr (evaluationHom2 (baseChangeParams c F) T 𝓜.dl) * tr (↑hUnitN.unit⁻¹ *
        evalCoeffPoly (baseChangeParams c F) (truncateFamily n T) thetaBase2 (𝓜.el f)) =
        tr (evaluationHom2 (baseChangeParams c F) (truncateFamily n T) 𝓜.dl * (↑hUnitN.unit⁻¹ *
          evalCoeffPoly (baseChangeParams c F) (truncateFamily n T) thetaBase2 (𝓜.el f))) := by rw [← hat, ← map_mul]
    _ = tr (evalCoeffPoly (baseChangeParams c F) T Θ (𝓜.el f)) := (congrArg tr e1).trans e2
    _ = tr (evaluationHom2 (baseChangeParams c F) T 𝓜.dl) * tr (v f) := by rw [← map_mul, hPointAux f]

end ModelLemmas

end ArithmeticCore.V.FourPointHypotheses.WittLifting
