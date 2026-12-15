/- Reading edition
Proves the valuative general case for fields of finite transcendence degree over a number
field and transports it along ring isomorphisms by conjugating derivations and derivation
bases.
-/

import P.Arithmetic.A.ArithmeticSearchStatementInterfaces
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.Integral

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial Module ArithmeticCore.V.SchemeSetting2

namespace GeneralCaseTransferStep

theorem mem_valuationSubring_of_isIntegral2 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)
    (hO : ∀ q : ℚ, (q : K) ∈ O) {x : K} (hx : IsIntegral ℚ x) : x ∈ O := by
  obtain ⟨⟨m, hm⟩, hMaxBound⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) x hx
  have h1 : IsIntegral O ((m : K) * x) := by
    have := hMaxBound.tower_top (A := O)
    simpa [Submonoid.smul_def, zsmul_eq_mul] using this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : K) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hm
  have hx' : x = ((m : K) * x) * (((m : ℚ)⁻¹ : ℚ) : K) := by
    push_cast
    field_simp
  rw [hx', ← hz]
  exact mul_mem z.2 (hO _)

theorem generalCase_of_trdeg (hT : TrdegOverRational) (hD : RationalDerivationBasis)
    (hF : PluriFormEvaluation) (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (n : ℕ) (hK : HasTrdeg2 k K n) (hG : 0 < n → HasValuativeForms k K n) :
    ImportedGeneralCase K := by
  intro n' δ hn'
  obtain ⟨δ₀⟩ := hD K n (hT k K n hK)
  have hnn : n' = n := Fin.equiv_iff_eq.mp ⟨δ.indexEquiv δ₀⟩
  subst hnn
  obtain ⟨-, m, ω, ⟨hOmega2, g, hg, hGenusLe⟩, hreg⟩ := hG hn'
  obtain ⟨ev, hinj, hRealization⟩ := hF k K n' m δ
  have h0 : ev (ω 0) ≠ 0 := fun h => hOmega2 (hinj (h.trans (map_zero ev).symm))
  refine ⟨m, fun i => ev (ω i), ?_, ?_⟩
  · have hDivBound : (fun i : Fin n' => ev (ω i.succ) / ev (ω 0)) = g := by
      funext i
      rw [hGenusLe, map_smul, smul_eq_mul, mul_div_assoc, div_self h0, mul_one]
    rw [hDivBound]
    exact hg.restrictScalars (algebraMap ℚ k).injective
  · intro i O hO
    have hk : ∀ a : k, algebraMap k K a ∈ O := fun a =>
      mem_valuationSubring_of_isIntegral2 O hO (by
        simpa using (Algebra.IsIntegral.isIntegral (R := ℚ) a).map (IsScalarTower.toAlgHom ℚ k K))
    obtain ⟨t, c, z, hc, hz, hRepr5⟩ := hreg i O hk
    simp only [hRepr5, map_sum, map_smul, hRealization]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hmem : (∏ e, (Matrix.of fun i j => δ j (z a e i)).det) ∈
        Submodule.span O {w | ∃ z : Fin m → Fin n' → O, w = ∏ e, jacobianDet8 δ fun a => z e a} :=
      Submodule.subset_span ⟨fun e b => ⟨z a e b, hz a e b⟩, rfl⟩
    have := Submodule.smul_mem _ (⟨c a, hc a⟩ : O) hmem
    simpa [Algebra.smul_def] using this


variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]

def transportDerivation (e : K ≃+* L) (D : Derivation ℚ L L) : Derivation ℚ K K where
  toFun x := e.symm (D (e x))
  map_add' x y := by simp
  map_smul' q x := by simp [map_rat_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [smul_eq_mul]

theorem transportDerivation_apply (e : K ≃+* L) (D : Derivation ℚ L L) (x : K) :
    transportDerivation e D x = e.symm (D (e x)) := rfl

theorem transportDerivation_symm (e : K ≃+* L) (D : Derivation ℚ K K) :
    transportDerivation e (transportDerivation e.symm D) = D := by
  ext x
  simp [transportDerivation_apply]

theorem transportDerivation_sum_smul (e : K ≃+* L) {n : ℕ} (c : Fin n → L) (D : Fin n → Derivation ℚ L L) :
    transportDerivation e (∑ i, c i • D i) = ∑ i, e.symm (c i) • transportDerivation e (D i) := by
  ext x
  simp [transportDerivation_apply, map_sum, smul_eq_mul]

def transportBasis (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) :
    Basis (Fin n) K (Derivation ℚ K K) :=
  Basis.mk (v := fun j => transportDerivation e (δ j))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hL : ∑ j, e (g j) • δ j = 0 := by
        ext y
        have := congrArg (fun D : Derivation ℚ K K => e (D (e.symm y))) hg
        simpa [transportDerivation_apply, Derivation.coe_sum_linearMap, map_sum, smul_eq_mul] using this
      have := Fintype.linearIndependent_iff.mp δ.linearIndependent _ hL i
      simpa using this)
    (by
      rintro D -
      have h := δ.sum_repr (transportDerivation e.symm D)
      rw [← transportDerivation_symm e D, ← h, transportDerivation_sum_smul]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

theorem transportBasis_apply (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L)) (j : Fin n)
    (x : K) : transportBasis e δ j x = e.symm (δ j (e x)) := by
  simp [transportBasis, transportDerivation_apply]

theorem map_jacobianDet_transportBasis (e : K ≃+* L) {n : ℕ} (δ : Basis (Fin n) L (Derivation ℚ L L))
    (z : Fin n → K) : e (jacobianDet8 (transportBasis e δ) z) = jacobianDet8 δ fun a => e (z a) := by
  have h : (Matrix.of fun i j => transportBasis e δ j (z i)) =
      (e.symm : L →+* K).mapMatrix (Matrix.of fun i j => δ j (e (z i))) := by
    ext i j
    simp [transportBasis_apply]
  simp only [jacobianDet8]
  rw [h, ← RingHom.map_det]
  simp

theorem generalCase_of_ringEquiv (e : K ≃+* L) (hK : ImportedGeneralCase K) : ImportedGeneralCase L := by
  intro n δ hn
  obtain ⟨m, f, hind, hSpan⟩ := hK n (transportBasis e δ) hn
  refine ⟨m, fun i => e (f i), ?_, ?_⟩
  · convert hind.map' (f := (e : K →+* L).toRatAlgHom) e.injective using 1
    funext i
    simp [map_div₀]
  · intro i O hO
    have hOAux : ∀ q : ℚ, (q : K) ∈ O.comap (e : K →+* L) := fun q => by
      simpa [ValuationSubring.mem_comap] using hO q
    refine Submodule.span_induction
      (p := fun x _ => e x ∈ Submodule.span O
        {w | ∃ z : Fin m → Fin n → O, w = ∏ e, jacobianDet8 δ fun a => z e a}) ?_ ?_ ?_ ?_
      (hSpan i _ hOAux)
    · rintro _ ⟨z, rfl⟩
      refine Submodule.subset_span ⟨fun b a => ⟨e (z b a), ValuationSubring.mem_comap.mp (z b a).2⟩, ?_⟩
      simp [map_prod, map_jacobianDet_transportBasis]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      have h := Submodule.smul_mem _ (⟨e a, ValuationSubring.mem_comap.mp a.2⟩ : O) hx
      simpa [Algebra.smul_def] using h

end GeneralCaseTransferStep

theorem general_case_transfer_proof : GeneralCaseTransferStep := by
  intro hT hD hF
  refine ⟨?_, ?_⟩
  · intro k K _ _ _ _ _ n hK hG
    exact GeneralCaseTransferStep.generalCase_of_trdeg hT hD hF k K n hK hG
  · intro K L _ _ _ _ e hK
    exact GeneralCaseTransferStep.generalCase_of_ringEquiv e hK

end ArithmeticCore.SearchHeights2
