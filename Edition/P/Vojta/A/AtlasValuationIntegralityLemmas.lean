/- Reading edition
Collects lemmas on equation-defined divisors, dual derivation bases and valuation
subrings, then assembles them to show local integrality of sections times powers of local
equations on an atlas.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer
import P.Arithmetic.L.LocalRingsAndPointEvaluation
import P.Arithmetic.T.TopDifferentialJacobianCoefficient
import P.Arithmetic.D.DerivationBasisJacobianIdentities

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.Complete2 ArithmeticCore.Complete2.AtlasLogDerivFrameReduction ArithmeticCore.V.SchemeSetting2 Variety2

namespace AtlasValuationAssembly

private theorem one_le_valuation_inv_of_mem {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ∈ O) (hc0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 : O.valuation c ≤ 1 := (O.valuation_le_one_iff c).2 hc
  calc (1 : _) = O.valuation c⁻¹ * O.valuation c := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    _ ≤ O.valuation c⁻¹ := mul_le_of_le_one_right' h1

private theorem ne_zero_and_div_mul_eq_inv {K : Type} [Field K] {κ φ c J : K} (hκ : κ ≠ 0) (hφ : φ ≠ 0)
    (h : κ⁻¹ * φ = c * J) : c ≠ 0 ∧ κ / φ * J = c⁻¹ := by
  have hCoeffBound3 : c * J ≠ 0 := h ▸ mul_ne_zero (inv_ne_zero hκ) hφ
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hCoeffBound3
  refine ⟨hc0, ?_⟩
  have hφ' : φ = κ * (c * J) := by rw [← h, ← mul_assoc, mul_inv_cancel₀ hκ, one_mul]
  rw [hφ']
  field_simp [right_ne_zero_of_mul hCoeffBound3]

private theorem ne_zero_of_isEquationOn {k : Type} [Field k] {V : Variety2 k} {D : V.Divisor2}
    {U : V.X.affineOpens} {f : V.K} (hU : ∃ x, x ∈ U.1) (hf : D.IsEquationOn2 U f) : f ≠ 0 := by
  obtain ⟨x, hx⟩ := hU
  rintro rfl
  exact (hf x hx).1 (zero_div _)

private theorem sum_smul_derivation_apply {K : Type} [Field K] [CharZero K] {n : ℕ} (c : Fin n → K)
    (e : Fin n → Derivation ℚ K K) (x : K) : (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem dualBasisDeriv_eq_of_kronecker {K : Type} [Field K] [CharZero K] {n : ℕ}
    (shiftDerivation : Module.Basis (Fin n) K (Derivation ℚ K K)) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K} (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l : Fin n) :
    dualDerivation2 (fun j => shiftDerivation j) y l = d l := by
  let C : Matrix (Fin n) (Fin n) K := Matrix.of fun l j => shiftDerivation.repr (d l) j
  have hsum : ∀ l, d l = ∑ j, C l j • shiftDerivation j := fun l => (shiftDerivation.sum_repr (d l)).symm
  have hcSpec2 : C * Matrix.of (fun a i => shiftDerivation a (y i)) = 1 := by
    ext l i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hd i l
    rw [hsum l, sum_smul_derivation_apply] at h
    simp only [Matrix.of_apply]
    rw [h]
    by_cases hIL : i = l
    · subst hIL; simp
    · simp [hIL, Ne.symm hIL]
  have hinv : (Matrix.of fun a i => shiftDerivation a (y i))⁻¹ = C := Matrix.inv_eq_left_inv hcSpec2
  unfold dualDerivation2
  rw [hinv, hsum l]

private theorem iteratedDeriv_congr {S S' K : Type} [CommRing S] [CommRing S'] [Field K] [Algebra S K]
    [Algebra S' K] {n : ℕ} {δ : Fin n → Derivation S K K} {δ' : Fin n → Derivation S' K K}
    (h : ∀ l x, δ l x = δ' l x) (L : List (Fin n)) (x : K) :
    iterDeriv δ L x = iterDeriv δ' L x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change δ a (iterDeriv δ L x) = δ' a (iterDeriv δ' L x)
    rw [ih, h]

private theorem log_jacobian_det_eq_det_div_prod {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K)
    (u : Fin n → K) : logJacobianDet δ u = jacobianDet4 δ u / ∏ i, u i := by
  rw [← log_jacobian_eq_jacobian_div_prod, ← Matrix.det_transpose]
  rfl

private theorem exists_chart_contains_coords (hC : ValuativeCenterExists) {k : Type} [Field k] [NumberField k]
    {V : Variety2 k} {q s : ℕ} (𝒜 : V.Atlas2 q s) (O : ValuationSubring V.K)
    (hO : ∀ c : ℚ, (c : V.K) ∈ O) : ∃ i, ContainsCoords O (𝒜.t i) := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    ContainsCoords.mem_of_mem_adjoin (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, hO, fun j => hx _ ((𝒜.embedCoordVars i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

private theorem section_mul_pow_mem_valuationSubring {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ}
    (𝒜 : V.Atlas2 q s) {i : Fin (q + 1)} {A : V.Divisor2} {m : ℕ} {f σ : V.K}
    (hf : A.IsEquationOn2 (𝒜.U i) f) (hσ : A.PoleOrderAtMost m σ) (O : ValuationSubring V.K)
    (hO : ContainsCoords O (𝒜.t i)) : σ * f ^ m ∈ O := by
  refine hO.mem_of_mem_adjoin (((𝒜.embedCoordVars i) _).1 fun x hx => ?_)
  have hx0 : A.eqn x ≠ 0 := A.eqn_ne_zero x
  have hsplit : σ * f ^ m = σ * A.eqn x ^ m * (f / A.eqn x) ^ m := by
    rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m hx0)]
  rw [hsplit]
  exact (localRing2 x).mul_mem (hσ x) ((localRing2 x).pow_mem (hf x hx).2.1 m)

end AtlasValuationAssembly

open AtlasValuationAssembly in
theorem atlas_local_integrality : AtlasValuationAssembly := by
  intro hC hCastEq hFE hCF hDF k _ _ V q s 𝒜 shiftDerivation hDerivative
  refine ⟨exists_chart_contains_coords hC 𝒜, fun i hU => ⟨fun K φ κ hK hκ => ?_,
    fun A m f σ hf hσ O hO => section_mul_pow_mem_valuationSubring 𝒜 hf hσ O hO⟩⟩
  have hKappaPos : κ ≠ 0 := ne_zero_of_isEquationOn hU hκ
  have hPhiNonneg : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  refine ⟨fun O hO => ?_, fun D h hD hh => ?_⟩
  · obtain ⟨I, c, hCoeffMem49, hc⟩ := hCF k V (𝒜.U i) s (𝒜.t i) K (φ • wedge2 𝒜.τ) κ O hU
      (𝒜.embedCoordVars i) hK hκ hO
    have hScaledEq2 : κ⁻¹ * φ = c * jacobianDet4 (fun j => shiftDerivation j) (𝒜.t i ∘ I) :=
      scalar_eq_mul_jacobian_of_wedge_eq hFE (hCastEq k V) shiftDerivation hDerivative hc
    obtain ⟨hc0, heq⟩ := ne_zero_and_div_mul_eq_inv hKappaPos hPhiNonneg hScaledEq2
    refine ⟨I, ?_⟩
    rw [show jacobianDet4 shiftDerivation (𝒜.t i ∘ I) = jacobianDet4 (fun j => shiftDerivation j) (𝒜.t i ∘ I) from rfl, heq]
    exact one_le_valuation_inv_of_mem O hCoeffMem49 hc0
  · intro O hO
    obtain ⟨I, d, u, hd, ⟨c, hCoeffMem49, hc⟩, hu, hWitness⟩ :=
      hDF k V (𝒜.U i) s (𝒜.t i) K D (φ • wedge2 𝒜.τ) κ h O hU (𝒜.embedCoordVars i) hK hκ hD hh hO
    let y : Fin V.dim → V.K := 𝒜.t i ∘ I
    let d' : Fin V.dim → Derivation ℚ V.K V.K := fun l => (d l).restrictScalars ℚ
    have hd' : ∀ a l, d' l (y a) = if a = l then 1 else 0 := hd
    have hScaledEq2 : κ⁻¹ * φ = c * jacobianDet4 (fun j => shiftDerivation j) y :=
      scalar_eq_mul_jacobian_of_wedge_eq hFE (hCastEq k V) shiftDerivation hDerivative hc
    obtain ⟨hc0, hcEq6⟩ := ne_zero_and_div_mul_eq_inv hKappaPos hPhiNonneg hScaledEq2
    have hjBound2 : jacobianDet4 d' u = jacobianDet4 (fun j => shiftDerivation j) u * (Matrix.of fun j l => d' l (𝒜.τ j)).det :=
      jacobian_change_of_derivations hDerivative d' u
    have hjm : jacobianDet4 (fun j => shiftDerivation j) y * (Matrix.of fun j l => d' l (𝒜.τ j)).det = 1 :=
      jacobian_mul_transition_det_eq_one hDerivative d' hd'
    have hJac : jacobianDet4 d' u = jacobianDet4 d u := rfl
    rw [hJac] at hjBound2
    have key : κ / φ * h * logJacobianDet (fun j => shiftDerivation j) u = (h * jacobianDet4 d u / ∏ a, u a) * c⁻¹ := by
      rw [log_jacobian_det_eq_det_div_prod, ← hcEq6]
      linear_combination (-(κ / φ * h * jacobianDet4 (fun j => shiftDerivation j) u / ∏ a, u a)) * hjm +
        (-(h / (∏ a, u a) * (κ / φ * jacobianDet4 (fun j => shiftDerivation j) y))) * hjBound2
    refine ⟨u, fun a => ?_, ?_⟩
    · rcases hu a with ⟨l, hl⟩ | ⟨L, hlen, hl⟩
      · exact Or.inl ⟨l, hl.symm⟩
      · refine Or.inr ⟨I, L, hlen, ?_⟩
        rw [hl]
        exact iteratedDeriv_congr (fun l x => by rw [dualBasisDeriv_eq_of_kronecker shiftDerivation d' hd' l]; rfl) L h
    · rw [show logJacobianDet shiftDerivation u = logJacobianDet (fun j => shiftDerivation j) u from rfl, key, map_mul]
      exact one_le_mul hWitness (one_le_valuation_inv_of_mem O hCoeffMem49 hc0)

end ArithmeticCore.V.AtlasAssembly
