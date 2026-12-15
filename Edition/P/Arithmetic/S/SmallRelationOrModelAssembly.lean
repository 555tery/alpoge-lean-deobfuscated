/- Reading edition
Combines frame cardinality estimates, bounded conjugate lifts, factorization, exchange
trees and presentation hypotheses to obtain the small relation or model conclusion for
sufficiently large monotone bounds.
-/

module
public import P.Arithmetic.E.EliminationTreeFrameworkStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core MvPolynomial IntermediateField

namespace RelationOrModelAssembly

def frameLabelCardBound2 (b : ℕ) : ℕ := b.factorial * (3 * (b * (b.factorial * 2)))

def frameLabelCardBound (b : ℕ) : ℕ :=
  2 * (b + (frameLabelCardBound2 b + (frameLabelCardBound2 b + (b * 2 + (b * b + (1 + (frameLabelCardBound2 b + 1) ^ b * 3))))))

def addGrowthBound (G : ℕ → ℕ) (b : ℕ) : ℕ := b + G b

theorem card_orbit_index_le {d b : ℕ} (h : d ≤ b) : Fintype.card (OrbitIndex d) ≤ frameLabelCardBound2 b := by
  have inj : Function.Injective fun a : OrbitIndex d => (a.perm, a.coord, a.start, a.permIndex2, a.shift) := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
    rfl
  refine (Fintype.card_le_of_injective _ inj).trans ?_
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_bool, frameLabelCardBound2]
  have hf := Nat.factorial_le h
  gcongr

theorem card_frame_label_le {d s b : ℕ} (hd : d ≤ b) (hs : s ≤ b) (S : Finset (Frame d s)) :
    Fintype.card (FrameLabel d s S) ≤ frameLabelCardBound b := by
  have hc := card_orbit_index_le hd
  have hS : Fintype.card S ≤ (frameLabelCardBound2 b + 1) ^ b := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_univ S).trans ?_
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ hc) s).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hs)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, frameLabelCardBound]
  gcongr

theorem has_small_quotient_mono2 (hH : ComplexGrowthBoundProperties) {X a b s : ℕ} {K : IntermediateFunctionField s} {f : K} (hX : 2 ≤ X) (h : HasBoundedFractionRepresentation X a f)
    (hab : a ≤ b) : HasBoundedFractionRepresentation X b f := by
  obtain ⟨y, z, hy, hz, hyPolar, sz, hZero, e⟩ := h
  exact ⟨y, z, hy, hz, (hH s X a b y y hX).1 hyPolar hab, (hH s X a b z z hX).1 sz hab, hZero, e⟩

theorem map_aeval_int6 {R S ι : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S] (f : R →+* S) (v : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval v P) = aeval (fun i => f (v i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ R), eq_intCast (algebraMap ℤ S), map_intCast]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P i hP => rw [map_mul, map_mul, map_mul, hP, aeval_X, aeval_X]

theorem lift_root_pow_factorial_eq_one {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : IntegralSpecializationData X b s d t c) :
    𝔽.rootOfUnity2 ^ d.factorial = 1 := by
  apply Subtype.ext
  have e := congrArg (fun y : IntegralFunctionRing s => (y : FunctionFieldAlgebraicClosure s)) 𝔽.hζ.2.1
  simpa [IntegralSpecializationData.rootOfUnity2] using e

theorem coord_var_eq_aeval_conjugates {X b s d : ℕ} {t : Fin s → ℚ} {c : Fin d → ℂ} (𝔽 : IntegralSpecializationData X b s d t c)
    (j : Fin s) : ∃ P : MvPolynomial (Fin d) ℤ, aeval 𝔽.conj P = coordinateVariable2 (ThetaField 𝔽.Θ) j := by
  obtain ⟨P, hP⟩ := 𝔽.coords j
  refine ⟨P, (algebraMap (ThetaField 𝔽.Θ) (FunctionFieldAlgebraicClosure s)).injective ?_⟩
  have hc : (fun i => algebraMap (ThetaField 𝔽.Θ) (FunctionFieldAlgebraicClosure s) (𝔽.conj i)) =
      fun i => (𝔽.y i : FunctionFieldAlgebraicClosure s) / 𝔽.g₀ := by
    funext i
    rw [IntegralSpecializationData.conj, map_div₀, map_intCast]
    rfl
  rw [map_aeval_int6, hc, hP, coordinateVariable2, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rfl

end RelationOrModelAssembly
open RelationOrModelAssembly

def iteratedModelBound (G : ℕ → ℕ) (b : ℕ) : ℕ :=
  addGrowthBound G (addGrowthBound G (addGrowthBound G (addGrowthBound G (addGrowthBound G b))) + frameLabelCardBound b) + (G b + b).factorial

theorem small_relation_or_model_of_bound {G G' : ℕ → ℕ} (hH : ComplexGrowthBoundProperties) (hS : SmallPolynomialProperties) (hF : IntegralTupleConstruction G)
    (hD : CoordinateDerivationsExist) (hT : BoundedMinorRelations G) (hR : BoundedPresentationExists G) (hV : FrameValuesSmall G) (hA : StageSlotsSmall G) (hM : ModelConstructionExists)
    (hP : ModelLiftExists) (hQ : GoodSpecializationExists) (hG : ∀ b, iteratedModelBound G b ≤ G' b) : SmallRelationOrModel G' := by
  intro X b s r d F _ _ x₀ S₀ hd hsr h0 h1 hX hdb hs
  have hsb : s ≤ b := by omega
  have σ : Fin d ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq ((AlgHom.card ℚ F ℂ).trans hd)).symm
  obtain ⟨𝔽⟩ := hF X b s r d F x₀ S₀ σ hd hsr (by omega) hX hdb
  haveI : FiniteDimensional (RationalFunctionField4 s) (ThetaField 𝔽.Θ) :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨𝒟⟩ := hD s (ThetaField 𝔽.Θ)
  have hn := hG b
  rw [iteratedModelBound] at hn
  generalize e₁ : addGrowthBound G b = b₁ at hn
  generalize e₂ : addGrowthBound G b₁ = b₂ at hn
  generalize e₃ : addGrowthBound G b₂ = b₃ at hn
  generalize e₄ : addGrowthBound G b₃ + frameLabelCardBound b = b₄ at hn
  rw [addGrowthBound] at e₁ e₂ e₃ e₄ hn
  have house : ∀ n, G b ≤ n → HasComplexGrowthBound X n 𝔽.Θ := fun n h => (hH s X (G b) n 𝔽.Θ 𝔽.Θ hX).1 𝔽.hΘ.1 h
  have values := hV X (G b) b₁ s d _ _ 𝔽 hX (by omega) (by omega) (by omega)
  obtain ⟨S, root, par, pos, P, hRoot5, hDetAux4, hHouse, hDistBound⟩ := hT X b₂ s (OrbitIndex d) 𝔽.Θ 𝒟
    (frameValue 𝔽.rootOfUnity2 𝔽.conj) hX hs (by omega) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun a => has_small_quotient_mono2 hH hX (values a).1 (by omega)
  let 𝒯 : EliminationTree 𝒟 (frameValue 𝔽.rootOfUnity2 𝔽.conj) X (G b₂) S := ⟨root, par, pos, P, hRoot5, hDetAux4, hHouse, hDistBound⟩
  have family := hA X (G b) (G b₂) b₃ s d _ _ 𝔽 𝒟 S 𝒯 hX (by omega) (by omega) (by omega) (by omega)
    fun i => ⟨fun e => h0 ((σ i).toRingHom.injective (e.trans (map_zero _).symm)),
      fun e => h1 ((σ i).toRingHom.injective (e.trans (map_one _).symm))⟩
  obtain ⟨R⟩ := hR X b₄ s (FrameLabel d s S) 𝔽.Θ 𝒯.frameLabelValue hX (by omega)
    ((card_frame_label_le hdb hsb S).trans (by omega)) (house _ (by omega)) (𝔽.hΘ.2.trans (by omega))
    fun φ => has_small_quotient_mono2 hH hX (family φ).2 (by omega)
  by_cases hδ : aeval S₀.leftCoordinateMap R.δ = 0
  · exact .inl ⟨R.δ, R.ne.1, (hS _ X (G b₄) (G' b) R.δ R.δ hX).1 R.small.2.1 (by omega), hδ⟩
  obtain ⟨𝓜, small, published_result, exists_decomp2⟩ := hM X (G b₂) (G b₄) (G' b) s d 𝔽.Θ 𝒟 𝔽.rootOfUnity2 𝔽.conj S 𝒯 R hX (by omega)
    (by omega) fun φ => (family φ).1
  have hfac : (G b + d).factorial ≤ (G b + b).factorial := Nat.factorial_le (by omega)
  obtain ⟨L, _, _, _, σ', ϑ, Γ, point, func, mem, hconj, hprim⟩ := hP X (G b) (G b₄) (G' b) s d F x₀ σ S₀.leftCoordinateMap 𝔽 S
    𝒯.frameLabelValue R 𝓜 hd (by omega) exists_decomp2 published_result hδ (fun _ => rfl) rfl
  obtain ⟨g, A, gen, minor, frames⟩ := hQ X (G b₂) s d (ThetaField 𝔽.Θ) 𝒟 𝔽.rootOfUnity2 𝔽.conj S 𝒯 L Γ
    (𝓜.val Empty.elim S₀.leftCoordinateMap ϑ) func (fun φ => ⟨(family φ).1, mem φ⟩) (lift_root_pow_factorial_eq_one 𝔽) hprim (coord_var_eq_aeval_conjugates 𝔽)
  rw [show (fun i => 𝓜.val Empty.elim S₀.leftCoordinateMap ϑ (conjIndex i)) = fun i => σ' i x₀ from funext hconj] at gen frames
  refine .inr ⟨L, inferInstance, inferInstance, inferInstance, σ', _, ϑ, g, A, S, 𝓜, small, point, gen, minor,
    fun H hNonzero => ?_⟩
  obtain ⟨β, π, hfr, hph⟩ := frames H hNonzero
  refine ⟨β, π, fun a => ?_, ?_⟩
  · rw [congrFun (congrFun exists_decomp2.index.1 β) a]
    exact hfr a
  · rw [congrFun exists_decomp2.index.2 β]
    exact hph

theorem eventually_small_relation_or_model : SmallRelationOrModelOfInputs := fun G _ hH hS hF hD hT hR hV hA hM hP hQ =>
  ⟨iteratedModelBound G, fun _ _ hG => small_relation_or_model_of_bound hH hS hF hD hT hR hV hA hM hP hQ hG⟩

end ArithmeticCore.UniformSelection.PolyNorms
