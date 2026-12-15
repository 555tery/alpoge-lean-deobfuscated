/- Reading edition
Constructs specialization by constant coefficients on the power series subring of Laurent
series and uses it to derive auxiliary polynomial relations for tangent systems.
-/

import P.Arithmetic.T.TangentSystemHeightIteration
import P.Arithmetic.R.RelativeHeightModelAssembly
import P.Arithmetic.R.RegularSystemLiftingBySpecialization
import P.Arithmetic.S.SpecializedRelationHeightBound
import P.Vojta.I.IntegerPolynomialBoundProperties
import P.Arithmetic.S.SubstitutionEvaluationNaturality

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta
open ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds (specialized_relation)
open ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.CoordinateExistence (aeval_subst subst_algebra_map_eq_map_subst is_regular_system_at_of_specialization)
open ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.Internal4
  (specialization_height_bound2 specialize_relation has_small_aux_polynomial_mono9)
open ArithmeticCore.V.Main7.SubstMap (subst)
open StatementData (ht)
open Height

namespace FormalTangentLiftDichotomyReduction

attribute [-instance] HahnSeries.powerSeriesAlgebra

def powerSeriesEquivLaurentRange (k : Type) [Field k] : PowerSeries k ≃+* (HahnSeries.ofPowerSeries ℤ k).range :=
  RingEquiv.ofBijective (HahnSeries.ofPowerSeries ℤ k).rangeRestrict
    ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

def laurentSpecialization (k : Type) [Field k] : RationalPoint2 (LaurentSeries k) k where
  A := (HahnSeries.ofPowerSeries ℤ k).range
  φ := PowerSeries.constantCoeff.comp (powerSeriesEquivLaurentRange k).symm.toRingHom

variable {k : Type} [Field k]

theorem specialize_power_series (f : PowerSeries k) :
    HahnSeries.ofPowerSeries ℤ k f ∈ (laurentSpecialization k).A ∧
      (laurentSpecialization k).val (HahnSeries.ofPowerSeries ℤ k f) = PowerSeries.constantCoeff f := by
  have hm : HahnSeries.ofPowerSeries ℤ k f ∈ (laurentSpecialization k).A := ⟨f, rfl⟩
  refine ⟨hm, ?_⟩
  have he : (⟨_, hm⟩ : (laurentSpecialization k).A) = powerSeriesEquivLaurentRange k f := rfl
  simp only [RationalPoint2.val, hm, ↓reduceDIte]
  rw [he]
  change PowerSeries.constantCoeff ((powerSeriesEquivLaurentRange k).symm (powerSeriesEquivLaurentRange k f)) = _
  rw [RingEquiv.symm_apply_apply]

theorem specialize_algebra_map (r : k) :
    algebraMap k (LaurentSeries k) r ∈ (laurentSpecialization k).A ∧
      (laurentSpecialization k).val (algebraMap k (LaurentSeries k) r) = r := by
  have h : algebraMap k (LaurentSeries k) r = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C r) := by
    rw [HahnSeries.ofPowerSeries_C, HahnSeries.algebraMap_apply]
    rfl
  rw [h]
  simpa using specialize_power_series (PowerSeries.C r)

theorem map_aeval_of_commutes {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (ψ : S →+* T) (hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R T r)
    (x : ι → S) (q : MvPolynomial ι R) :
    ψ (aeval x q) = aeval (ψ ∘ x) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem of_power_series_algebra_map (r : k) :
    HahnSeries.ofPowerSeries ℤ k (algebraMap k (PowerSeries k) r) =
      algebraMap k (LaurentSeries k) r := by
  rw [HahnSeries.algebraMap_apply, ← HahnSeries.ofPowerSeries_C]
  rfl

theorem growth_add_one_le_next {b : ℕ} {G G' : ℕ → ℕ} (h : FourPointHypotheses.ForwardStep b G G') (x : ℕ) : G x + 1 ≤ G' x := by
  obtain ⟨⟨_, hStep⟩, hBound⟩ := h
  have hlt : ∀ y, y + 2 ≤ G y := fun y => by
    have h1 := hStep y
    have h2 : b + y + 2 ≤ (b + y + 2) ^ (b + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    simp only [baseGrowth] at h1
    omega
  have hIdLe : id ≤ G := fun y => by have := hlt y; simp only [id]; omega
  have hIterTwoLeNine : G^[2] x ≤ G^[9] x := by
    rw [show 9 = 7 + 2 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le hIdLe 7 _
  have h2 : G^[2] x = G (G x) := rfl
  have := hlt (G x)
  have := hBound x
  omega

theorem tangent_combination_annihilates {d : ℕ} {𝓛 : RationalPolynomialData (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    {v : Matrix (Fin 𝓛.s) (Fin d) k} (hWitness : IsCompatible4 𝓛 c a v) (c' : Fin 𝓛.s → k) :
    ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, (∑ b, c' b * v b l) * aeval a (pderiv l (subst c (𝓛.R i))) = 0 := by
  intro i hi
  have hD : ∀ l, aeval a (pderiv l (subst c (𝓛.R i))) = evaluationHom2 c a (pderiv (.inr l) (𝓛.R i)) := by
    intro l
    rw [ArithmeticCore.One.pderiv_subst, aeval_subst]
    rfl
  simp_rw [hD, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h := hWitness.2 b i hi
  calc ∑ l, c' b * v b l * evaluationHom2 c a (pderiv (.inr l) (𝓛.R i))
      = c' b * ∑ l, evaluationHom2 c a (pderiv (.inr l) (𝓛.R i)) * v b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [h, mul_zero]


theorem relation_of_nonzero_series_eval {b : ℕ} {G G' : ℕ → ℕ} (hStepDistLe : FourPointHypotheses.ForwardStep b G G')
    (hSmallPoly : boundedAlgebraicRelation b G)
    [NumberField k] {d g : ℕ} {𝓛 : RationalPolynomialData (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hdb : d ≤ b)
    (hsize : 𝓛.Size2 g) (hData15 : isRegularAtPoint 𝓛 c a) (γ : Fin d → PowerSeries k)
    (hγ : ∀ l, PowerSeries.coeff 0 (γ l) = a l)
    (hZeroTerm : ∀ i ∉ Finset.univ.map 𝓛.e, aeval γ (subst c (𝓛.R i)) = 0)
    {f : MvPolynomial (Fin d) ℤ}
    (hf : Bounded2 g f) (hEvalZero46 : aeval a f = 0) (hNe28 : aeval γ f ≠ 0) :
    HasBoundedRelation (G' g) (G' g * height2 c) (a ∘ 𝓛.e) := by
  classical
  have : CharZero (LaurentSeries k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : Algebra ℤ (LaurentSeries k) := Ring.toIntAlgebra _
  set ψ := HahnSeries.ofPowerSeries ℤ k with hMapDef7
  have hψ : ∀ r : k, ψ (algebraMap k (PowerSeries k) r) = algebraMap k (LaurentSeries k) r :=
    of_power_series_algebra_map
  have hAlgMapInt : ∀ r : ℤ, ψ (algebraMap ℤ (PowerSeries k) r) = algebraMap ℤ (LaurentSeries k) r := by
    intro r
    simp
  set x' : Fin d → LaurentSeries k := ψ ∘ γ with hXPrimeEq
  have hx' : ∀ l, x' l ∈ (laurentSpecialization k).A ∧ (laurentSpecialization k).val (x' l) = a l := fun l => by
    rw [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact specialize_power_series (γ l)
  have key : ∀ Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ,
      aeval x' (subst c Q) = aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') Q := by
    intro Q
    have h := aeval_subst (algebraMap k (LaurentSeries k) ∘ c) x' Q
    rw [subst_algebra_map_eq_map_subst, aeval_map_algebraMap] at h
    exact h
  have hzero' : ∀ i ∉ Finset.univ.map 𝓛.e,
      aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') (𝓛.R i) = 0 := fun i hi => by
    have h := congrArg ψ (hZeroTerm i hi)
    rw [map_zero, map_aeval_of_commutes ψ hψ] at h
    rw [← key]
    exact h
  have het : IsRegularSystemAt (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) x' :=
    specialization_height_bound2 _ c 𝓛.R x'
      (is_regular_system_at_of_specialization (laurentSpecialization k) c 𝓛.R a x' specialize_algebra_map hx' hzero' hData15)
  have hcard : Fintype.card (Fin d) ≤ 2 * b := by rw [Fintype.card_fin]; omega
  obtain ⟨P, hPb, hP0, hPEval⟩ := hSmallPoly g k (LaurentSeries k) 𝓛.γ (Fin d) c
    (Finset.univ.map 𝓛.e) 𝓛.R (rename Sum.inr f) x' hcard hsize.2.1
    (PolynomialBoundProperties.bounded_rename25 hf Sum.inr) het
  have hy : aeval x' (subst c (rename Sum.inr f)) = ψ (aeval γ f) := by
    rw [key, aeval_rename, Sum.elim_comp_inr, map_aeval_of_commutes ψ hAlgMapInt]
  rw [hy] at hPEval
  have hyA := specialize_power_series (aeval γ f)
  have hyv : (laurentSpecialization k).val (ψ (aeval γ f)) = 0 := by
    rw [hyA.2, map_aeval_of_commutes (R := ℤ) (S := PowerSeries k) (T := k)
      PowerSeries.constantCoeff (fun r => by simp)]
    have hca : PowerSeries.constantCoeff ∘ γ = a := funext fun l => by
      simp [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hca]
    exact hEvalZero46
  have hy0 : ψ (aeval γ f) ≠ 0 := fun h0 =>
    hNe28 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero ψ).symm))
  have hrel := specialize_relation specialized_relation (laurentSpecialization k) specialize_algebra_map
    𝓛.e c P hPb hP0 x' a hx' hyA.1 hy0 hyv hPEval
  have hS : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => by
    simp only [ht]
    exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hSuccLe := growth_add_one_le_next hStepDistLe g
  have hG : (G g : ℝ) + 1 ≤ G' g := by exact_mod_cast hSuccLe
  refine has_small_aux_polynomial_mono9 hrel (by omega) ?_
  calc ((G g : ℝ) + 1) * (1 + ∑ j, ht (c j)) ≤ G' g * (1 + ∑ j, ht (c j)) :=
        mul_le_mul_of_nonneg_right hG (by linarith)
    _ = G' g * height2 c := rfl

end FormalTangentLiftDichotomyReduction

open FormalTangentLiftDichotomyReduction in
theorem tangent_relation : FormalTangentLiftDichotomyReduction := by
  intro hAux b G G' hStepDistLe _ hSmallPoly k _ _ d g N 𝓛 c a v ξ hdb hsize hData15 htan hξ
  classical
  by_cases hrel : HasBoundedRelation (G' g) (G' g * height2 c) (a ∘ 𝓛.e)
  · exact Or.inl hrel
  refine Or.inr fun c' => ?_
  obtain ⟨γ, hγ, hZeroTerm⟩ := hAux k (Fin d) (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
    (fun l => ∑ b, c' b * v b l) hData15 (tangent_combination_annihilates htan c')
  refine ⟨γ, hγ, fun i hi => ?_⟩
  by_contra hNonzero
  exact hrel (relation_of_nonzero_series_eval hStepDistLe hSmallPoly hdb hsize hData15 γ (fun l => (hγ l).1) hZeroTerm (hξ i)
    hi hNonzero)

end ArithmeticCore.UniformExplicitBoundsForm
