/- Reading edition
Proves congruence of multihomogeneous projective dependence laws under nonzero rescalings
and descends such laws from algebraic numbers to a subfield whenever the coordinate
families are Galois-equivariant up to scalars.
-/

import P.AdditionalResults.T.TorusAndGaloisProjStructures
import P.AdditionalResults.C.CoeffMapWeightedHomogeneity
import P.AdditionalResults.P.ProjectiveCoversAndDensityDefs
import P.AdditionalResults.F.FiniteGaloisRestrictionAndPowers
import P.AdditionalResults.G.GaloisFixedAlgebraicNumberDescent

set_option linter.unusedSectionVars false
namespace Torsion5

open MvPolynomial AbelianVarietyArithmetic
variable {α β J κ : Type} [Finite J] [Finite κ] {ι : J → Type} [∀ j, Finite (ι j)]
namespace MultihomogeneousDescent

variable {A B Ω σ M : Type}

end MultihomogeneousDescent

open MultihomogeneousDescent

theorem HasMultihomogeneousRepresentation.congr {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω} {x : α → ∀ j, ι j → Ω}
    {y : α → κ → Ω} (h : HasMultihomogeneousRepresentation e x y) {x' : β → ∀ j, ι j → Ω} {y' : β → κ → Ω}
    (k : ∀ b, ∃ a, (∀ j, ∃ c : Ω, c ≠ 0 ∧ x' b j = c • x a j) ∧ ∃ c : Ω, y a = c • y' b) :
    HasMultihomogeneousRepresentation e x' y' := by
  intro b₀
  choose a h1 h2 using k
  choose c c0 hc using h1
  obtain ⟨p, d, p1, p2, hSurj20⟩ := h (a b₀)
  refine ⟨p, d, p1, fun e => p2 (funext fun i => ?_), fun b => ?_⟩
  · exact (mul_eq_zero.1 ((scale_transfer_props _ (p1 i) (hc b₀)).symm.trans (congrFun e i))).resolve_left
      (finsupp_prod_pow_ne_zero d (c0 b₀))
  · obtain ⟨u, hu⟩ := hSurj20 (a b)
    obtain ⟨v, hWitness⟩ := h2 b
    refine ⟨(d.prod fun j n => c b j ^ n) * (u * v), funext fun i => ?_⟩
    rw [scale_transfer_props _ (p1 i) (hc b), congrFun hu i, hWitness]
    simp [mul_assoc]

theorem HasMultihomogeneousRepresentation.exists_factor_of_surjective (k : ComplexSubfield) {x : α → ∀ j, ι j → AlgNumbers} {y : α → κ → AlgNumbers}
    (h : HasMultihomogeneousRepresentation (RingHom.id AlgNumbers) x y) (hg : ∀ (g : absoluteGaloisGroup k) a, ∃ b,
      (∀ j, ∃ c : AlgNumbers, c ≠ 0 ∧ (fun i => g.1 (x b j i)) = c • x a j) ∧
        ∃ c : AlgNumbers, (fun i => g.1 (y b i)) = c • y a) : HasMultihomogeneousRepresentation (algebraMap k AlgNumbers) x y := by
  classical
  intro a₀
  obtain ⟨p, d, p1, p2, hSurj20⟩ := h a₀
  have := Fintype.ofFinite κ
  obtain ⟨L, _, r, h₁, h₂⟩ := FiniteGaloisRestriction.exists_finite_galois_restriction (Finset.univ.biUnion fun i => (p i).coeffs)
  have m : ∀ i m, (p i).coeff m ∈ L := fun i m => by
    by_cases e : (p i).coeff m = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        coeff_mem_coeffs m e⟩)
  let I := (r.comp (absoluteGaloisGroup k).subtype).range
  have := Fintype.ofFinite I
  choose s hs using fun q : I => q.2
  have e1 : ∀ q (z : L), (s q).1 z = q.1 z := fun q z => by rw [← hs q]; exact (h₂ _ z).symm
  have tr : ∀ z : L, ∑ q : I, (q.1 z : AlgNumbers) ∈ k := fun z => AlgebraicNumberDescent.mem_base_of_galois_fixed k fun g => by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ⟨r g.1, g, rfl⟩) _ _ fun q => (h₂ _ _).symm
  let V : I → α → κ → AlgNumbers := fun q a i =>
    eval₂ ((s q).1 : AlgNumbers →+* AlgNumbers) (fun t => x a t.1 t.2) (p i)
  have key : ∀ (t : L) a i, eval₂ (algebraMap k AlgNumbers) (fun t => x a t.1 t.2)
      (mapSupportedCoefficients (fun z => if h : z ∈ L then (⟨_, tr (t * ⟨z, h⟩)⟩ : k) else 0) (p i)) =
      ∑ q : I, V q a i * q.1 t := fun t a i => by
    rw [eval2_map_coeffs]
    simp only [V, eval₂_eq, dif_pos (m i _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (∑ q : I, _) * _ = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, IntermediateField.coe_mul, ← e1 q ⟨_, m i n⟩]
    change _ = (s q).1 _ * _ * _
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 p2
  obtain ⟨t, ht⟩ : ∃ t : L, ∑ q : I, V q a₀ i * q.1 t ≠ 0 := by
    by_contra! H
    let χ : I → L →* AlgNumbers := fun q => (L.val : L →* AlgNumbers).comp (q.1 : L →* L)
    have inj : Function.Injective χ := fun q q' e => Subtype.ext (AlgEquiv.ext fun z =>
      Subtype.ext (DFunLike.congr_fun e z))
    refine hi (Eq.trans ?_ (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom L AlgNumbers).comp χ inj) (fun q => V q a₀ i)
      (funext fun z => by simpa [χ] using H z) 1))
    simp only [V, eval₂_eq]
    exact Finset.sum_congr rfl fun n _ => congrArg (· * _) (e1 1 ⟨_, m i n⟩).symm
  have law : ∀ q a, ∃ c : AlgNumbers, V q a = c • y a := fun q a => by
    obtain ⟨b, h1, v, hWitness⟩ := hg (s q) a
    choose c c0 hc using h1
    obtain ⟨u, hu⟩ := hSurj20 b
    refine ⟨(d.prod fun j n => c j ^ n)⁻¹ * ((s q).1 u * v), funext fun i => ?_⟩
    have e2 := eval₂_comp_left ((s q).1 : AlgNumbers →+* AlgNumbers) (RingHom.id AlgNumbers) (fun t => x b t.1 t.2) (p i)
    have hHomProp := scale_transfer_props ((s q).1 : AlgNumbers →+* AlgNumbers) (p1 i) hc
    rw [congrFun hu i, RingHom.comp_id, Pi.smul_apply, smul_eq_mul, map_mul] at e2
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq₀ (finsupp_prod_pow_ne_zero d c0), mul_assoc]
    exact (e2.trans hHomProp).symm.trans (congrArg _ (congrFun hWitness i))
  refine ⟨fun i => mapSupportedCoefficients _ (p i), d, fun i => weighted_homogeneous_map_coeffs _ (p1 i),
    fun e => ht ((key t a₀ i).symm.trans (congrFun e i)), fun a => ?_⟩
  choose c hc using fun q => law q a
  refine ⟨∑ q : I, c q * q.1 t, funext fun i => ?_⟩
  rw [key, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc, Pi.smul_apply, smul_eq_mul, mul_right_comm]

end Torsion5
