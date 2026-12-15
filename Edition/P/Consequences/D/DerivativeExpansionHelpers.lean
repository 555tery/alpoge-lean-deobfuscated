/- Reading edition
Collects helper facts about vanishing under specialisation, building an algebra map from
matching relation ideals, a chain rule for derivations of evaluated polynomials, and an
identity for derivatives of homogenized quotients.
-/

module
public import P.Consequences.L.LinearDisjointnessIndependence
public import P.Consequences.C.CompositumSpecialisationDifferences
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DerivePolynomialDerivativeExpansion
open MvPolynomial

private theorem exists_linear_independent_eval_expansion {E L σ : Type} [Field E] [Field L] [Algebra E L] (Q : MvPolynomial σ L) :
    ∃ (h : ℕ) (l : Fin h → L) (polys6 : Fin h → MvPolynomial σ E), LinearIndependent E l ∧
      ∀ (A : Type) [CommRing A] [Algebra E A] (f : L →+* A), (∀ a : E, f (algebraMap E L a) = algebraMap E A a) →
        ∀ z : σ → A, eval₂ f z Q = ∑ u, f (l u) * aeval z (polys6 u) := by
  classical
  let V : Submodule E L := Submodule.span E (Set.range fun α : Q.support => Q.coeff α)
  haveI : Module.Finite E V := FiniteDimensional.span_of_finite E (Set.finite_range _)
  let hBoundA := Module.finBasis E V
  let l : Fin (Module.finrank E V) → L := fun u => (hBoundA u : L)
  have hl : LinearIndependent E l := hBoundA.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hmem : ∀ α ∈ Q.support, Q.coeff α ∈ V := fun α hα => Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩
  let c : (σ →₀ ℕ) → Fin (Module.finrank E V) → E := fun α u =>
    if h : α ∈ Q.support then hBoundA.repr ⟨Q.coeff α, hmem α h⟩ u else 0
  have hCoeffBound : ∀ α ∈ Q.support, Q.coeff α = ∑ u, c α u • l u := by
    intro α hα
    have := congrArg Subtype.val (hBoundA.sum_repr ⟨Q.coeff α, hmem α hα⟩)
    rw [Submodule.coe_sum] at this
    simpa only [c, dif_pos hα, Submodule.coe_smul] using this.symm
  refine ⟨_, l, fun u => ∑ α ∈ Q.support, monomial α (c α u), hl, fun A _ _ f hf z => ?_⟩
  conv_lhs => rw [Q.as_sum]
  simp only [eval₂_sum, eval₂_monomial, map_sum, aeval_monomial, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hCoeffBound α hα, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Algebra.smul_def, map_mul, hf]
  ring

theorem eval_eq_zero_of_specialises3 {E L K₀ M σ : Type} [Field E] [Field L] [Field K₀] [Field M] [Algebra E L]
    [Algebra E K₀] [Algebra E M] (i : L →ₐ[E] M) (i' : K₀ →ₐ[E] M)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i' i)) (w : σ → K₀) (e : σ → E)
    (hwe : ∀ q : MvPolynomial σ E, aeval w q = 0 → aeval e q = 0) (Q : MvPolynomial σ L)
    (hQ : eval₂ (i : L →+* M) (fun s => i' (w s)) Q = 0) :
    eval₂ (RingHom.id L) (fun s => algebraMap E L (e s)) Q = 0 := by
  obtain ⟨h, l, polys6, hl, hExp⟩ := exists_linear_independent_eval_expansion (E := E) Q
  have h1 := hExp M (i : L →+* M) (fun a => i.commutes a) fun s => i' (w s)
  rw [hQ] at h1
  have h2 : ∀ u, aeval (fun s => i' (w s)) (polys6 u) = i' (aeval w (polys6 u)) := fun u =>
    SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 i' w _
  have h3 := UsesStepsOfStabilizerClosure.coeff_eq_zero_of_productMap_inj i' i hi hl (κ := fun u => aeval w (polys6 u)) (by
    rw [h1]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [h2, mul_comm]
    rfl)
  rw [hExp L (RingHom.id L) (fun _ => rfl)]
  refine Finset.sum_eq_zero fun u _ => ?_
  have h4 : aeval (fun s => algebraMap E L (e s)) (polys6 u) = algebraMap E L (aeval e (polys6 u)) :=
    SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (Algebra.ofId E L) e _
  rw [h4, hwe _ (congrFun h3 u), map_zero, mul_zero]

theorem exists_algHom_of_same_relations {k K L n : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (ξ : n → K) (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) (y : n → L)
    (h1 : ∀ q : MvPolynomial n k, aeval ξ q = 0 → aeval y q = 0)
    (h2 : ∀ q : MvPolynomial n k, aeval y q = 0 → aeval ξ q = 0) : ∃ f : K →ₐ[k] L, ∀ l, f (ξ l) = y l := by
  obtain ⟨φ, hφ⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := k) ξ y h1
  let T := (aeval ξ : MvPolynomial n k →ₐ[k] K).range
  let gen : n → T := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, q, hq⟩ ha
    have hAuxBound6 : (⟨a, q, hq⟩ : T) = aeval gen q :=
      Subtype.ext (hq.symm.trans (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 T.val gen q))
    rw [hAuxBound6, ← SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4] at ha
    have hy : (fun l => φ (gen l)) = y := funext hφ
    have hq : aeval y q = 0 := by rw [← hy]; exact ha
    rw [hAuxBound6]
    exact Subtype.ext ((SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 T.val gen q).symm.trans (h2 q hq))
  haveI : IsFractionRing T K := IsFractionRing.of_field T K fun z => by
    have hz : z ∈ IntermediateField.adjoin k (Set.range ξ) := hξ ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  exact ⟨IsFractionRing.liftAlgHom (K := K) hinj, fun l =>
    (IsFractionRing.lift_algebraMap hinj (gen l)).trans (hφ l)⟩

theorem map_aeval_of_map_algebra_map {k L A σ τ : Type} [CommRing k] [CommRing L] [CommRing A] [Algebra k L] [Algebra k A]
    (φ : MvPolynomial σ L →+* A) (hφ : ∀ c : k, φ (C (algebraMap k L c)) = algebraMap k A c)
    (Λ : τ → MvPolynomial σ L) (q : MvPolynomial τ k) : φ (aeval Λ q) = aeval (fun t => φ (Λ t)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, MvPolynomial.algebraMap_apply, hφ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, aeval_X]

theorem derivation_aeval_chain_rule4 {k L A σ : Type} [CommRing k] [CommRing L] [CommRing A] [Algebra k L] [Algebra k A]
    [Fintype σ] (φ : MvPolynomial σ L →+* A) (hφ : ∀ c : k, φ (C (algebraMap k L c)) = algebraMap k A c)
    (Δ : Derivation k A A) (D' : L → L) (hComplexDiscNe : ∀ t, Δ (φ (C t)) = φ (C (D' t))) (hDerivX3 : ∀ s, Δ (φ (X s)) = 0)
    (x : σ → L) (p : MvPolynomial (σ ⊕ σ) k) :
    Δ (φ (aeval (Sum.elim (fun t => C (x t)) X) p)) =
      ∑ t, φ (C (D' (x t))) * φ (aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) p)) := by
  rw [map_aeval_of_map_algebra_map φ hφ, FieldDerivations.map_aeval_of_intertwining, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, hComplexDiscNe, hDerivX3, smul_zero, Finset.sum_const_zero, add_zero, smul_eq_mul,
    map_aeval_of_map_algebra_map φ hφ, mul_zero]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact mul_comm _ _

theorem deriv_quotient_homogenized_identity {k F : Type} [Field k] [Field F] [Algebra k F] {r g : ℕ} (Δ : Derivation k F F)
    (u : Fin (r + 1) → F) {b : Fin (r + 1)} (hu : u b ≠ 0) (N : ℕ) (d homog : Fin g → MvPolynomial (Fin (r + 1)) k)
    (hHomogSpec2 : ∀ a, (homog a).IsHomogeneous N ∧
      ∀ (R : Type) [CommRing R] [Algebra k R] (x : Fin (r + 1) → R), x b = 1 → aeval x (homog a) = aeval x (d a))
    (v : Fin g → F) (l : Fin (r + 1)) :
    (Δ (u l) * u b - u l * Δ (u b)) * u b ^ N - u b ^ 2 * ∑ a, v a * aeval u (homog a) =
      u b ^ (N + 2) * (Δ (u l / u b) - ∑ a, v a * aeval (fun m => u m / u b) (d a)) := by
  have hy : (fun m => u m / u b) b = 1 := div_self hu
  have hOff2 : u = u b • fun m => u m / u b := funext fun m => by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  have hA : ∀ a, aeval u (homog a) = u b ^ N * aeval (fun m => u m / u b) (d a) := fun a => by
    conv_lhs => rw [hOff2]
    rw [SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 (hHomogSpec2 a).1, (hHomogSpec2 a).2 F _ hy]
  have hS : ∑ a, v a * aeval u (homog a) = u b ^ N * ∑ a, v a * aeval (fun m => u m / u b) (d a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hA]; ring
  rw [hS, Derivation.leibniz_div]
  generalize ∑ a, v a * aeval (fun m => u m / u b) (d a) = S
  simp only [smul_eq_mul]
  field_simp
  ring

end ArithmeticResults.LogCotangent2.DerivePolynomialDerivativeExpansion
