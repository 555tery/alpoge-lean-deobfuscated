/- Reading edition
Constructs homogeneous equations for a polynomial image and proves that normalized
solutions recover the original chart coordinates through explicit homogeneous polynomials.
-/

module
public import P.Consequences.H.HomogeneousLiftsThroughRefinement

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace HomogeneousChartCover

theorem aeval_smul_of_isHomogeneous5 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem aeval_aeval3 {σ τ S : Type} [CommRing S] [Algebra k S] (f : τ → S) (g : σ → MvPolynomial τ k)
    (p : MvPolynomial σ k) : aeval f (aeval g p) = aeval (fun i => aeval f (g i)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem quotient_mk_aeval2 {σ : Type} (J : Ideal (MvPolynomial (Fin (r + 1)) k)) (f : σ → MvPolynomial (Fin (r + 1)) k)
    (p : MvPolynomial σ k) : Ideal.Quotient.mk J (aeval f p) = aeval (fun i => Ideal.Quotient.mk J (f i)) p := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k, ← AlgHom.comp_apply, comp_aeval]

theorem aeval_eq_of_sub_mem_span {R : Type} [CommRing R] [Algebra k R] {x : Fin (r + 1) → R}
    (hx : ∀ j, aeval x (ρ j) = 0) {p q : MvPolynomial (Fin (r + 1)) k} (h : p - q ∈ Ideal.span (Set.range ρ)) :
    aeval x p = aeval x q := by
  have hle : Ideal.span (Set.range ρ) ≤ RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact RingHom.mem_ker.2 (hx j)
  have := RingHom.mem_ker.1 (hle h)
  rwa [map_sub, sub_eq_zero] at this

theorem isHomogeneous_of_eq {σ : Type} {p : MvPolynomial σ k} {m n : ℕ} (h : p.IsHomogeneous m) (e : m = n) :
    p.IsHomogeneous n :=
  e ▸ h

variable (F : HomogeneousChartCover ρ)

theorem phi_homogeneous (d : Fin (F.r₁ + 1)) : (F.Φ d).IsHomogeneous F.D := by
  rw [F.eq_mul d]
  exact isHomogeneous_of_eq ((isHomogeneous_X k (F.chart2 d)).mul (F.isHomog d))
    (by have := F.pos; omega)

theorem coordinate_monomial_homogeneous (b l : Fin (r + 1)) :
    (X l * X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (1 * F.D) := by
  exact isHomogeneous_of_eq ((isHomogeneous_X k l).mul
    (show (X b ^ (F.D - 1) : MvPolynomial (Fin (r + 1)) k).IsHomogeneous (F.D - 1) from isHomogeneous_X_pow _ _))
    (by have := F.pos; omega)

def ratio_scalar_descends (b l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.exists_homogeneous_lift 1 (F.coordinate_monomial_homogeneous b l)).choose

theorem linearForm_homogeneous (b l : Fin (r + 1)) : (F.ratio_scalar_descends b l).IsHomogeneous 1 :=
  (F.exists_homogeneous_lift 1 (F.coordinate_monomial_homogeneous b l)).choose_spec.1

theorem linear_form_sub_monomial_mem_span (b l : Fin (r + 1)) :
    aeval F.Φ (F.ratio_scalar_descends b l) - X l * X b ^ (F.D - 1) ∈ Ideal.span (Set.range ρ) :=
  (F.exists_homogeneous_lift 1 (F.coordinate_monomial_homogeneous b l)).choose_spec.2

def lossWeight (c : Fin (F.r₁ + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  (F.exists_homogeneous_lift (F.D - 1) ((F.isHomog c).pow F.D)).choose

theorem loss_weight_homogeneous (c : Fin (F.r₁ + 1)) : (F.lossWeight c).IsHomogeneous (F.D - 1) :=
  (F.exists_homogeneous_lift (F.D - 1) ((F.isHomog c).pow F.D)).choose_spec.1

theorem loss_weight_sub_power_mem_span (c : Fin (F.r₁ + 1)) :
    aeval F.Φ (F.lossWeight c) - F.deflatedFiber c ^ F.D ∈ Ideal.span (Set.range ρ) :=
  (F.exists_homogeneous_lift (F.D - 1) ((F.isHomog c).pow F.D)).choose_spec.2

def coord2 (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.ratio_scalar_descends (F.chart2 c) l * F.lossWeight c

theorem coord_homogeneous (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) : (F.coord2 c l).IsHomogeneous F.D := by
  exact isHomogeneous_of_eq ((F.linearForm_homogeneous (F.chart2 c) l).mul (F.loss_weight_homogeneous c))
    (by have := F.pos; omega)

theorem quotient_aeval_coord_eq (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.coord2 c l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * (X (F.chart2 c) ^ (F.D - 1) * F.deflatedFiber c ^ F.D)) := by
  rw [coord2, map_mul, map_mul, Ideal.Quotient.eq.2 (F.linear_form_sub_monomial_mem_span _ l), Ideal.Quotient.eq.2 (F.loss_weight_sub_power_mem_span c),
    ← map_mul, mul_assoc]

theorem aeval_coord_sub_mem_span (c : Fin (F.r₁ + 1)) (l : Fin (r + 1)) :
    aeval F.Φ (F.coord2 c l) - X l * (X (F.chart2 c) ^ (F.D - 1) * F.deflatedFiber c ^ F.D) ∈ Ideal.span (Set.range ρ) :=
  Ideal.Quotient.eq.1 (F.quotient_aeval_coord_eq c l)

abbrev RelationIndex4 : Type := Fin (F.r₁ + 1) ⊕ (Fin (F.r₁ + 1) × Fin F.n₀) ⊕ (Fin (F.r₁ + 1) × Fin (F.r₁ + 1))

def chartEquation : F.RelationIndex4 → MvPolynomial (Fin (F.r₁ + 1)) k
  | .inl c => F.ratio_scalar_descends (F.chart2 c) (F.chart2 c) * F.lossWeight c - X c ^ F.D
  | .inr (.inl (c, j)) => aeval (F.coord2 c) (ρ (F.eqn j))
  | .inr (.inr (c, d)) => X d * X c ^ (F.D * F.D) - F.ratio_scalar_descends (F.chart2 c) (F.chart2 c) * aeval (F.coord2 c) (F.Φ d)

def relationCount : ℕ := Fintype.card F.RelationIndex4

def indexedChartEquation (i : Fin F.relationCount) : MvPolynomial (Fin (F.r₁ + 1)) k :=
  F.chartEquation ((Fintype.equivFin F.RelationIndex4).symm i)

theorem relation_poly_homogeneous (hρ : Homogeneous2 ρ) (i : F.RelationIndex4) : ∃ e, (F.chartEquation i).IsHomogeneous e := by
  have hD := F.pos
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · have h1 : (F.ratio_scalar_descends (F.chart2 c) (F.chart2 c) * F.lossWeight c).IsHomogeneous F.D := by
      convert (F.linearForm_homogeneous _ _).mul (F.loss_weight_homogeneous c) using 1
      omega
    exact ⟨F.D, h1.sub (isHomogeneous_X_pow _ _)⟩
  · obtain ⟨e, he⟩ := hρ (F.eqn j)
    exact ⟨F.D * e, he.aeval _ (F.coord_homogeneous c)⟩
  · exact ⟨1 + F.D * F.D, ((isHomogeneous_X k d).mul (isHomogeneous_X_pow _ _)).sub
      ((F.linearForm_homogeneous _ _).mul ((F.phi_homogeneous d).aeval _ (F.coord_homogeneous c)))⟩

theorem relations_homogeneous (hρ : Homogeneous2 ρ) : Homogeneous2 F.indexedChartEquation :=
  fun i => F.relation_poly_homogeneous hρ _

theorem aeval_relation_poly_mem_span (hρ : Homogeneous2 ρ) (i : F.RelationIndex4) :
    aeval F.Φ (F.chartEquation i) ∈ Ideal.span (Set.range ρ) := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hl : ∀ b l, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.ratio_scalar_descends b l)) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l * X b ^ (F.D - 1)) := fun b l => Ideal.Quotient.eq.2 (F.linear_form_sub_monomial_mem_span b l)
  have hΦ : ∀ d, Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.Φ d) =
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.chart2 d)) * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (F.deflatedFiber d) := fun d => by
    rw [F.eq_mul, map_mul]
  have hsub : ∀ (e : ℕ) (p : MvPolynomial (Fin (r + 1)) k), p.IsHomogeneous e → ∀ c,
      Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (aeval (F.coord2 c) p)) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.chart2 c) ^ (F.D - 1) * F.deflatedFiber c ^ F.D) ^ e * Ideal.Quotient.mk (Ideal.span (Set.range ρ)) p := by
    intro e p hp c
    rw [aeval_aeval3, quotient_mk_aeval2]
    have : (fun l => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (aeval F.Φ (F.coord2 c l))) =
        Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X (F.chart2 c) ^ (F.D - 1) * F.deflatedFiber c ^ F.D) •
          fun l : Fin (r + 1) => Ideal.Quotient.mk (Ideal.span (Set.range ρ)) (X l : MvPolynomial (Fin (r + 1)) k) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [F.quotient_aeval_coord_eq, map_mul, mul_comm]
    rw [this, aeval_smul_of_isHomogeneous5 hp, ← quotient_mk_aeval2, aeval_X_left_apply]
  obtain ⟨D', hD⟩ : ∃ D' : ℕ, F.D = D' + 1 := ⟨F.D - 1, by have := F.pos; omega⟩
  rcases i with c | ⟨c, j⟩ | ⟨c, d⟩
  · simp only [chartEquation, map_sub, map_mul, map_pow, aeval_X, hl, hΦ,
      Ideal.Quotient.eq.2 (F.loss_weight_sub_power_mem_span c)]
    rw [hD, Nat.add_sub_cancel]
    ring
  · simp only [chartEquation]
    obtain ⟨e, he⟩ := hρ (F.eqn j)
    rw [hsub e _ he, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self (F.eqn j))), mul_zero]
  · simp only [chartEquation, map_sub, map_mul, map_pow, aeval_X]
    rw [hsub _ _ (F.phi_homogeneous d) c]
    simp only [map_mul, map_pow, hl, hΦ]
    rw [hD, Nat.add_sub_cancel]
    ring

def FieldInequalityAt (T : ProjectiveGroupFunctor ρ) {R : Type} [CommRing R] [Algebra k R] (P : T.CoordinateFamily R) (c : Fin (F.r₁ + 1))
    (z : Fin (F.r₁ + 1) → R) : Prop :=
  z c = 1 ∧ ∃ x u, T.FieldInequalityAt P (F.chart2 c) x ∧ ∀ d, z d = u * aeval x (F.Φ d)

theorem relations_vanish_on_chart (hρ : Homogeneous2 ρ) {T : ProjectiveGroupFunctor ρ} {R : Type} [CommRing R] [Algebra k R]
    {P : T.CoordinateFamily R} {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (h : F.FieldInequalityAt T P c z) (i : Fin F.relationCount) :
    aeval z (F.indexedChartEquation i) = 0 := by
  obtain ⟨-, x, u, hx, hz⟩ := h
  obtain ⟨-, hRhoX⟩ := T.pointLift hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  obtain ⟨e, he⟩ := F.relation_poly_homogeneous hρ ((Fintype.equivFin F.RelationIndex4).symm i)
  change aeval z (F.chartEquation _) = 0
  rw [hz', aeval_smul_of_isHomogeneous5 he, ← aeval_aeval3,
    aeval_eq_of_sub_mem_span hRhoX (q := 0) (by rw [sub_zero]; exact F.aeval_relation_poly_mem_span hρ _), map_zero, mul_zero]

theorem exists_point_of_chart_solution {T : ProjectiveGroupFunctor ρ} (hT : ∀ j, T.degreeBound30 j) {R : Type} [CommRing R] [Algebra k R]
    {c : Fin (F.r₁ + 1)} {z : Fin (F.r₁ + 1) → R} (hc : z c = 1) (hz : ∀ i, aeval z (F.indexedChartEquation i) = 0) :
    ∃ P, F.FieldInequalityAt T P c z := by
  have hrel : ∀ i, aeval z (F.chartEquation i) = 0 := fun i => by
    have := hz (Fintype.equivFin F.RelationIndex4 i)
    change aeval z (F.chartEquation ((Fintype.equivFin F.RelationIndex4).symm (Fintype.equivFin F.RelationIndex4 i))) = 0 at this
    rwa [Equiv.symm_apply_apply] at this
  have hxb : aeval z (F.coord2 c (F.chart2 c)) = 1 := by
    have := hrel (.inl c)
    simp only [chartEquation, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, sub_eq_zero] at this
    rw [coord2, map_mul, this]
  have hx0 : ∀ i, aeval (fun l => aeval z (F.coord2 c l)) (ρ (F.eqn i)) = 0 := fun i => by
    have := hrel (.inr (.inl (c, i)))
    rwa [chartEquation, aeval_aeval3] at this
  have hx : ∀ j, aeval (fun l => aeval z (F.coord2 c l)) (ρ j) = 0 := by
    intro j
    have hle : Ideal.span (Set.range fun i => ρ (F.eqn i)) ≤
        RingHom.ker (aeval (fun l => aeval z (F.coord2 c l)) : MvPolynomial (Fin (r + 1)) k →ₐ[k] R) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_ker.2 (hx0 i)
    exact RingHom.mem_ker.1 (hle (F.mem_span j))
  obtain ⟨P, hP⟩ := T.exists_point_of_chart_solution (hT (F.chart2 c)) hxb hx
  refine ⟨P, hc, _, aeval z (F.ratio_scalar_descends (F.chart2 c) (F.chart2 c)), hP, fun d => ?_⟩
  have := hrel (.inr (.inr (c, d)))
  simp only [chartEquation, map_sub, map_mul, map_pow, aeval_X, hc, one_pow, mul_one, sub_eq_zero] at this
  rw [this, aeval_aeval3]

theorem recover_chart_coords {T : ProjectiveGroupFunctor ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.CoordinateFamily R} {c : Fin (F.r₁ + 1)}
    {z : Fin (F.r₁ + 1) → R} {x : Fin (r + 1) → R} {u : R} (hx : T.FieldInequalityAt P (F.chart2 c) x) (hc : z c = 1)
    (hz : ∀ d, z d = u * aeval x (F.Φ d)) : x = fun l => aeval z (F.coord2 c l) := by
  obtain ⟨hxb, hRhoX⟩ := T.pointLift hx
  have hz' : z = u • fun d => aeval x (F.Φ d) := funext fun d => by rw [hz d, Pi.smul_apply, smul_eq_mul]
  have hu : u * aeval x (F.deflatedFiber c) = 1 := by
    have := hz c
    rw [hc, F.eq_mul, map_mul, aeval_X, hxb, one_mul] at this
    exact this.symm
  funext l
  rw [hz', aeval_smul_of_isHomogeneous5 (F.coord_homogeneous c l), ← aeval_aeval3,
    aeval_eq_of_sub_mem_span hRhoX (F.aeval_coord_sub_mem_span c l)]
  simp only [map_mul, map_pow, aeval_X, hxb, one_pow, one_mul]
  rw [mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

end HomogeneousChartCover
end ArithmeticResults.LogCotangent2
