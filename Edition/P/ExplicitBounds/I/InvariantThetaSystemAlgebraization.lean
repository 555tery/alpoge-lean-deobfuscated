/- Reading edition
Combines algebraic representatives, conjugation invariance and addition relations to
construct a variety with projective coordinates and a surjective additive uniformization
having the prescribed lattice kernel.
-/

import P.ExplicitBounds.T.ThetaUniformizationAndConjugation

open ArithBounds.AbelianVariety2 ArithBounds.Embedding6
namespace ArithBounds.ThetaAlgebraization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {e : RationalAlgebraicClosure →+* ℂ}
    {ι κ : Type}
  [Fintype ι] [Fintype κ] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'} {f : E → ι → ℂ} {f' : E' → κ →
    ℂ}
  {K F : AlgebraicIntermediateField}
section
variable {A R σ M : Type} [CommRing A] [CommRing R] [AddCommMonoid M]

private theorem eval2_weighted_scaling (g : A →+* R)
    (χ : Multiplicative M →* R)
    {w : σ → M} {p : MvPolynomial σ A}
    {d : M} (hp : IsWeightedHomogeneous w p d) (v : σ → R) :
    eval₂ g (fun s => χ (.ofAdd (w s)) * v s) p = χ (.ofAdd d) * eval₂ g v p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, ofAdd_sum, map_prod]
  simp only [mul_pow, Finset.prod_mul_distrib, ofAdd_nsmul, map_pow]
  ring

theorem eval_smul_of_homogeneous12 (g : A →+* R) {p : MvPolynomial σ A} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : R)
    (v : σ → R) : eval₂ g (c • v) p = c ^ d * eval₂ g v p := by
  have := eval2_weighted_scaling g (powersHom R c) hp v
  simp only [Pi.one_apply, powersHom_apply, toAdd_ofAdd, pow_one] at this
  exact this

private theorem eval2_triple_smul_eq_zero2 (g : A →+* R) {p : MvPolynomial (Σ _ : Fin 3, σ) A}
    {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, σ => Finsupp.single s.1 1) p d)
    (c : Fin 3 → R) (v : Fin 3 → σ → R) (h : eval₂ g (fun s => v s.1 s.2) p = 0) :
    eval₂ g (fun s => (c s.1 • v s.1) s.2) p = 0 := by
  let χ : Multiplicative (Fin 3 →₀ ℕ) →* R :=
    { toFun := fun a => ∏ j, c j ^ a.toAdd j
      map_one' := by simp
      map_mul' := fun a b => by simp [pow_add, Finset.prod_mul_distrib] }
  have := eval2_weighted_scaling g χ hp fun s => v s.1 s.2
  rw [h, mul_zero] at this
  rw [← this]
  congr 1
  ext s
  simp [χ, Finsupp.single_apply, pow_ite]

private theorem weighted_homogeneous_rename {τ N : Type} [AddCommMonoid N] (φ : M →+ N)
    {w : σ →
    M} {w' : τ → N}
    {k : σ → τ} (hk : ∀ s, w' (k s) = φ (w s)) {p : MvPolynomial σ A} {d : M}
    (hp : IsWeightedHomogeneous w p d) : IsWeightedHomogeneous w' (rename k p) (φ d) := by
  intro m hm
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero k p m hm
  rw [← hp hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (fun _ _ _ => add_smul ..), map_finsuppSum]
  simp only [hk, map_nsmul]

theorem differentiable_eval2_3 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (g : A →+* ℂ)
    {v : X → σ → ℂ} (h : ∀ s, Differentiable ℂ fun x => v x s) (p : MvPolynomial σ A) :
    Differentiable ℂ fun x => eval₂ g (v x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p s hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (h s)

end

private theorem eval2_embedded_coordinates {σ : Type} (y : σ →
    RationalAlgebraicClosure) (p : MvPolynomial σ RationalAlgebraicClosure) :
    eval₂ e (fun s => e (y s)) p = e (eval y p) := by
  rw [← eval₂_id, eval₂_comp_left, RingHom.comp_id]
  rfl

private theorem exists_algebraic_scalar {σ : Type} {y y' : σ →
    RationalAlgebraicClosure} {c : ℂ} (h0 : y' ≠ 0)
    (h : (fun i => e (y i)) = c • fun i => e (y' i)) : ∃ c' : RationalAlgebraicClosure, y = c' • y' := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  refine ⟨y j / y' j, funext fun i => e.injective ?_⟩
  have a := congrFun h i
  have b := congrFun h j
  have : e (y' j) ≠ 0 := (map_ne_zero e).2 hj
  simp only [Pi.smul_apply, smul_eq_mul] at a b ⊢
  rw [map_mul, map_div₀, a, b, mul_div_cancel_right₀ _ this]

variable (e f) in
def isAlgebraicRepresentative (z : E) (y : ι → RationalAlgebraicClosure) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ f z = c • fun i => e (y i)

section
variable (h : ProjectiveLatticeUniformization e Λ f) {z w : E} {y y' : ι → RationalAlgebraicClosure}
include h
omit [FiniteDimensional ℂ E]

private theorem representative_of_smul_eq {c : ℂ} (k : f z = c • fun i => e (y i)) :
    isAlgebraicRepresentative e f z y :=
  ⟨c, fun c0 => h.ne z (by rw [k, c0, zero_smul]), k⟩

private theorem representative_ne_zero (k : isAlgebraicRepresentative e f z y) : y ≠ 0 := by
  rintro rfl
  obtain ⟨c, -, k⟩ := k
  exact h.ne z (k.trans (funext fun i => by simp))

private theorem quotient_eq_of_smul_representatives (k : isAlgebraicRepresentative e f z y)
    (k' : isAlgebraicRepresentative e f w y') {a : RationalAlgebraicClosure} (ha : y = a • y') :
    (z : E ⧸ Λ) = w := by
  obtain ⟨c, -, k⟩ := k
  obtain ⟨c', c0, k'⟩ := k'
  refine QuotientAddGroup.eq_iff_sub_mem.2 ((h.inj z w).1 ⟨c * e a / c', ?_⟩)
  rw [k, k', ha]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  field_simp

private theorem representative_of_quotient_eq (k : isAlgebraicRepresentative e f z y)
    (k' : (w : E ⧸ Λ) = z) :
    isAlgebraicRepresentative e f w y := by
  obtain ⟨c, -, k⟩ := k
  obtain ⟨a, ha⟩ := (h.inj w z).2 (QuotientAddGroup.eq_iff_sub_mem.1 k')
  exact representative_of_smul_eq h (by rw [ha, k, smul_smul])

omit h [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] in
private theorem representatives_proportional (k : isAlgebraicRepresentative e f z y)
    (k' : isAlgebraicRepresentative e f z y') (h0 : y' ≠ 0) : ∃ a : RationalAlgebraicClosure, y = a • y' := by
  obtain ⟨c, c0, k⟩ := k
  obtain ⟨c', -, k'⟩ := k'
  exact exists_algebraic_scalar (e := e) (c := c⁻¹ * c') h0 (by
    rw [mul_smul, ← k', k, inv_smul_smul₀ c0])

private theorem representative_conjugate {σ : RingAut ℂ} {φ : E ⧸ Λ →+ E ⧸ Λ}
    (v : isThetaConjugation f σ φ)
    {g : RingAut RationalAlgebraicClosure}
    (hg : ∀ a, σ (e a) = e (g a)) (k : isAlgebraicRepresentative e f z y) (k' : φ z = w) :
    isAlgebraicRepresentative e f w fun i => g (y i) := by
  obtain ⟨c, c0, k⟩ := k
  obtain ⟨a, ha⟩ := v z w k'
  have a0 : a ≠ 0 := by
    rintro rfl
    exact h.ne z (funext fun i => σ.injective (by simpa using congrFun ha i))
  refine representative_of_smul_eq h (c := a⁻¹ * σ c) ?_
  rw [mul_smul, eq_inv_smul_iff₀ a0, ← ha, k]
  ext i
  simp [hg]

end

private theorem exists_algebraic_point_subgroup (h : ProjectiveLatticeUniformization e Λ f) :
    ∃ G : AddSubgroup (E ⧸ Λ), ∀ z : E, (z : E ⧸ Λ) ∈ G ↔ ∃ y, isAlgebraicRepresentative e f z y := by
  let T : (Fin 2 → E) →L[ℂ] E := .proj 0 - .proj 1
  refine ⟨AddSubgroup.ofSub {a | ∃ y, isAlgebraicRepresentative e f a.out y} ⟨0, ?_⟩ fun a ⟨y, hy⟩ b ⟨y',
    hy'⟩ => ?_,
    fun z => exists_congr fun y =>
      ⟨fun k => representative_of_quotient_eq h k (Quotient.out_eq _).symm,
      fun k => representative_of_quotient_eq h k (Quotient.out_eq _)⟩⟩
  · obtain ⟨c, y, k⟩ := h.alg 0 1 one_ne_zero (by simp)
    exact ⟨y, representative_of_quotient_eq h (representative_of_smul_eq h k)
      (Quotient.out_eq _)⟩
  · obtain ⟨c, y'', k⟩ :=
      h.map_preserves_algebraic_coordinates h T (fun z hz => sub_mem (hz 0) (hz 1)) (z := ![a.out, b.out])
      (Fin.forall_fin_two.2 ⟨hy.imp fun _ k => ⟨_, k.2⟩, hy'.imp fun _ k => ⟨_, k.2⟩⟩)
    refine ⟨y'', representative_of_quotient_eq h (representative_of_smul_eq h k)
      ((Quotient.out_eq _).trans ?_)⟩
    show _ = ((a.out - b.out : E) : E ⧸ Λ)
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq', sub_eq_add_neg]

private theorem vanishes_on_cone_of_algebraic_points (h : ProjectiveLatticeUniformization e Λ f)
    {p : MvPolynomial ι RationalAlgebraicClosure}
    (k : ∀ z y, isAlgebraicRepresentative e f z y → ∀ c : RationalAlgebraicClosure, eval (c • y) p = 0) (c : ℂ) (z : E) :
    eval₂ e (c • f z) p = 0 := by
  have d := differentiable_eval2_3 e (v := fun z => c • f z)
    (fun s => (differentiable_pi.1 h.diff s).const_smul c) p
  refine congrFun (d.continuous.ext_on h.torsion_preimage_dense continuous_const fun z ⟨n, n0, hn⟩ => ?_) z
  obtain ⟨a, y, hy⟩ := h.alg z n n0 hn
  let Q : Polynomial ℂ := eval₂ (Polynomial.C.comp e)
    (fun i => Polynomial.X * Polynomial.C (e (y i))) p
  have hQ : ∀ t, Q.eval t = eval₂ e (t • fun i => e (y i)) p := fun t => by
    rw [← Polynomial.coe_evalRingHom, eval₂_comp_left]
    congr 1 <;> ext <;> simp
    exact mul_comm _ _
  have : Q = 0 := Q.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).mono (by
      rintro _ ⟨m, rfl⟩
      have := congrArg e (k z y (representative_of_smul_eq h hy) m)
      rw [← eval2_embedded_coordinates, map_zero] at this
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ, ← this]
      congr 1
      ext i
      simp))
  show eval₂ e (c • f z) p = 0
  rw [hy, smul_smul, ← hQ, this, Polynomial.eval_zero]

omit [FiniteDimensional ℂ E] in
private theorem cone_vanishing_mul_iff_factor (h : ProjectiveLatticeUniformization e Λ f)
    {p q : MvPolynomial ι RationalAlgebraicClosure}
    (k : ∀ (c : ℂ) z, eval₂ e (c • f z) (p * q) = 0) :
    (∀ (c : ℂ) z, eval₂ e (c • f z) p = 0) ∨ ∀ (c : ℂ) z, eval₂ e (c • f z) q = 0 := by
  by_contra! n
  obtain ⟨⟨c, z, h1⟩, c', z', h2⟩ := n
  have d : ∀ r : MvPolynomial ι RationalAlgebraicClosure, AnalyticOnNhd ℂ
      (fun t : ℂ => eval₂ e ((c + t * (c' - c)) • f (z + t • (z' - z))) r) Set.univ := fun r =>
    Complex.analyticOnNhd_univ_iff_differentiable.2 (differentiable_eval2_3 e
      (fun s => by
      have := differentiable_pi.1 h.diff s
      simp only [Pi.smul_apply, smul_eq_mul]
      exact Differentiable.mul (by fun_prop) (this.comp (by fun_prop))) r)
  rcases (d p).eq_zero_or_eq_zero_of_mul_eq_zero (d q) (fun t _ => by
    rw [← eval₂_mul, k]) isPreconnected_univ with a | a
  · exact h1 (by simpa using a 0 trivial)
  · exact h2 (by simpa using a 1 trivial)

section
variable {A : AbelianVariety4 K} {c : ProjectiveCoordinateCover A.X ι} {x : AlgebraicPoints2 A → ι →
    RationalAlgebraicClosure} {u : E → Points2 A (e.comp (algebraMap K RationalAlgebraicClosure))}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] in
private theorem point_eq_of_scaled_coordinates (hu : ∀ z, c.HasProjectiveCoords (u z).toSchemeHom (f z))
    {P : Points2 A (e.comp (algebraMap K RationalAlgebraicClosure))} {y : ι → ℂ}
    {a : ℂ} {z : E} (k : c.HasProjectiveCoords P.toSchemeHom y) (r : y = a • f z) : P = u z := by
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨j, -, n, -⟩ := k
    simp [r] at n
  exact ProjectiveCoordinateCover.HasProjectiveCoords.ext c k ((ProjectiveCoordinateCover.HasProjectiveCoords.coordinates_iff_unit_smul c (hu z)).2
    ⟨Units.mk0 a a0, r⟩)

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] in
private theorem addition_relation_of_analytic_lifts (fl : ∀ P Q, ∃ z w, ∀ j : Fin 3, ∃ a : ℂ,
      (fun i => e (x (![P, Q, P + Q] j) i)) = a • f (![z, w, z + w] j))
    {q : MvPolynomial (Σ _ : Fin 3, ι) RationalAlgebraicClosure} {d : Fin 3 →₀ ℕ}
    (hq : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) q d)
    (k : ∀ z w, eval₂ e (fun s => f (![z, w, z + w] s.1) s.2) q = 0) (P Q : AlgebraicPoints2 A) :
    eval (fun s => x (![P, Q, P + Q] s.1) s.2) q = 0 := by
  obtain ⟨z, w, ha⟩ := fl P Q
  choose a ha using ha
  refine e.injective ?_
  rw [← eval2_embedded_coordinates, map_zero, ← eval2_triple_smul_eq_zero2 e hq a (fun j =>
    f (![z, w, z + w] j)) (k z w)]
  congr 1
  ext s
  exact congrFun (ha s.1) s.2

variable (h : ProjectiveLatticeUniformization e Λ f) (t2 : ∀ P, c.HasProjectiveCoords P.toSchemeHom (x P))
  (fl : ∀ P Q, ∃ z w, ∀ j : Fin 3, ∃ a : ℂ, (fun i => e (x (![P, Q, P + Q] j) i)) = a • f (![z, w,
    z + w] j))
  (hu : ∀ z, c.HasProjectiveCoords (u z).toSchemeHom (f z))
include h t2 fl hu

private theorem uniformization_map_add2 (z w : E) : u (z + w) = u z + u w := by
  obtain ⟨y, hy⟩ := c.exists_projective_coords_of_local_ring (u z + u w).toSchemeHom
  obtain ⟨p, d, p1, p2, hDecomp44⟩ := h.laws_of_lattice_preserving_map h (.proj 0 + .proj 1 : (Fin 2 → E) →L[ℂ] E)
    (fun z hz => add_mem (hz 0) (hz 1)) ![z, w]
  let k : (Σ _ : Fin 2, ι) → Σ _ : Fin 3, ι := fun s => ⟨s.1.castSucc, s.2⟩
  have hq : ∀ i j, IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1)
      (rename k (p i) * X ⟨2, j⟩) (d.mapDomain Fin.castSucc + Finsupp.single 2 1) := fun i j => by
    have a1 := weighted_homogeneous_rename (Finsupp.mapDomain.addMonoidHom
      (Fin.castSucc (n := 2)))
      (w' := fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) (k := k)
      (fun s => (Finsupp.mapDomain_single (f := Fin.castSucc) (a := s.1) (b := 1)).symm) (p1 i)
    have a2 := isWeightedHomogeneous_X RationalAlgebraicClosure
      (fun s : Σ _ : Fin 3, ι => (Finsupp.single s.1 1 : Fin 3 →₀ ℕ)) ⟨2, j⟩
    exact a1.mul a2
  have ev : ∀ (v : Fin 3 → ι → ℂ) (z : Fin 2 → E), (∀ j, v j.castSucc = f (z j)) → ∀ i,
      eval₂ e (fun s => v s.1 s.2) (rename k (p i)) = eval₂ e (fun s => f (z s.1) s.2) (p i) :=
    fun v z hWitness i => by
      rw [eval₂_rename]
      congr 1
      ext s
      exact congrFun (hWitness s.1) s.2
  have hq' : ∀ i j, IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1)
      (rename k (p i) * X ⟨2, j⟩ - rename k (p j) * X ⟨2, i⟩)
      (d.mapDomain Fin.castSucc + Finsupp.single 2 1) := fun i j =>
    (mem_weightedHomogeneousSubmodule RationalAlgebraicClosure _ _ _).1 (Submodule.sub_mem _
      ((mem_weightedHomogeneousSubmodule RationalAlgebraicClosure _ _ _).2 (hq i j))
      ((mem_weightedHomogeneousSubmodule RationalAlgebraicClosure _ _ _).2 (hq j i)))
  have hEvalEq7 : ∀ (z w : E) (y : ι → ℂ) (a : ℂ), (fun k => eval₂ e (fun s : Σ _ : Fin 2, ι =>
      f (![z, w] s.1) s.2) (p k)) = a • f (z + w) → ∀ i j, eval₂ e (fun s => ![f z, f w, y] s.1 s.2)
        (rename k (p i) * X ⟨2, j⟩ - rename k (p j) * X ⟨2, i⟩) =
          a * f (z + w) i * y j - a * f (z + w) j * y i := fun z w y a ha i j => by
    have := ev ![f z, f w, y] ![z, w] (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [eval₂_sub, eval₂_mul, eval₂_mul, this, this, eval₂_X, eval₂_X, congrFun ha i,
      congrFun ha j]
    rfl
  have mulVec_coeff_eigen : ∀ j, c.HasProjectiveCoords (![u z, u w, u z + u w] j).toSchemeHom (![f z, f w, y] j) := fun j => by
    fin_cases j
    exacts [hu z, hu w, hy]
  have r := fun i j => addition_relation_base_change c t2 (hq' i j) (addition_relation_of_analytic_lifts fl
    (hq' i j) fun z w => by
    obtain ⟨a, ha⟩ := hDecomp44 ![z, w]
    have e1 : (fun s : Σ _ : Fin 3, ι => f (![z, w, z + w] s.1) s.2) =
        fun s => ![f z, f w, f (z + w)] s.1 s.2 := by
      ext ⟨j, i⟩
      fin_cases j <;> rfl
    rw [e1, hEvalEq7 z w _ a ha]
    ring) ℂ e (u z) (u w) mulVec_coeff_eigen
  obtain ⟨a, ha⟩ := hDecomp44 ![z, w]
  have a0 : a ≠ 0 := by
    rintro rfl
    exact p2 (ha.trans (zero_smul _ _))
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne (z + w))
  refine (point_eq_of_scaled_coordinates hu hy (a := y i / f (z + w) i) (funext fun j => ?_)).symm
  have t := (hEvalEq7 z w y a ha i j).symm.trans (r i j)
  replace hi : f (z + w) i ≠ 0 := hi
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  exact mul_left_cancel₀ a0 (by linear_combination t)

private theorem exists_additive_uniformization :
    ∃ u : E →+ Points2 A (e.comp (algebraMap K RationalAlgebraicClosure)), ThetaUniformization2 e A c Λ f u := by
  have add := uniformization_map_add2 h t2 fl hu
  refine ⟨AddMonoidHom.mk' u add, fun P => ?_, AddSubgroup.ext fun z => ?_, hu⟩
  · obtain ⟨y, hy⟩ := c.exists_projective_coords_of_local_ring P.toSchemeHom
    obtain ⟨y', hy'⟩ := c.exists_projective_coords_of_local_ring (P + P).toSchemeHom
    obtain ⟨z, a, r⟩ := h.exists_smul_of_theta_equations (y := y) (by
      rintro rfl
      obtain ⟨j, -, n, -⟩ := hy
      simp at n) fun p d hp k => by
        have hq := weighted_homogeneous_rename (Finsupp.singleAddHom (0 : Fin 3))
          (w' := fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) (k := Sigma.mk 0)
          (fun s => rfl) hp
        have := addition_relation_base_change c t2 hq (addition_relation_of_analytic_lifts fl hq fun z w => by
          rw [eval₂_rename]; exact k z) ℂ e P P
          (y := ![y, y, y']) fun j => by
            fin_cases j
            exacts [hy, hy, hy']
        rwa [eval₂_rename] at this
    exact ⟨z, (point_eq_of_scaled_coordinates hu hy r).symm⟩
  · rw [AddMonoidHom.mem_ker, ← map_zero (AddMonoidHom.mk' u add), ← sub_zero z, ← h.inj, sub_zero]
    refine ⟨fun k => ?_, fun ⟨a, r⟩ => point_eq_of_scaled_coordinates hu (hu z) r⟩
    replace k : u z = u 0 := k
    obtain ⟨a, r⟩ := (ProjectiveCoordinateCover.HasProjectiveCoords.coordinates_iff_unit_smul c (hu 0)).1 (k ▸ hu z)
    exact ⟨a, r⟩

end

theorem ProjectiveLatticeUniformization.exists_abelianVariety_realization (h : ProjectiveLatticeUniformization e Λ f) (K : AlgebraicIntermediateField)
    (hK : ∀ σ : RingAut ℂ, (∀ x ∈ K, σ (e x) = e x) → ∃ φ : E ⧸ Λ →+ E ⧸ Λ, isThetaConjugation f σ φ) :
    ∃ (A : AbelianVariety4 K) (c : ProjectiveCoordinateCover A.X ι) (u : E →+ Points2 A
      (e.comp (algebraMap K RationalAlgebraicClosure))),
      ThetaUniformization2 e A c Λ f u := by
  classical
  obtain ⟨G, hG⟩ := exists_algebraic_point_subgroup h
  have rep : ∀ a : G, ((a.1.out : E) : E ⧸ Λ) = a.1 := fun a => Quotient.out_eq _
  choose x hx' using fun a : G => (hG a.1.out).1 ((rep a).symm ▸ a.2)
  have hx : ∀ (a : G) (z : E), (z : E ⧸ Λ) = a.1 → isAlgebraicRepresentative e f z (x a) := fun a z k =>
    representative_of_quotient_eq h (hx' a) (k.trans (rep a).symm)
  have x0 : ∀ a, x a ≠ 0 := fun a => representative_ne_zero h (hx' a)
  have up : ∀ z y, isAlgebraicRepresentative e f z y → ∃ (a : G) (c : RationalAlgebraicClosure), a.1 = z ∧ y = c • x a :=
    fun z y k =>
    (representatives_proportional k (hx ⟨z, (hG z).2 ⟨y, k⟩⟩ z rfl) (x0 _)).elim fun c hc =>
      ⟨_, c, rfl, hc⟩
  choose σ hσ using fun g : absoluteFixingGroup K => exists_aut_extending_closure_aut e g.1
  choose φ hφ using fun g : absoluteFixingGroup K => hK (σ g) fun a ha => by rw [hσ, g.2 a ha]
  have key : ∀ (g : absoluteFixingGroup K) {z w : E} {y}, isAlgebraicRepresentative e f z y → φ g z = w →
      isAlgebraicRepresentative e f w fun i => g.1 (y i) :=
        fun g _ _ _ => representative_conjugate h (hφ g) (hσ g)
  have hKey7 : ∀ (g : absoluteFixingGroup K) (a : G), isAlgebraicRepresentative e f (φ g a.1).out fun i =>
    g.1 (x a i) := fun g a =>
    key g (hx' a) (by rw [rep, QuotientAddGroup.out_eq'])
  have mem : ∀ (g : absoluteFixingGroup K) (a : G), φ g a.1 ∈ G := fun g a =>
    QuotientAddGroup.out_eq' (φ g a.1) ▸ (hG _).2 ⟨_, hKey7 g a⟩
  let _ : DistribMulAction (absoluteFixingGroup K) G :=
    { smul := fun g a => ⟨φ g a.1, mem g a⟩
      one_smul := fun a => Subtype.ext ((QuotientAddGroup.out_eq' _).symm.trans
        ((quotient_eq_of_smul_representatives h (hKey7 1 a) (hx' a) (one_smul _ _).symm).trans
          (rep a)))
      mul_smul := fun g g' a => Subtype.ext ((QuotientAddGroup.out_eq' _).symm.trans
        ((quotient_eq_of_smul_representatives h (hKey7 (g * g') a)
          (key g (hKey7 g' a) (w := (φ g (φ g' a.1)).out)
          (by rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']))
          (one_smul _ _).symm).trans (QuotientAddGroup.out_eq' _)))
      smul_zero := fun g => Subtype.ext (map_zero (φ g))
      smul_add := fun g a b => Subtype.ext (map_add (φ g) a.1 b.1) }
  have transfer_coefficient_sum_vanishing : ∀ p : MvPolynomial ι RationalAlgebraicClosure, (∀ a (c : RationalAlgebraicClosure), eval (c • x a) p = 0) ↔
      ∀ (c : ℂ) z, eval₂ e (c • f z) p = 0 := fun p => by
    refine ⟨fun k => vanishes_on_cone_of_algebraic_points h fun z y r c => ?_, fun k a c =>
      e.injective ?_⟩
    · obtain ⟨a, c', -, rfl⟩ := up z y r
      rw [smul_smul, k]
    · obtain ⟨c', c0, r⟩ := hx' a
      rw [← eval2_embedded_coordinates, map_zero, ← k (e c * c'⁻¹) a.1.out, r, mul_smul,
        inv_smul_smul₀ c0]
      congr 1
      ext i
      simp
  have eq_zero_of_divisible : ∀ {p : MvPolynomial ι RationalAlgebraicClosure} {d}, p.IsHomogeneous d →
    (∀ z, eval₂ e (f z) p = 0) →
      ∀ a (c : RationalAlgebraicClosure), eval (c • x a) p = 0 := fun hp k => (transfer_coefficient_sum_vanishing _).2 fun c z => by
    rw [eval_smul_of_homogeneous12 e hp, k, mul_zero]
  have hOrderAux : GaloisProjectiveImage K x :=
    { nonempty := ⟨0⟩
      ne := x0
      inj := fun a b c k => Subtype.ext ((rep a).symm.trans
        ((quotient_eq_of_smul_representatives h (hx' a) (hx' b) k).trans (rep b)))
      smul := fun g a => representatives_proportional (hKey7 g a) (hx' (g • a)) (x0 _)
      closed := fun y hyPos k => by
        obtain ⟨z, c, hc⟩ := h.exists_smul_of_theta_equations (y := fun i => e (y i))
          (fun n => hyPos (funext fun i => e.injective ((congrFun n i).trans (map_zero e).symm)))
          fun p d hp r => by rw [eval2_embedded_coordinates, k p (eq_zero_of_divisible hp r), map_zero]
        have c0 : c ≠ 0 := by
          rintro rfl
          exact hyPos (funext fun i => e.injective (by simpa using congrFun hc i))
        obtain ⟨a, c', -, r⟩ :=
          up z y (representative_of_smul_eq h (c := c⁻¹) (by rw [hc, inv_smul_smul₀ c0]))
        exact ⟨a, c', r⟩
      exists_torsion_mul_eval_ne_zero := fun p q k => (cone_vanishing_mul_iff_factor h ((transfer_coefficient_sum_vanishing _).1 k)).imp (transfer_coefficient_sum_vanishing _).2 (transfer_coefficient_sum_vanishing _).2 }
  have flip : ∀ (a : G) (z : E), (z : E ⧸ Λ) = a.1 →
      ∃ c : ℂ, c ≠ 0 ∧ (fun i => e (x a i)) = c • f z := fun a z k => by
    obtain ⟨c, c0, r⟩ := hx a z k
    exact ⟨c⁻¹, inv_ne_zero c0, by rw [r, inv_smul_smul₀ c0]⟩
  obtain ⟨A, c, θ, -, t2, hEstimate13⟩ := hOrderAux.exists_abelianVariety fun a₀ => by
    obtain ⟨p, d, p1, p2, hDecomp44⟩ :=
      ((h.laws_of_lattice_preserving_map h (.proj 0 - .proj 1 : (Fin 2 → E) →L[ℂ] E)
      fun z hz => sub_mem (hz 0) (hz 1)).congr
      (x' := fun (a : G × G) (j : Fin 2) i => e (x (![a.1, a.2] j) i))
      (y' := fun a i => e (x (a.1 - a.2) i)) fun a => ⟨![a.1.1.out, a.2.1.out],
        Fin.forall_fin_two.2 ⟨flip _ _ (rep _), flip _ _ (rep _)⟩,
        (hx (a.1 - a.2) (a.1.1.out - a.2.1.out) (by
          rw [QuotientAddGroup.mk_sub, rep, rep]; rfl)).imp fun _ k => k.2⟩) a₀
    simp only [eval2_embedded_coordinates] at p2 hDecomp44
    exact ⟨p, d, p1, fun n => p2 (funext fun k => (congrArg e (congrFun n k)).trans (map_zero e)),
      fun a => (hDecomp44 a).elim fun _ r => exists_algebraic_scalar (x0 _) r⟩
  have unit : ∀ z, ∃ j, IsUnit (f z j) := fun z =>
    (Function.ne_iff.1 (h.ne z)).imp fun _ k => Ne.isUnit k
  choose u hu using fun z =>
    (hEstimate13 ℂ (e.comp (algebraMap K RationalAlgebraicClosure)) (f z) (unit z)).2 fun p d hp k => by
    have := (transfer_coefficient_sum_vanishing (map (algebraMap K RationalAlgebraicClosure) p)).1 (fun a c => by
      rw [MvPolynomial.eval_map, eval_smul_of_homogeneous12 _ hp, k, mul_zero]) 1 z
    rwa [one_smul, eval₂_map] at this
  refine ⟨A, c, exists_additive_uniformization h t2 (fun P Q => ⟨(θ P).1.out, (θ Q).1.out,
    fun j => ?_⟩) hu⟩
  refine (flip _ _ ?_).imp fun _ k => k.2
  fin_cases j
  · exact rep _
  · exact rep _
  · show (((θ P).1.out + (θ Q).1.out : E) : E ⧸ Λ) = (θ (P + Q)).1
    rw [QuotientAddGroup.mk_add, rep, rep, map_add]
    rfl

end ArithBounds.ThetaAlgebraization
