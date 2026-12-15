/- Reading edition
Proves that expanded homogeneous equations preserve nonzero solutions, transfers tangent
conditions, and transports the group law while preserving point representatives.
-/

module
public import P.Consequences.C.ChangingEquationsForLogarithmicForms
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.TensorProduct.Nontrivial

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.NormalizedFormTransfer
open MvPolynomial ArithmeticCore.Specialization16 TensorProduct

variable (S : ProductCompatibility) {m : ℕ} {ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}

private theorem aeval_smul_of_homogeneous {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem exists_ne_zero_coord {r : ℕ} {L : Type} [Field L] {x : Fin (r + 1) → L} (hx : x ≠ 0) :
    ∃ o, x o ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (funext h)

private theorem interior_of_empty_boundary {r : ℕ} {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (hΛ : ∀ b, Λ b = ∅) {L : Type}
    [Field L] {x : Fin (r + 1) → L} (hx : x ≠ 0) : Interior2 Λ x := by
  obtain ⟨o, ho⟩ := exists_ne_zero_coord hx
  exact ⟨o, hΛ o, ho⟩

private theorem aeval_zero_of_vanishing_over_closure {τ κ : Type} [Finite τ] {σ : κ → MvPolynomial τ S.k}
    {q : MvPolynomial τ S.k} (hq : ∀ y : τ → S.E, (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {L : Type} [Field L] [Algebra S.k L] {x : τ → L} (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : Nontrivial (L ⊗[S.k] S.E) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain S.k L S.E
    (algebraMap S.k L).injective (algebraMap S.k S.E).injective
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (L ⊗[S.k] S.E)
  letI : Field (L ⊗[S.k] S.E ⧸ M) := Ideal.Quotient.field M
  let φ : L →ₐ[S.k] L ⊗[S.k] S.E ⧸ M := (Ideal.Quotient.mkₐ S.k M).comp Algebra.TensorProduct.includeLeft
  let ψ : S.E →ₐ[S.k] L ⊗[S.k] S.E ⧸ M := (Ideal.Quotient.mkₐ S.k M).comp Algebra.TensorProduct.includeRight
  letI : Algebra S.E (L ⊗[S.k] S.E ⧸ M) := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E (L ⊗[S.k] S.E ⧸ M) :=
    IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  have hφ : ∀ p : MvPolynomial τ S.k, aeval (fun t => φ (x t)) p = φ (aeval x p) := fun p => by
    rw [← AlgHom.comp_apply, comp_aeval]
  let I : Ideal (MvPolynomial τ S.E) := Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : map (algebraMap S.k S.E) q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    rw [aeval_map_algebraMap]
    exact hq y fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have hKernelEq : I ≤ RingHom.ker (aeval (fun t => φ (x t)) : MvPolynomial τ S.E →ₐ[S.E] L ⊗[S.k] S.E ⧸ M) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap, hφ, hx i, map_zero]
  have h := hKernelEq hN
  rw [RingHom.mem_ker, map_pow, aeval_map_algebraMap, hφ] at h
  exact (map_eq_zero_iff φ φ.toRingHom.injective).1 (pow_eq_zero_iff'.mp h).1

private theorem vanishes_on_nonzero_solutions (hΛ : ∀ b, S.ω.Λ b = ∅) {f : MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ}
    (hf : f.IsHomogeneous e) (h : ∀ P : S.G.RationalPoint2 S.E, aeval P.1.rep f = 0) {y : Fin (S.r + 1) → S.E}
    (hy0 : y ≠ 0) (hy : ∀ i, aeval y (S.ρ i) = 0) : aeval y f = 0 := by
  obtain ⟨P, hP⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hy (interior_of_empty_boundary hΛ hy0)
  obtain ⟨u, hu, hrep⟩ := hP.exists_finite_approx_smul (importedLogForms.RationalPoint2.has_rep P)
  have := h P
  rw [hrep, aeval_smul_of_homogeneous hf, mul_eq_zero] at this
  exact this.resolve_left (pow_ne_zero _ hu)

theorem solutions_iff_of_expansion (hΛ : ∀ b, S.ω.Λ b = ∅) (hHomog24 : Homogeneous2 ρ₁) (hVanishing20 : S.DefinesVanishingIdeal ρ₁) {L : Type} [Field L]
    [Algebra S.k L] {x : Fin (S.r + 1) → L} (hx : x ≠ 0) :
    (∀ i, aeval x (S.ρ i) = 0) ↔ ∀ i, aeval x (ρ₁ i) = 0 := by
  obtain ⟨o, ho⟩ := exists_ne_zero_coord hx
  constructor
  · intro hρ i
    obtain ⟨e, he⟩ := hHomog24 i
    have hPeriod : ∀ P : S.G.RationalPoint2 S.E, aeval P.1.rep (ρ₁ i) = 0 :=
      (hVanishing20 (ρ₁ i) e he).2 fun j => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨i, rfl⟩⟩
    have h := aeval_zero_of_vanishing_over_closure S (σ := S.ρ) (q := X o * ρ₁ i) (fun y hy => by
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [map_mul, vanishes_on_nonzero_solutions S hΛ he hPeriod hy0 hy, mul_zero]) hρ
    rw [map_mul, aeval_X, mul_eq_zero] at h
    exact h.resolve_left ho
  · intro hRhoBound2 i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (hVanishing20 (S.ρ i) e he).1 (fun P => P.2.1 i) o
    have hKernelEq : Ideal.span (Set.range ρ₁) ≤
        RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.k →ₐ[S.k] L) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      exact hRhoBound2 j
    have h := RingHom.mem_ker.1 (hKernelEq hN)
    rw [map_mul, map_pow, aeval_X, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ ho)

private def directionalDerivative {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) : L :=
  ∑ l, y l * aeval x (pderiv l p)

private theorem directional_derivative_sum {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial (Fin (S.r + 1)) S.k) :
    directionalDerivative S x y (∑ j ∈ s, f j) = ∑ j ∈ s, directionalDerivative S x y (f j) := by
  simp only [directionalDerivative, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem directional_derivative_mul {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L)
    (p q : MvPolynomial (Fin (S.r + 1)) S.k) :
    directionalDerivative S x y (p * q) = directionalDerivative S x y p * aeval x q + aeval x p * directionalDerivative S x y q := by
  simp only [directionalDerivative, pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

theorem tangent_of_expansion (hVanishing20 : S.DefinesVanishingIdeal ρ₁) {L : Type} [Field L] [Algebra S.k L] {x y : Fin (S.r + 1) → L}
    (h : IsTangentData ρ₁ x y) : IsTangentData S.ρ x y := by
  obtain ⟨hx0, hx⟩ := h
  obtain ⟨o, ho⟩ := exists_ne_zero_coord hx0
  refine ⟨hx0, fun i => ?_⟩
  obtain ⟨e, he⟩ := S.homogeneous i
  obtain ⟨N, hN⟩ := (hVanishing20 (S.ρ i) e he).1 (fun P => P.2.1 i) o
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hN
  have h0 : aeval x (X o ^ N * S.ρ i) = 0 := by
    rw [← hc, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, (hx j).1, mul_zero]
  rw [map_mul, map_pow, aeval_X, mul_eq_zero] at h0
  have hRhoPos := h0.resolve_left (pow_ne_zero _ ho)
  refine ⟨hRhoPos, ?_⟩
  have h1 : directionalDerivative S x y (X o ^ N * S.ρ i) = 0 := by
    rw [← hc, directional_derivative_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hd : directionalDerivative S x y (ρ₁ j) = 0 := (hx j).2
    rw [directional_derivative_mul, (hx j).1, hd, mul_zero, mul_zero, add_zero]
  rw [directional_derivative_mul, hRhoPos, mul_zero, zero_add, map_pow, aeval_X, mul_eq_zero] at h1
  exact h1.resolve_left (pow_ne_zero _ ho)

private theorem pair_vanishing_of_closure {κ : Type} (σ : κ → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hF : ∀ u v : Fin (S.r + 1) → S.E, u ≠ 0 → v ≠ 0 → (∀ i, aeval u (S.ρ i) = 0) → (∀ i, aeval v (S.ρ i) = 0) →
      (∀ t, aeval (Sum.elim u v) (σ t) = 0) → aeval (Sum.elim u v) F = 0)
    {L : Type} [Field L] [Algebra S.k L] {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ i, aeval x (S.ρ i) = 0) (hy : ∀ i, aeval y (S.ρ i) = 0) (hσ : ∀ t, aeval (Sum.elim x y) (σ t) = 0) :
    aeval (Sum.elim x y) F = 0 := by
  obtain ⟨a, ha⟩ := exists_ne_zero_coord hx0
  obtain ⟨b, hb⟩ := exists_ne_zero_coord hy0
  let T : (S.ι ⊕ S.ι) ⊕ κ → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    Sum.elim (Sum.elim (fun i => rename Sum.inl (S.ρ i)) fun i => rename Sum.inr (S.ρ i)) σ
  have h := aeval_zero_of_vanishing_over_closure S (σ := T) (q := X (Sum.inl a) * X (Sum.inr b) * F) (x := Sum.elim x y)
    (fun z hz => by
      obtain ⟨u, v, rfl⟩ : ∃ u v, z = Sum.elim u v :=
        ⟨z ∘ Sum.inl, z ∘ Sum.inr, (Sum.elim_comp_inl_inr z).symm⟩
      have hu : ∀ i, aeval u (S.ρ i) = 0 := fun i => by
        simpa [T, aeval_rename] using hz (Sum.inl (Sum.inl i))
      have hWitness : ∀ i, aeval v (S.ρ i) = 0 := fun i => by
        simpa [T, aeval_rename] using hz (Sum.inl (Sum.inr i))
      have hs : ∀ t, aeval (Sum.elim u v) (σ t) = 0 := fun t => by simpa [T] using hz (Sum.inr t)
      by_cases hu0 : u = 0
      · simp [hu0]
      by_cases hEvalNe48 : v = 0
      · simp [hEvalNe48]
      rw [map_mul, hF u v hu0 hEvalNe48 hu hWitness hs, mul_zero])
    (by
      rintro ((i | i) | t)
      · simpa [T, aeval_rename] using hx i
      · simpa [T, aeval_rename] using hy i
      · simpa [T] using hσ t)
  rw [map_mul, map_mul, aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero ha hb)

private theorem projective_eq_of_cross_mul {r : ℕ} {L : Type} [Field L] {v w : Fin (r + 1) → L} (hWitness : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ a b, v a * w b = v b * w a) : Projectivization.mk L v hWitness = Projectivization.mk L w hw := by
  obtain ⟨l, hl⟩ := exists_ne_zero_coord hw
  refine (Projectivization.mk_eq_mk_iff' L v w hWitness hw).2 ⟨v l / w l, funext fun c => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, h l c, mul_div_assoc, div_self hl, mul_one]

private def pointsEquivOfExpansion (hΛ : ∀ b, S.ω.Λ b = ∅) (hHomog24 : Homogeneous2 ρ₁) (hVanishing20 : S.DefinesVanishingIdeal ρ₁) (ω₁ : importedLogForms ρ₁)
    (hNoLambda : ∀ b, ω₁.Λ b = ∅) (L : Type) [Field L] [Algebra S.k L] : S.ω.RationalPoint2 L ≃ ω₁.RationalPoint2 L where
  toFun P := ⟨P.1, (solutions_iff_of_expansion S hΛ hHomog24 hVanishing20 P.1.rep_nonzero).1 P.2.1, interior_of_empty_boundary hNoLambda P.1.rep_nonzero⟩
  invFun P := ⟨P.1, (solutions_iff_of_expansion S hΛ hHomog24 hVanishing20 P.1.rep_nonzero).2 P.2.1, interior_of_empty_boundary hΛ P.1.rep_nonzero⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exists_group_law_of_expansion (hΛ : ∀ b, S.ω.Λ b = ∅) (hHomog24 : Homogeneous2 ρ₁) (hVanishing20 : S.DefinesVanishingIdeal ρ₁) {n : ℕ}
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (hLawSpec2 : ∀ (P Q : S.G.RationalPoint2 S.E) x y, P.Has2 x → Q.Has2 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).Has2 fun l => aeval (Sum.elim x y) (law j l))
    (ω₁ : importedLogForms ρ₁) (hNoLambda : ∀ b, ω₁.Λ b = ∅) (κ : Fin ω₁.g → Fin S.ω.g → S.k)
    (hκ : ∀ (L : Type) [Field L] [Algebra S.k L] (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → L), ω₁.InChart2 o x →
      ∀ a (D : Derivation S.k L L), ω₁.value2 a o x D = ∑ a', algebraMap S.k L (κ a a') * S.ω.value2 a' o x D) :
    ∃ (G₁ : ω₁.importedGroupLaw) (e : S.G.RationalPoint2 S.E ≃+ G₁.RationalPoint2 S.E),
      (∀ p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k → Prop, (∀ j l, p (law j l)) → ∀ j l, p (G₁.law j l)) ∧
      ∀ P x, (e P).Has2 x ↔ P.Has2 x := by
  let normalize_permutation_endpoints := pointsEquivOfExpansion S hΛ hHomog24 hVanishing20 ω₁ hNoLambda
  have hZeroTerm : ∀ {L : Type} [Field L] [Algebra S.k L] {x : Fin (S.r + 1) → L}, x ≠ 0 →
      (∀ i, aeval x (ρ₁ i) = 0) → ∀ i, aeval x (S.ρ i) = 0 := fun hx h => (solutions_iff_of_expansion S hΛ hHomog24 hVanishing20 hx).2 h
  have hScale4 : ∀ {u : Fin (S.r + 1) → S.E}, u ≠ 0 → (∀ i, aeval u (S.ρ i) = 0) → ∃ P : S.G.RationalPoint2 S.E, P.Has2 u :=
    fun hu0 hu => importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous hu (interior_of_empty_boundary hΛ hu0)
  have hDet3 : ∀ {L : Type} [Field L] [Algebra S.k L] (P Q : S.G.RationalPoint2 L) (x y : Fin (S.r + 1) → L), P.Has2 x →
      Q.Has2 y → ∀ j j' a b, aeval (Sum.elim x y) (law j a * S.G.law j' b - law j b * S.G.law j' a) = 0 := by
    intro L _ _ P Q x y hx hy j j' a b
    refine pair_vanishing_of_closure S (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) ?_
      hx.ne_zero_of_ne_zero hy.ne_zero_of_ne_zero (hx.satisfies_equations S.homogeneous) (hy.satisfies_equations S.homogeneous) (fun t => t.elim)
    intro u v hu0 hEvalNe48 hu hWitness _
    obtain ⟨P', hP'⟩ := hScale4 hu0 hu
    obtain ⟨Q', hQ'⟩ := hScale4 hEvalNe48 hWitness
    simp only [map_sub, map_mul]
    by_cases hV : ∀ l, aeval (Sum.elim u v) (law j l) = 0
    · rw [hV a, hV b]; ring
    by_cases hW : ∀ l, aeval (Sum.elim u v) (S.G.law j' l) = 0
    · rw [hW a, hW b]; ring
    push Not at hV hW
    obtain ⟨l, hl⟩ := hV
    obtain ⟨l', hl'⟩ := hW
    have h1 := (hLawSpec2 P' Q' u v hP' hQ').2 j l hl
    have h2 := S.G.sound S.E P' Q' u v hP' hQ' j' l' hl'
    obtain ⟨c, -, hc⟩ := h1.exists_finite_approx_smul h2
    have hca := congrFun hc a
    have hcb := congrFun hc b
    simp only [Pi.smul_apply, smul_eq_mul] at hca hcb
    rw [hca, hcb]
    ring
  let grp : ∀ (L : Type) [Field L] [Algebra S.k L], AddCommGroup (ω₁.RationalPoint2 L) := fun L _ _ =>
    @Equiv.addCommGroup _ _ (normalize_permutation_endpoints L).symm (S.G.group L)
  refine ⟨{ group := grp, n := n, law := law, complete := ?_, sound := ?_, invariant := ?_ },
    { toEquiv := normalize_permutation_endpoints S.E, map_add' := fun _ _ => rfl }, fun p hp j l => hp j l, fun _ _ => Iff.rfl⟩
  · intro L _ _ P Q x y hx hy
    by_contra hNonzero
    push Not at hNonzero
    have h := pair_vanishing_of_closure S (fun pair10 : Fin n × Fin (S.r + 1) => law pair10.1 pair10.2) (F := 1)
      (fun u v hu0 hEvalNe48 hu hWitness hs => by
        obtain ⟨P', hP'⟩ := hScale4 hu0 hu
        obtain ⟨Q', hQ'⟩ := hScale4 hEvalNe48 hWitness
        obtain ⟨j, l, hjl⟩ := (hLawSpec2 P' Q' u v hP' hQ').1
        exact absurd (hs (j, l)) hjl)
      hx.ne_zero_of_ne_zero hy.ne_zero_of_ne_zero (hZeroTerm hx.ne_zero_of_ne_zero (hx.satisfies_equations hHomog24)) (hZeroTerm hy.ne_zero_of_ne_zero (hy.satisfies_equations hHomog24))
      fun pair10 => hNonzero pair10.1 pair10.2
    simp at h
  · intro L _ _ P Q x y hx hy j l hjl
    have hx' : ((normalize_permutation_endpoints L).symm P).Has2 x := hx
    have hy' : ((normalize_permutation_endpoints L).symm Q).Has2 y := hy
    obtain ⟨j', l', hJBound4⟩ := S.G.complete L ((normalize_permutation_endpoints L).symm P) ((normalize_permutation_endpoints L).symm Q) x y hx' hy'
    have hW := S.G.sound L ((normalize_permutation_endpoints L).symm P) ((normalize_permutation_endpoints L).symm Q) x y hx' hy' j' l' hJBound4
    have hEvalNe48 : (fun l => aeval (Sum.elim x y) (law j l)) ≠ 0 := fun h0 => hjl (congrFun h0 l)
    refine ⟨hEvalNe48, (projective_eq_of_cross_mul hEvalNe48 hW.ne_zero_of_ne_zero fun a b => ?_).trans hW.2⟩
    have := hDet3 _ _ x y hx' hy' j j' a b
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  · intro L _ _ P Q x y z o o' oDoublePrime hx hy hz hxBound6 hyBound hOrderAux7 a D
    have hBounds2 : ∀ {o} {w : Fin (S.r + 1) → L}, ω₁.InChart2 o w → S.ω.InChart2 o w := fun {o w} h =>
      ⟨hΛ o, h.2.1, hZeroTerm (fun h0 => zero_ne_one ((congrFun h0 o).symm.trans h.2.1)) h.2.2⟩
    have hx' : ((normalize_permutation_endpoints L).symm P).Has2 x := hx
    have hy' : ((normalize_permutation_endpoints L).symm Q).Has2 y := hy
    have hz' : ((S.G.group L).sub ((normalize_permutation_endpoints L).symm P) ((normalize_permutation_endpoints L).symm Q)).Has2 z := hz
    rw [hκ L oDoublePrime z hOrderAux7, hκ L o x hxBound6, hκ L o' y hyBound, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← mul_sub, S.G.invariant L _ _ x y z o o' oDoublePrime hx' hy' hz' (hBounds2 hxBound6) (hBounds2 hyBound) (hBounds2 hOrderAux7) a' D]

end ArithmeticResults.LogCotangent2.NormalizedFormTransfer
