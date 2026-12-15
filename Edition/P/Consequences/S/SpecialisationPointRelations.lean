/- Reading edition
Develops how specialisation interacts with coordinates, homogeneous polynomials,
translation by constant points, field automorphisms and stabilisers, including a subgroup
of compatible pairs and nonvanishing specialisations.
-/

module
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PointRelationConstruction
open MvPolynomial

variable (S : ProductCompatibility) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

private theorem aeval_smul_of_homogeneous {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem aeval_rep_eq_zero_iff_of_homogeneous2 {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L]
    {P : ω.RationalPoint2 L} {x}
    (h : P.Has2 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul h (importedLogForms.RationalPoint2.has_rep P)
  rw [hx, aeval_smul_of_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem aeval_alg_hom_apply {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem eval_eq_aeval_self (x : Fin (S.r + 1) → S.E) (F : MvPolynomial (Fin (S.r + 1)) S.E) :
    eval x F = aeval x F := rfl

private theorem aeval_aeval_eq_aeval_bind {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (z : Fin (S.r + 1) → A) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
    (F : MvPolynomial (Fin (S.r + 1)) S.k) :
    aeval (fun l => aeval z (a l)) F = aeval z (bind₁ a (map (algebraMap S.k S.E) F)) := by
  rw [aeval_bind₁, aeval_map_algebraMap]

theorem stabilizer_eq_of_specialisations_eq {P : S.G.RationalPoint2 K} {H : AddSubgroup (S.G.RationalPoint2 S.E)}
    (h : S.specialisations P = H) :
    S.specialisationStabilizer P = H := by
  ext b
  rw [S.mem_stabilizer_iff2 P b]
  constructor
  · intro hb
    have h0 : (0 : S.G.RationalPoint2 S.E) ∈ S.specialisations P := by rw [h]; exact H.zero_mem
    have h1 := hb 0 h0
    rw [h, zero_add] at h1
    exact h1
  · intro hb p hp
    rw [h] at hp ⊢
    exact H.add_mem hp hb

theorem eval_eq_zero_of_specialises {Z : S.G.RationalPoint2 K₀} {p : S.G.RationalPoint2 S.E} {ζ : Fin (S.r + 1) →
    K₀} {x : Fin (S.r + 1) → S.E}
    {o : Fin (S.r + 1)} (hDataZ : Z.Has2 ζ) (hp : p.Has2 x) (hζ : ζ o = 1) (hx : x o = 1) (h : Z.Specialises2 S.E p)
    {F : MvPolynomial (Fin (S.r + 1)) S.E} (hF : aeval ζ F = 0) : eval x F = 0 := by
  rw [eval_eq_aeval_self]
  exact (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval (E := S.E) hDataZ hp hζ hx).1 h F hF

theorem exists_specialisation_correspondence {Z : S.G.RationalPoint2 K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (hDataZ : Z.Has2 ζ)
    (hζ : ζ o = 1) {p : S.G.RationalPoint2 S.E} {x : Fin (S.r + 1) → S.E} (hp : p.Has2 x) (hx : x o = 1)
    (hZPow : Z.Specialises2 S.E p) : ∃ J : AddSubgroup (S.G.RationalPoint2 K₀ × S.G.RationalPoint2 S.E),
      (∀ (Q : S.G.RationalPoint2 K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
        Q.Has2 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
          ∃ q : S.G.RationalPoint2 S.E, q.Has2 (fun l => eval x (a l)) ∧ (Q, q) ∈ J) ∧
      (∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
        Q.Has2 (fun l => aeval ζ (a l)) ∧ q.Has2 fun l => eval x (a l)) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises2 S.E q := by
  classical
  set ψ := (aeval ζ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K₀).rangeRestrict
  have hψ : Function.Surjective ψ := AlgHom.rangeRestrict_surjective _
  have hSumCoord : ∀ F, ((ψ F : K₀)) = aeval ζ F := fun F => rfl
  have hKer : ∀ F ∈ RingHom.ker ψ, (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) F = 0 := by
    intro F hF
    rw [RingHom.mem_ker] at hF
    have h0 : aeval ζ F = 0 := by rw [← hSumCoord, hF]; rfl
    rw [← eval_eq_aeval_self]
    exact eval_eq_zero_of_specialises S hDataZ hp hζ hx hZPow h0
  let φ := (Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) hKer).comp
    (Ideal.quotientKerAlgEquivOfSurjective hψ).symm.toAlgHom
  have hφ : ∀ F, φ (ψ F) = eval x F := by
    intro F
    have he : (Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F) = Ideal.Quotient.mk _ F := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) hKer
      ((Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F)) = eval x F
    rw [he, Ideal.Quotient.liftₐ_apply]
    rfl
  obtain ⟨J, hIndexJ, -⟩ := S.exists_coupling (K := K₀) (L := S.E) (Subalgebra.val _) Subtype.val_injective φ
  have hb : ∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      Q.Has2 (fun l => aeval ζ (a l)) ∧ q.Has2 fun l => eval x (a l) := by
    intro Q q hQq
    obtain ⟨z, hQz, hqz⟩ := (hIndexJ Q q).1 hQq
    choose a ha using fun l => hψ (z l)
    refine ⟨a, ?_, ?_⟩
    · convert hQz using 2 with l
      rw [← ha l]; rfl
    · convert hqz using 2 with l
      rw [← ha l, hφ]
  refine ⟨J, ?_, hb, ?_⟩
  · intro Q a hQ b hNonneg6 hNonzero
    have heq : ∀ i, aeval (fun l => eval x (a l)) (S.ρ i) = 0 := by
      intro i
      have h0 := importedLogForms.RationalPoint2.Has2.satisfies_equations S.homogeneous hQ i
      rw [aeval_aeval_eq_aeval_bind] at h0
      have h1 := eval_eq_zero_of_specialises S hDataZ hp hζ hx hZPow h0
      rw [eval_eq_aeval_self, ← aeval_aeval_eq_aeval_bind] at h1
      exact h1
    obtain ⟨q, hq⟩ : ∃ q : S.G.RationalPoint2 S.E, q.Has2 fun l => eval x (a l) :=
      importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous heq ⟨b, hNonneg6, hNonzero⟩
    refine ⟨q, hq, (hIndexJ Q q).2 ⟨fun l => ψ (a l), ?_, ?_⟩⟩
    · exact hQ
    · convert hq using 2 with l
      exact hφ (a l)
  · intro Q q hQq
    unfold importedLogForms.RationalPoint2.Specialises2
    intro F e hF h0
    obtain ⟨a, hQ, hq⟩ := hb Q q hQq
    rw [aeval_rep_eq_zero_iff_of_homogeneous2 hQ hF] at h0
    rw [aeval_rep_eq_zero_iff_of_homogeneous2 hq hF]
    have h1 : aeval ζ (bind₁ a F) = 0 := by rw [aeval_bind₁]; exact h0
    have h2 := eval_eq_zero_of_specialises S hDataZ hp hζ hx hZPow h1
    rw [eval_eq_aeval_self, aeval_bind₁] at h2
    exact h2

theorem eq_zero_of_zero_specialises {q : S.G.RationalPoint2 S.E} (h : (0 : S.G.RationalPoint2 K₀).Specialises2 S.E q) : q = 0 := by
  classical
  set e0 := (0 : S.G.RationalPoint2 S.E).1.rep
  have h0 : (0 : S.G.RationalPoint2 K₀).Has2 fun l => algebraMap S.E K₀ (e0 l) := by
    have h1 := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀)
      (importedLogForms.RationalPoint2.has_rep (0 : S.G.RationalPoint2 S.E))
    rw [map_zero] at h1
    exact h1
  obtain ⟨m, hm⟩ : ∃ m, e0 m ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact (0 : S.G.RationalPoint2 S.E).1.rep_nonzero (funext hcon)
  have hrel : ∀ l, e0 m * q.1.rep l = e0 l * q.1.rep m := by
    intro l
    have hF : (C (e0 m) * X l - C (e0 l) * X m : MvPolynomial (Fin (S.r + 1)) S.E).IsHomogeneous 1 :=
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    have h1 : aeval (0 : S.G.RationalPoint2 K₀).1.rep (C (e0 m) * X l - C (e0 l) * X m) = 0 := by
      rw [aeval_rep_eq_zero_iff_of_homogeneous2 h0 hF]
      simp only [map_sub, map_mul, aeval_C, aeval_X]
      ring
    have h2 := h _ 1 hF h1
    simp only [map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at h2
    exact sub_eq_zero.1 h2
  set c := q.1.rep m / e0 m
  have hq : q.1.rep = c • e0 := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hm]
    linear_combination hrel l
  have hc : c ≠ 0 := fun hc0 => q.1.rep_nonzero (by rw [hq, hc0, zero_smul])
  have hq' : q.Has2 (c • e0) := by rw [← hq]; exact importedLogForms.RationalPoint2.has_rep q
  exact importedLogForms.RationalPoint2.Has2.ext hq' ((importedLogForms.RationalPoint2.has_rep (0 : S.G.RationalPoint2 S.E)).smul hc)

theorem exists_homogeneous_coords_of_generated {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)}
    (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤) (hζ : ζ o = 1) (Ψ : S.G.RationalPoint2 K₀) :
    ∃ (d : ℕ) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), (∀ l, (a l).IsHomogeneous d) ∧
      Ψ.Has2 fun l => aeval ζ (a l) := by
  classical
  have key : ∀ y : K₀, ∃ p s : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval ζ s ≠ 0 ∧ y * aeval ζ s = aeval ζ p := by
    intro y
    have hy : y ∈ IntermediateField.adjoin S.E (Set.range ζ) := by rw [hgen]; exact IntermediateField.mem_top
    obtain ⟨u, hu, v, hWitness, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hu hWitness
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨s, rfl⟩ := hWitness
    by_cases hs : aeval ζ s = 0
    · exact ⟨0, 1, by simp, by simp [hs]⟩
    · exact ⟨p, s, hs, div_mul_cancel₀ _ hs⟩
  choose p s hs hps using fun l => key (Ψ.1.rep l)
  let c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => p l * ∏ m ∈ Finset.univ.erase l, s m
  have hu : ∏ m, aeval ζ (s m) ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ => hs m
  have hc : Ψ.Has2 fun l => aeval ζ (c l) := by
    have h1 := (importedLogForms.RationalPoint2.has_rep Ψ).smul hu
    convert h1 using 1
    funext l
    simp only [c, map_mul, map_prod, Pi.smul_apply, smul_eq_mul, ← hps l, mul_assoc]
    rw [← Finset.mul_prod_erase Finset.univ (fun m => aeval ζ (s m)) (Finset.mem_univ l)]
    ring
  set N := Finset.univ.sup fun l => (c l).totalDegree
  have hN : ∀ l, (c l).totalDegree ≤ N := fun l =>
    Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l)
  choose a ha hae using fun l => exists_homogeneous_chart_extension (c l) o N (hN l)
  refine ⟨N, a, ha, ?_⟩
  convert hc using 2 with l
  exact hae l K₀ ζ hζ

theorem exists_specialisation_nonvanishing {Z : S.G.RationalPoint2 K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (hDataZ : Z.Has2 ζ)
    (hζ : ζ o = 1) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (hF : F.IsHomogeneous d) (h : aeval ζ F ≠ 0) :
    ∃ p ∈ S.specialisations Z, ∃ x, p.Has2 x ∧ x o = 1 ∧ eval x F ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hClosed4 : S.zariskiDominated (S.specialisations Z) Z := (S.locus_vanishing_iff_specialises Z Z).2 (by intro q e hq h0; exact h0)
  have hXPoly : (X o * F).IsHomogeneous (1 + d) := (isHomogeneous_X _ o).mul hF
  have hEvalZero : ∀ p ∈ S.specialisations Z, aeval p.1.rep (X o * F) = 0 := by
    intro p hp
    by_cases hpo : p.1.rep o = 0
    · simp [hpo]
    · have hx : p.Has2 ((p.1.rep o)⁻¹ • p.1.rep) := (importedLogForms.RationalPoint2.has_rep p).smul (inv_ne_zero hpo)
      have h1 := hcon p hp _ hx (by simp [hpo])
      rw [aeval_rep_eq_zero_iff_of_homogeneous2 hx hXPoly, map_mul, ← eval_eq_aeval_self S _ F, h1, mul_zero]
  have h1 := hClosed4 (X o * F) _ hXPoly hEvalZero
  rw [aeval_rep_eq_zero_iff_of_homogeneous2 hDataZ hXPoly, map_mul, aeval_X, hζ, one_mul] at h1
  exact h h1

theorem exists_coords_translate_specialises {Z : S.G.RationalPoint2 K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (hDataZ : Z.Has2 ζ)
    (hζ : ζ o = 1) {p : S.G.RationalPoint2 S.E} {x : Fin (S.r + 1) → S.E} (hp : p.Has2 x) (hx : x o = 1)
    (hZPow : Z.Specialises2 S.E p) (c : S.G.RationalPoint2 S.E) : ∃ w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (Z + S.const K₀ c).Has2 (fun l => aeval ζ (w l)) ∧ (p + c).Has2 fun l => eval x (w l) := by
  classical
  set y := (-c : S.G.RationalPoint2 S.E).1.rep
  have hy : (-c : S.G.RationalPoint2 S.E).Has2 y := importedLogForms.RationalPoint2.has_rep _
  obtain ⟨j, l₀, hjl⟩ := S.G.complete S.E p (-c) x y hp hy
  let w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    bind₁ (Sum.elim X fun m => C (y m)) (map (algebraMap S.k S.E) (S.G.law j l))
  have hRealization : ∀ {A : Type} [Field A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
      (z : Fin (S.r + 1) → A) (l : Fin (S.r + 1)),
      aeval z (w l) = aeval (Sum.elim z fun m => algebraMap S.E A (y m)) (S.G.law j l) := by
    intro A _ _ _ _ z l
    have hFun : (fun t => aeval z (Sum.elim X (fun m => C (y m)) t)) = Sum.elim z fun m => algebraMap S.E A (y m) := by
      funext t
      cases t <;> simp
    simp only [w, aeval_bind₁, aeval_map_algebraMap, hFun]
  have hEvalComp5 : ∀ l, eval x (w l) = aeval (Sum.elim x y) (S.G.law j l) := by
    intro l
    (rw [eval_eq_aeval_self, hRealization]) <;> rfl
  have hc' : (S.const K₀ (-c)).Has2 fun m => algebraMap S.E K₀ (y m) :=
    S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) hy
  have hNonzero : aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l₀) ≠ 0 := by
    intro h0
    rw [← hRealization] at h0
    exact hjl (by rw [← hEvalComp5]; exact eval_eq_zero_of_specialises S hDataZ hp hζ hx hZPow h0)
  refine ⟨w, ?_, ?_⟩
  · have h1 : (Z - S.const K₀ (-c)).Has2 fun l =>
        aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l) :=
      S.G.sound K₀ Z (S.const K₀ (-c)) _ _ hDataZ hc' j l₀ hNonzero
    rw [map_neg, sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact hRealization ζ l
  · have h1 : (p - -c).Has2 fun l => aeval (Sum.elim x y) (S.G.law j l) := S.G.sound S.E p (-c) x y hp hy j l₀ hjl
    rw [sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact hEvalComp5 l

theorem map_has_coords_bind {Z Ψ : S.G.RationalPoint2 K₀} {ζ : Fin (S.r + 1) → K₀} (hDataZ : Z.Has2 ζ) (f : K₀ →ₐ[S.E] K₀)
    {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E}
    (hw : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).Has2 fun l => aeval ζ (w l))
    {a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (ha : ∀ l, (a l).IsHomogeneous d)
    (hΨ : Ψ.Has2 fun l => aeval ζ (a l)) :
    (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).Has2 fun l => aeval ζ (bind₁ w (a l)) := by
  have h1 : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).Has2 fun l => f (ζ l) :=
    S.G.map_has_coords S.homogeneous (f.restrictScalars S.k) hDataZ
  obtain ⟨u, hu, hfu⟩ := importedLogForms.RationalPoint2.Has2.exists_finite_approx_smul hw h1
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).Has2 fun l => f (aeval ζ (a l)) :=
    S.G.map_has_coords S.homogeneous (f.restrictScalars S.k) hΨ
  have h3 : ∀ l, f (aeval ζ (a l)) = u ^ d * aeval ζ (bind₁ w (a l)) := by
    intro l
    rw [← aeval_alg_hom_apply f ζ (a l), hfu, aeval_smul_of_homogeneous (ha l), aeval_bind₁]
  have h4 := h2.smul (inv_ne_zero (pow_ne_zero d hu))
  convert h4 using 1
  funext l
  rw [Pi.smul_apply, smul_eq_mul, h3, inv_mul_cancel_left₀ (pow_ne_zero d hu)]

end ArithmeticResults.LogCotangent2.PointRelationConstruction
