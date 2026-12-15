/- Reading edition
Derives bounded specialisation lifting for coordinates augmented by a field generator and
establishes evaluation identities and monotonicity of polynomial, frame and system size
bounds.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
public import P.Consequences.G.GenericFramesAndBaseLocusDimension
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.AssembleEffectiveHeightBounds
open NumberField MvPolynomial ArithmeticCore.V.Vojta GeneratedCotangent2

theorem aeval_specialise6 {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) (u : Fin (r + 1) → R) :
    aeval u (specialise2 θ p) = aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k R θ) u) p := by
  induction p using MvPolynomial.induction_on with
  | C m => simp [specialise2]
  | add p p' hp hp' => simp only [specialise2, map_add] at hp hp' ⊢; rw [hp, hp']
  | mul_X p v hp =>
    simp only [specialise2, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem aeval_int_mem_and_val_aeval2 {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {n : Type} (u : n → K)
    (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial n ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (fun l => z.val (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C m =>
    have hm : ((m : ℤ) : K) ∈ z.A := intCast_mem z.A m
    have e1 : aeval u (C m : MvPolynomial n ℤ) = (m : K) := by simp
    have e2 : aeval (fun l => z.val (u l)) (C m : MvPolynomial n ℤ) = (m : F) := by simp
    rw [e1, e2]
    refine ⟨hm, ?_⟩
    simp only [ArithmeticCore.V.RationalPoint2.val, dif_pos hm]
    have : (⟨(m : K), hm⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    refine ⟨by rw [map_add]; exact z.A.add_mem hp.1 hp'.1, ?_⟩
    rw [map_add, map_add, CodimensionTwoHeightTransfer.mem_and_val_add z hp.1 hp'.1, hp.2, hp'.2]
  | mul_X p l hp =>
    refine ⟨by rw [map_mul, aeval_X]; exact z.A.mul_mem hp.1 (hu l), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, CodimensionTwoHeightTransfer.mem_and_val_mul z hp.1 (hu l), hp.2]

theorem gen_theta_and_coordinates_eq_top {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {r : ℕ} {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) :
    gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) = ⊤ := by
  set S := gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) with hS
  have hThetaMul2 : algebraMap k K θ ∈ S := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
  have hXi9 : ∀ l, ξ l ∈ S := fun l => IntermediateField.subset_adjoin ℚ _ ⟨some l, rfl⟩
  have hk : ∀ c : k, algebraMap k K c ∈ S := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := by rw [hθ]; exact IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hThetaMul2
    | algebraMap x =>
      rw [← IsScalarTower.algebraMap_apply]
      exact S.algebraMap_mem x
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact S.inv_mem hx
  let centralizerSet : IntermediateField k K :=
    { S.toSubfield with algebraMap_mem' := hk }
  have hle : IntermediateField.adjoin k (Set.range ξ) ≤ centralizerSet :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨l, rfl⟩; exact hXi9 l)
  rw [hξ] at hle
  refine eq_top_iff.2 fun x _ => ?_
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField k K))

variable {k : Type} [Field k] {r : ℕ} {Index3 : Type} {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}

theorem exists_point_of_bounded [CharZero k] {G : ℕ → ℕ} (hG6 : BoundedSpecialisationLifting G) {θ : k} (hθ :
    IntermediateField.adjoin ℚ {θ} = ⊤)
    {K : Type} [Field K] [CharZero K] [Algebra k K] {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) {τ : Type} [Fintype τ] (y : τ → K)
    (hy : AlgebraicIndependent ℚ y) (n : ℕ) (hcard : Fintype.card τ ≤ n) (hr : r + 2 ≤ n)
    (hEstimate47 : AlgOfSize2 n y (algebraMap k K θ)) (hNormSqLe : ∀ l, AlgOfSize2 n y (ξ l)) :
    ∃ h : MvPolynomial (Option (Fin (r + 1))) ℤ, Bounded2 (G n) h ∧
      aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) h ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (x : Fin (r + 1) → F),
        (∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0) →
        aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 →
        ∃ hNormLe9 : ArithmeticCore.V.RationalPoint2 K F, HasFiniteFieldModel n y hNormLe9 ∧
            hNormLe9.val (algebraMap k K θ) = algebraMap k F θ ∧
          ∀ l, hNormLe9.val (ξ l) = x l := by
  classical
  let E : IndependentParameterField := ⟨K, τ, y, hy⟩
  let w : Option (Fin (r + 1)) → K := fun v => v.elim (algebraMap k K θ) ξ
  have product_le_saturatedFamily : E.StructuralData n w := by
    refine ⟨hcard, by simp [hr], fun v => ?_⟩
    cases v with
    | none => exact hEstimate47
    | some l => exact hNormSqLe l
  obtain ⟨h, hh, hw0, hPoint4⟩ := hG6 E n (Option (Fin (r + 1))) w product_le_saturatedFamily (gen_theta_and_coordinates_eq_top hθ hξ)
  refine ⟨h, hh, hw0, fun F _ _ x hspec hx => ?_⟩
  have homogeneous_eq_span_variable_pow : Specialises2 w (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) := by
    intro f hf
    rw [← aeval_specialise6] at hf ⊢
    exact hspec _ hf
  obtain ⟨hNormLe9, hD, hWitness⟩ := hPoint4 F _ homogeneous_eq_span_variable_pow hx
  exact ⟨hNormLe9, hD, hWitness none, fun l => hWitness (some l)⟩

section sizes
open MvPolynomial

theorem bounded_mono24 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P 0).1 hg hP

theorem bounded_mul11 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_X {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1 i

theorem alg_of_size_mono2 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (hg : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bounded_mono24 hg hb, he⟩

theorem polynomial_of_size_of_sized {k : Type} [Field k] {r : ℕ} {g : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k}
    (hp : Sized2 g θ p) : PolynomialOfSize g (fun _ : Unit => θ) p := by
  obtain ⟨q, hq, rfl⟩ := hp
  refine ⟨rename (fun v : Option (Fin (r + 1)) => v.elim (Sum.inl ()) Sum.inr) q,
    (polynomial_bound_properties2 _ _ g g q 0).2.2.2.2.2.2.2.2.2.1 hq _, ?_⟩
  rw [aeval_rename]
  unfold specialise2
  exact congrArg (fun f => aeval f q) (funext fun v => by cases v <;> rfl)

theorem polynomial_of_size_mono {γ k : Type} [Field k] {r : ℕ} {g g' : ℕ} {c : γ → k} {p : MvPolynomial (Fin (r + 1)) k}
    (hg : g ≤ g') (hp : PolynomialOfSize g c p) : PolynomialOfSize g' c p := by
  obtain ⟨q, hq, he⟩ := hp
  exact ⟨q, bounded_mono24 hg hq, he⟩

theorem data_and_laws_of_size_mono3 {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GenericFrame o ξ} {g g' : ℕ} {c : γ → k} {U : Finset γ}
    {T : Finset (Fin (r + 1))} (hΦ : Φ.DataAndLawsOfSize g c U T) (hg : g ≤ g') : Φ.DataAndLawsOfSize g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hΦ
  refine ⟨h1, h2.trans hg, fun a b l => ?_, h4, h5, fun j => alg_of_size_mono2 hg (h6 j), fun l =>
    ⟨alg_of_size_mono2 hg (h7 l).1, fun i => alg_of_size_mono2 hg ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, he⟩ := h3 a b l
  exact ⟨q, bounded_mono24 hg hq, he⟩

theorem data_of_size_mono {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} {g g' : ℕ} {θ : k} (h : DataOfSize2 g θ ρ ω)
    (hg : g ≤ g') : DataOfSize2 g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, hSpan5, hRelBound4⟩, h3, h4, h5, h6, h7, hAuxBound⟩ := h
  refine ⟨h1, ⟨μ, hμ, bounded_mono24 hg hSpan5, hRelBound4⟩, h3.trans hg, h4.trans hg, h5.trans hg, h6.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, he⟩ := h7 i
    exact ⟨q, bounded_mono24 hg hq, he⟩
  · obtain ⟨q, hq, he⟩ := hAuxBound a b l
    exact ⟨q, bounded_mono24 hg hq, he⟩

theorem alg_of_size_of_bounded_relation {k K τ : Type} [Field k] [Field K] [Algebra k K] {θ : k} {g : ℕ}
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded2 g μ ∧ aeval (fun _ => θ) μ = 0) (y : τ → K) :
    AlgOfSize2 g y (algebraMap k K θ) := by
  obtain ⟨μ, hμ, hb, he⟩ := hμ
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, ?_, (polynomial_bound_properties2 _ _ g g μ 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact fun h0 => hμ (rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero]))
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap k K θ) y) ∘ fun _ : Unit => (none : Option τ)) =
        fun _ => algebraMap k K θ := rfl
    rw [this]
    have h2 := congrArg (algebraMap k K) he
    rw [map_zero, ← aeval_algebraMap_apply] at h2
    exact h2

theorem mem_and_val_aeval_specialise {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (z : ArithmeticCore.V.RationalPoint2 K F) {θ : k} (hθ : algebraMap k K θ ∈ z.A) (hThetaAux5 :
        z.val (algebraMap k K θ) = algebraMap k F θ)
    {r : ℕ} (u : Fin (r + 1) → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval u (specialise2 θ p) ∈ z.A ∧ z.val (aeval u (specialise2 θ p)) = aeval (fun l => z.val (u l)) (specialise2 θ p) := by
  rw [aeval_specialise6, aeval_specialise6]
  obtain ⟨h1, h2⟩ := aeval_int_mem_and_val_aeval2 z (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) u)
    (fun v => by cases v with | none => exact hθ | some l => exact hu l) p
  refine ⟨h1, ?_⟩
  rw [h2]
  refine congrArg (fun f => aeval f p) (funext fun v => ?_)
  cases v with
  | none => exact hThetaAux5
  | some l => rfl

theorem total_degree_specialise_le2 {k : Type} [Field k] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) : (specialise2 θ p).totalDegree ≤ p.totalDegree := by
  classical
  unfold specialise2
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun i => d i) fun i _ => (totalDegree_pow _ _).trans ?_) (le_totalDegree hd)
  have h1 : (Option.elim i (C θ) X : MvPolynomial (Fin (r + 1)) k).totalDegree ≤ 1 := by
    cases i with
    | none => simp
    | some l => exact (totalDegree_X l).le
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ h1
    _ = d i := mul_one _

end sizes

end ArithmeticResults.LogCotangent2.AssembleEffectiveHeightBounds
