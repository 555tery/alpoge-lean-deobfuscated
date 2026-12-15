/- Reading edition
Uses local differential bases and wedge expansions to construct a divisor for every
nonzero rational top form and establish existence of such forms.
-/

module
public import P.Arithmetic.W.WeilFunctionReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section

namespace ArithmeticCore.Complete2.TopFormDivisorExistence
open AlgebraicGeometry Module ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.Complete2.Variety2

variable {k : Type} [Field k] {V : Variety2 k}

private theorem regular_form_eq_regular_smul_wedge (hWedge4 : WedgeSumCollapse) {x : V.X}
    {z : Fin V.dim → V.K} (hz : ∀ i, IsRegularAt2 x (z i))
    (hgen : ∀ f, IsRegularAt2 x f → ∃ c : Fin V.dim → V.K, (∀ l, IsRegularAt2 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (z l))
    {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hω : IsRegularFormAt2 x ω) :
    ∃ s, IsRegularAt2 x s ∧ ω = s • wedge2 z := by
  obtain ⟨T, c, a, hc, ha, rfl⟩ := hω
  choose y hy using hz
  choose c' hc' using hc
  choose a' ha' using ha
  obtain ⟨s, hs⟩ := hWedge4 k V.K (V.X.presheaf.stalk x) V.dim y (fun b => by
    obtain ⟨e, he, hD⟩ := hgen _ ⟨b, rfl⟩
    choose e' hOneLeE4 using he
    exact ⟨e', by simp only [hOneLeE4, hy]; exact hD⟩) T c' a'
  refine ⟨algebraMap _ V.K s, ⟨s, rfl⟩, ?_⟩
  simp only [hc', ha', hy] at hs
  exact hs

private theorem wedge_ne_zero_and_spans (hK : KaehlerRankEqDim) {z : Fin V.dim → V.K}
    (hz : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (z l)) :
    wedge2 z ≠ 0 ∧ ∀ ω : ⋀[V.K]^V.dim Ω[V.K⁄k], ∃ g : V.K, ω = g • wedge2 z := by
  have hr := hK k V
  have := FiniteDimensional.of_rank_eq_nat hr
  have hcard : Fintype.card (Fin V.dim) = finrank V.K Ω[V.K⁄k] := by
    rw [Fintype.card_fin, finrank_eq_of_rank_eq hr]
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] :=
    Basis.mk hz (hz.span_eq_top_of_card_eq_finrank' hcard).ge
  have hwz : wedge2 z = exteriorPower.ιMulti V.K V.dim b :=
    congrArg _ (funext fun l => (Basis.mk_apply hz _ l).symm)
  let φ := exteriorPower.alternatingMapLinearEquiv b.det
  have hφ : φ (wedge2 z) = 1 := by
    rw [hwz, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self]
  have key : ∀ v, exteriorPower.ιMulti V.K V.dim v = b.det v • wedge2 z := by
    intro v
    have h := b.ext_alternating (f := exteriorPower.ιMulti V.K V.dim (M := Ω[V.K⁄k]))
      (g := (LinearMap.toSpanSingleton V.K _ (wedge2 z)).compAlternatingMap b.det) fun i hi => by
        let σ : Equiv.Perm (Fin V.dim) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
        change exteriorPower.ιMulti V.K V.dim (b ∘ σ) = b.det (b ∘ σ) • wedge2 z
        rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Basis.det_self, hwz]
        simp only [Units.smul_def]
        exact (smul_one_smul V.K _ _).symm
    exact congrArg (fun F => F v) h
  refine ⟨fun h => by simp [h] at hφ, fun ω => ⟨φ ω, ?_⟩⟩
  have auxiliaryBlockCompatibility : (LinearMap.id : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] _) =
      (LinearMap.toSpanSingleton V.K _ (wedge2 z)) ∘ₗ φ := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, φ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact key v
  exact congrArg (fun F => F ω) auxiliaryBlockCompatibility

private theorem exists_common_regular_neighborhood {ι : Type} [Finite ι] {x : V.X} {c : ι → V.K}
    (hc : ∀ i, IsRegularAt2 x (c i)) :
    ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, ∀ i, IsRegularAt2 y (c i) := by
  choose W hxW hW using fun i => exists_open_regular_of_regularAt (hc i)
  exact ⟨⟨⋂ i, (W i : Set V.X), isOpen_iInter_of_finite fun i => (W i).isOpen⟩,
    Set.mem_iInter.2 hxW, fun y hy i => hW i y (Set.mem_iInter.1 hy i)⟩

private theorem exists_affine_open_mem (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem exists_divisor_of_nonzero_form (hCE : AffineCoordinatesExist) (hCB : LocalCoordDifferentialBasis)
    (hK : KaehlerRankEqDim) (hWedge4 : WedgeSumCollapse) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (hω : ω ≠ 0) :
    ∃ D : V.Divisor2, D.IsDivisorOf2 ω := by
  choose U hxU using fun x : V.X => exists_affine_open_mem x
  choose s t ht using fun x => hCE k V (U x) ⟨x, hxU x⟩
  choose I hI hgen using fun x => hCB k V (U x) (s x) (t x) x (ht x) (hxU x)
  have hreg : ∀ x, ∀ y ∈ (U x).1, ∀ j, IsRegularAt2 y (t x j) := fun x y hy j =>
    ((ht x) (t x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  have homogeneous_eq_span_variable_pow := fun x => wedge_ne_zero_and_spans hK (z := t x ∘ I x) (hI x)
  choose g hg using fun x => (homogeneous_eq_span_variable_pow x).2 ω
  have hg0 : ∀ x, g x ≠ 0 := fun x h => hω (by rw [hg x, h, zero_smul])
  have hApproxDist : ∀ x, ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, y ∈ (U x).1 ∧ ∀ f, IsRegularAt2 y f →
      ∃ c : Fin V.dim → V.K, (∀ l, IsRegularAt2 y (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K ((t x ∘ I x) l) := by
    intro x
    choose c hc hD using fun j => hgen x (t x j) (hreg x x (hxU x) j)
    obtain ⟨W, hxW, hW⟩ := exists_common_regular_neighborhood (x := x)
      (c := fun p : Fin (s x) × Fin V.dim => c p.1 p.2) fun p => hc p.1 p.2
    refine ⟨W ⊓ (U x).1, ⟨hxW, hxU x⟩, fun y hy => ⟨hy.2, fun f hf => ?_⟩⟩
    obtain ⟨J, -, hIndexJ⟩ := hCB k V (U x) (s x) (t x) y (ht x) hy.2
    obtain ⟨e, he, hDf⟩ := hIndexJ f hf
    refine ⟨fun l => ∑ m, e m * c (J m) l, fun l => ?_, ?_⟩
    · exact (localRing2 y).sum_mem fun m _ => (localRing2 y).mul_mem (he m) (hW y hy.1 (J m, l))
    · simp only [Function.comp_apply, Finset.sum_smul, mul_smul]
      rw [hDf, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hD (J m), Finset.smul_sum]
  choose W hxW hW using hApproxDist
  have hApprox : ∀ x y, y ∈ W x → ∀ ω', IsRegularFormAt2 y ω' →
      ∃ a, IsRegularAt2 y a ∧ ω' = a • wedge2 (t x ∘ I x) := fun x y hy _ h =>
    regular_form_eq_regular_smul_wedge hWedge4 (fun i => hreg x y (hW x y hy).1 (I x i)) (hW x y hy).2 h
  have hwx : ∀ x y, y ∈ (U x).1 → IsRegularFormAt2 y (wedge2 (t x ∘ I x)) := fun x y hy =>
    ⟨1, fun _ => 1, fun _ => t x ∘ I x, fun _ => (localRing2 y).one_mem,
      fun _ i => hreg x y hy (I x i), by rw [Fin.sum_univ_one, one_smul]⟩
  have hDivBound : ∀ x y, y ∈ W x → IsRegularAt2 y (g x / g y) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := hApprox x y hy _ (hwx y y (hW y y (hxW y)).1)
    have h : g x = g y * a := smul_left_injective V.K (homogeneous_eq_span_variable_pow x).1 (by
      simp only
      rw [← hg x, mul_smul, ← he, ← hg y])
    rw [h, mul_div_cancel_left₀ _ (hg0 y)]
    exact ha
  have hQuotientRegular2 : ∀ x y, y ∈ W x → IsRegularAt2 y (g y / g x) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := hApprox y y (hxW y) _ (hwx x y (hW x y hy).1)
    have h : g y = g x * a := smul_left_injective V.K (homogeneous_eq_span_variable_pow y).1 (by
      simp only
      rw [← hg y, mul_smul, ← he, ← hg x])
    rw [h, mul_div_cancel_left₀ _ (hg0 x)]
    exact ha
  refine ⟨⟨g, fun x => ⟨W x, hxW x, fun y hy => ⟨div_ne_zero (hg0 x) (hg0 y), hDivBound x y hy,
    by rw [inv_div]; exact hQuotientRegular2 x y hy⟩⟩⟩, hω, fun x f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, ha, he⟩ := hApprox x x (hxW x) _ h
    have hfa2 : f * g x = a := smul_left_injective V.K (homogeneous_eq_span_variable_pow x).1 (by
      simp only
      rw [mul_smul, ← hg x, he])
    exact hfa2 ▸ ha
  · refine ⟨1, fun _ => f * g x, fun _ => t x ∘ I x, fun _ => h,
      fun _ i => hreg x x (hxU x) (I x i), ?_⟩
    rw [Fin.sum_univ_one, mul_smul, ← hg x]

end ArithmeticCore.Complete2.TopFormDivisorExistence

namespace ArithmeticCore.Complete2
open AlgebraicGeometry ArithmeticCore.Complete2.TopFormDivisorExistence

theorem top_form_divisor_existence : TopFormDivisorExistence := by
  intro hCE _ hCB hK hWedge4 k _ V
  refine ⟨fun ω hω => exists_divisor_of_nonzero_form hCE hCB hK hWedge4 ω hω, ?_⟩
  obtain ⟨U, hU⟩ := exists_affine_open_mem (genericPoint V.X)
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨_, hU⟩
  obtain ⟨I, hI, -⟩ := hCB k V U s t _ ht hU
  obtain ⟨D, hD⟩ := exists_divisor_of_nonzero_form hCE hCB hK hWedge4 _
    (wedge_ne_zero_and_spans hK (z := t ∘ I) hI).1
  exact ⟨D, _, hD⟩

end ArithmeticCore.Complete2
