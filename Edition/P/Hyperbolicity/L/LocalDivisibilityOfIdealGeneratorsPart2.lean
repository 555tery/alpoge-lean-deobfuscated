/- Reading edition
Shows that near each point above an affine chart, one pulled back ideal generator is a
nonzero divisor dividing every other generator.
-/

import P.Hyperbolicity.A.AffineChartIdealPullbacks
import P.Hyperbolicity.C.ControlledSpanChartTransportPart2

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ArithmeticCore.Hyperbolic2.ControlledModelTransport

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

def IsRegularDividingGenerator (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] {n : ℕ} (am : Fin n → A) (l : Fin n) (W : X'.Opens)
    (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) : Prop :=
  (chartPullbackToSections π ι W hW).hom (am l) ∈ nonZeroDivisors Γ(X', W) ∧
    ∀ m, (chartPullbackToSections π ι W hW).hom (am l) ∣ (chartPullbackToSections π ι W hW).hom (am m)

theorem regular_dividing_generator_basicOpen {π : X' ⟶ X} {J : X.IdealSheafData} {A : Type} [CommRing A]
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ} {am : Fin n → A}
    (hIndexJ : affineChartIdeal J ι = Ideal.span (Set.range am)) (W₀ : X'.affineOpens)
    (hWLe16 : W₀.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) (f : Γ(X', W₀)) (hf : f ∈ nonZeroDivisors Γ(X', W₀))
    (hIdealSpan3 : (J.comap π).ideal W₀ = Ideal.span {f}) (l : Fin n) (v : Γ(X', W₀))
    (hWitness : (chartPullbackToSections π ι W₀.1 hWLe16).hom (am l) = v * f) :
    IsRegularDividingGenerator π ι am l (X'.basicOpen v) ((X'.basicOpen_le v).trans hWLe16) := by
  set chartHom2 := chartPullbackToSections π ι W₀.1 hWLe16 with hθ₀
  have hres := chart_hom_restrict π ι (X'.basicOpen_le v) hWLe16
  set res := X'.presheaf.map (homOfLE (X'.basicOpen_le v)).op with hResDef
  have hθ : ∀ a : A, (chartPullbackToSections π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans hWLe16)).hom a =
      res.hom (chartHom2.hom a) := by
    intro a
    rw [hres]
    rfl
  have hu : IsUnit (res.hom v) := X'.toRingedSpace.isUnit_res_basicOpen v
  have hResult3 : res.hom f ∈ nonZeroDivisors Γ(X', X'.basicOpen v) := by
    have := W₀.2.isLocalization_basicOpen v
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers v) Γ(X', X'.basicOpen v) hf
  have hDivisibleByF : ∀ m, ∃ s : Γ(X', W₀), chartHom2.hom (am m) = s * f := by
    intro m
    have hmem : chartHom2.hom (am m) ∈ (J.comap π).ideal W₀ := by
      rw [comap_ideal_eq_map_chart_hom J π ι W₀ hWLe16, hIndexJ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
    rw [hIdealSpan3, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  have hl : (chartPullbackToSections π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans hWLe16)).hom (am l) =
      res.hom v * res.hom f := by
    rw [hθ, hWitness, map_mul]
  refine ⟨?_, fun m => ?_⟩
  · rw [hl]
    exact mul_mem hu.mem_nonZeroDivisors hResult3
  · rw [hl, hu.mul_left_dvd]
    obtain ⟨s, hs⟩ := hDivisibleByF m
    rw [hθ, hs, map_mul]
    exact dvd_mul_left _ _

theorem exists_regular_dividing_generator {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry.isBlowup π J)
    {A : Type} [CommRing A] {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ}
    {am : Fin n → A} (hIndexJ : affineChartIdeal J ι = Ideal.span (Set.range am)) {x' : X'}
    (hx : x' ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    ∃ (l : Fin n) (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      x' ∈ W ∧ IsRegularDividingGenerator π ι am l W hW ∧ am l ≠ 0 := by
  obtain ⟨W₀, f, hW0Affine, hWLe16, hf, hIdealSpan3⟩ := exists_principal_affine_inside hπ.1 hx
  set chartHom2 := chartPullbackToSections π ι W₀.1 hWLe16 with hθ₀
  have hMemIdeal : ∀ m, chartHom2.hom (am m) ∈ (J.comap π).ideal W₀ := by
    intro m
    rw [comap_ideal_eq_map_chart_hom J π ι W₀ hWLe16, hIndexJ]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
  have hDivisibleByF : ∀ m, ∃ s : Γ(X', W₀), chartHom2.hom (am m) = s * f := by
    intro m
    have hmem := hMemIdeal m
    rw [hIdealSpan3, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  choose s hs using hDivisibleByF
  have hfI : f ∈ (J.comap π).ideal W₀ := by
    rw [hIdealSpan3]
    exact Ideal.mem_span_singleton_self f
  rw [comap_ideal_eq_map_chart_hom J π ι W₀ hWLe16, hIndexJ, Ideal.map_span, ← Set.range_comp,
    Ideal.mem_span_range_iff_exists_fun] at hfI
  obtain ⟨r, hr⟩ := hfI
  have hsum : (∑ m, r m * s m) * f = 1 * f := by
    rw [one_mul, Finset.sum_mul]
    conv_rhs => rw [← hr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Function.comp_apply, mul_assoc]
    exact congrArg (r m * ·) (hs m).symm
  have hBase4 : ∑ m, r m * s m = 1 :=
    (mem_nonZeroDivisors_iff_right.mp hf) _ (by rw [sub_mul, hsum, sub_self]) |> sub_eq_zero.mp
  have hSpan : Ideal.span (Set.range s) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hBase4]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
  have hcov := iSup_basicOpen_of_span_eq_top W₀.1 (Set.range s) hSpan
  rw [← hcov] at hW0Affine
  simp only [TopologicalSpace.Opens.mem_iSup, Set.mem_range] at hW0Affine
  obtain ⟨_, ⟨l, rfl⟩, hxl⟩ := hW0Affine
  have hN := regular_dividing_generator_basicOpen hIndexJ W₀ hWLe16 f hf hIdealSpan3 l (s l) (hs l)
  refine ⟨l, X'.basicOpen (s l), W₀.2.basicOpen (s l), _, hxl, hN, fun h0 => ?_⟩
  have hAtZero := hN.1
  rw [h0, map_zero] at hAtZero
  have hsub : Subsingleton Γ(X', X'.basicOpen (s l)) := by
    refine ⟨fun a b => ?_⟩
    have ha := (mem_nonZeroDivisors_iff_right.mp hAtZero) a (mul_zero a)
    have hb := (mem_nonZeroDivisors_iff_right.mp hAtZero) b (mul_zero b)
    rw [ha, hb]
  have hAux2 : (1 : Γ(X', X'.basicOpen (s l))) = 0 := Subsingleton.elim _ _
  have := congrArg (X'.presheaf.germ (X'.basicOpen (s l)) x' hxl).hom hAux2
  rw [map_one, map_zero] at this
  exact one_ne_zero this

end ArithmeticCore.Hyperbolic2.ControlledModelTransport
