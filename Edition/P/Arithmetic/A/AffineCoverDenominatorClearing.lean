/- Reading edition
Constructs a finite refinement of an affine open cover by regular functions generating the
unit ideal whose powers clear denominators.
-/

module
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds.LocalWeilBoundReduction
open AlgebraicGeometry CategoryTheory ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 Variety2

variable {k : Type} [Field k] {V : Variety2 k}

private theorem isRegularAt_germToFunctionField {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U)) :
    IsRegularAt2 y (V.X.germToFunctionField U s) :=
  ⟨V.X.presheaf.germ U y hy s, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s⟩

private theorem mem_basicOpen_of_isUnitAt {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U))
    (h : IsUnitAt2 y (V.X.germToFunctionField U s)) : y ∈ V.X.basicOpen s := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s] at h
  exact (V.X.mem_basicOpen s y hy).2 (isUnitAt_algebraMap_iff.1 h)

private theorem germToFunctionField_restrict {U U' : V.X.Opens} [Nonempty U] [Nonempty U'] (i : U' ≤ U) (s : Γ(V.X, U)) :
    V.X.germToFunctionField U' (V.X.presheaf.map (homOfLE i).op s) = V.X.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ s

private theorem exists_pow_mul_isRegularAt_of_basicOpen {U : V.X.Opens} (hU : IsAffineOpen U) [Nonempty U] (s : Γ(V.X, U))
    [Nonempty (V.X.basicOpen s)] (f : V.K) (hf : ∀ y ∈ V.X.basicOpen s, IsRegularAt2 y f) :
    ∃ e : ℕ, ∀ y ∈ U, IsRegularAt2 y (V.X.germToFunctionField U s ^ e * f) := by
  obtain ⟨t, rfl⟩ := (mem_range_germ_to_function_field_iff (hU.basicOpen s) f).2 hf
  have := hU.isLocalization_basicOpen s
  obtain ⟨e, a, ha⟩ := IsLocalization.Away.surj s t
  have h := congrArg (V.X.germToFunctionField (V.X.basicOpen s)) ha
  simp only [map_mul, map_pow, RingHom.algebraMap_toAlgebra] at h
  rw [germToFunctionField_restrict, germToFunctionField_restrict] at h
  refine ⟨e, fun y hy => ?_⟩
  rw [mul_comm, h]
  exact isRegularAt_germToFunctionField hy a

theorem exists_finite_cover_clearing_powers (U : V.X.affineOpens) (W : V.X → V.X.Opens) (hNonzero : ∃ x, x ∈ U.1)
    (hW : ∀ x ∈ U.1, x ∈ W x) : ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K), (∀ a, x a ∈ U.1) ∧
      (∀ a, ∀ y ∈ U.1, IsRegularAt2 y (g a) ∧ IsRegularAt2 y (c a) ∧ (IsUnitAt2 y (g a) → y ∈ W (x a))) ∧
      ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → IsRegularAt2 y f) →
        ∃ e : ℕ, ∀ y ∈ U.1, IsRegularAt2 y (g a ^ e * f) := by
  obtain ⟨x₀, hx₀⟩ := hNonzero
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have hex : ∀ x : U.1, ∃ s : Γ(V.X, U.1), V.X.basicOpen s ≤ W x ∧ (x : V.X) ∈ V.X.basicOpen s :=
    fun x => hU.exists_basicOpen_le (V := W x) ⟨x, hW x x.2⟩ x.2
  choose σ hCover56 hMemBasic2 using hex
  have hSpan : Ideal.span (Set.range σ) = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, hMemBasic2 ⟨y, hy⟩⟩
  obtain ⟨n, c, s, hcs⟩ := Submodule.mem_span_set'.1
    (hSpan ▸ Submodule.mem_top : (1 : Γ(V.X, U.1)) ∈ Ideal.span (Set.range σ))
  choose p hp using fun a => (s a).2
  refine ⟨n, fun a => (p a : V.X), fun a => V.X.germToFunctionField U.1 (σ (p a)),
    fun a => V.X.germToFunctionField U.1 (c a), fun a => (p a).2,
    fun a y hy => ⟨isRegularAt_germToFunctionField hy _, isRegularAt_germToFunctionField hy _,
      fun hu => hCover56 _ (mem_basicOpen_of_isUnitAt hy _ hu)⟩, ?_, fun a f hf => ?_⟩
  · have h := congrArg (V.X.germToFunctionField U.1) hcs
    simpa [map_sum, hp, smul_eq_mul] using h
  · have : Nonempty (V.X.basicOpen (σ (p a))) := ⟨⟨_, hMemBasic2 (p a)⟩⟩
    exact exists_pow_mul_isRegularAt_of_basicOpen hU _ f fun y hy => hf y (V.X.basicOpen_le _ hy) (hCover56 _ hy)

theorem exists_open_isRegularAt_of_finite {ι : Type} [Finite ι] {x : V.X} (f : ι → V.K)
    (hf : ∀ i, IsRegularAt2 x (f i)) : ∃ O : V.X.Opens, x ∈ O ∧ ∀ y ∈ O, ∀ i, IsRegularAt2 y (f i) := by
  choose O hXIntegral hO using fun i => exists_open_regular_of_regularAt (hf i)
  refine ⟨⟨⋂ i, (O i : Set V.X), isOpen_iInter_of_finite fun i => (O i).2⟩, Set.mem_iInter.2 hXIntegral,
    fun y hy i => hO i y (Set.mem_iInter.1 hy i)⟩

end ArithmeticCore.Complete2.IdealSheafHeightBounds.LocalWeilBoundReduction
