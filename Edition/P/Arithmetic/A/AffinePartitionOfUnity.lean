/- Reading edition
Proves an affine open is covered by basic opens refining a given cover with a partition of
unity, and that functions regular on a basic open become regular after multiplying by a
power.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry CategoryTheory ArithmeticCore.V.SchemeSetting2 Variety2

namespace AffinePartitionOfUnity
variable {k : Type} [Field k] {V : Variety2 k}

private theorem germ_isRegularAt {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U)
    (s : Γ(V.X, U)) :
    IsRegularAt2 y (V.X.germToFunctionField U s) :=
  ⟨V.X.presheaf.germ U y hy s, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s⟩

private theorem mem_basicOpen_of_isUnitAt {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U)
    (s : Γ(V.X, U)) (h : IsUnitAt2 y (V.X.germToFunctionField U s)) : y ∈ V.X.basicOpen s := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s] at h
  exact (V.X.mem_basicOpen s y hy).2 (isUnitAt_algebraMap_iff.1 h)

private theorem germToFunctionField_restrict {U U' : V.X.Opens} [Nonempty U] [Nonempty U'] (i : U' ≤ U)
    (s : Γ(V.X, U)) :
    V.X.germToFunctionField U' (V.X.presheaf.map (homOfLE i).op s) = V.X.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ s

private theorem exists_pow_mul_regular {U : V.X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (s : Γ(V.X, U)) [Nonempty (V.X.basicOpen s)] (f : V.K)
    (hf : ∀ y ∈ V.X.basicOpen s, IsRegularAt2 y f) :
    ∃ e : ℕ, ∀ y ∈ U, IsRegularAt2 y (V.X.germToFunctionField U s ^ e * f) := by
  obtain ⟨t, rfl⟩ := (mem_range_germ_to_function_field_iff (hU.basicOpen s) f).2 hf
  have := hU.isLocalization_basicOpen s
  obtain ⟨e, a, ha⟩ := IsLocalization.Away.surj s t
  have h := congrArg (V.X.germToFunctionField (V.X.basicOpen s)) ha
  simp only [map_mul, map_pow, RingHom.algebraMap_toAlgebra] at h
  rw [germToFunctionField_restrict, germToFunctionField_restrict] at h
  refine ⟨e, fun y hy => ?_⟩
  rw [mul_comm, h]
  exact germ_isRegularAt hy a

end AffinePartitionOfUnity

open AffinePartitionOfUnity in
theorem affine_partition_of_unity : AffinePartitionOfUnity := by
  intro k _ V U W ⟨x₀, hx₀⟩ hW
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have hex : ∀ x : U.1, ∃ s : Γ(V.X, U.1), V.X.basicOpen s ≤ W x ∧ (x : V.X) ∈ V.X.basicOpen s :=
    fun x => hU.exists_basicOpen_le (V := W x) ⟨x, hW x⟩ x.2
  choose σ hCover56 hMemBasic2 using hex
  have hSpan : Ideal.span (Set.range σ) = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, hMemBasic2 ⟨y, hy⟩⟩
  obtain ⟨n, c, s, hcs⟩ := Submodule.mem_span_set'.1
    (hSpan ▸ Submodule.mem_top : (1 : Γ(V.X, U.1)) ∈ Ideal.span (Set.range σ))
  choose p hp using fun a => (s a).2
  refine ⟨n, fun a => (p a : V.X), fun a => V.X.germToFunctionField U.1 (σ (p a)),
    fun a => V.X.germToFunctionField U.1 (c a),
    fun a y hy => ⟨germ_isRegularAt hy _, germ_isRegularAt hy _,
      fun hu => hCover56 _ (mem_basicOpen_of_isUnitAt hy _ hu)⟩, ?_, fun a f hf => ?_⟩
  · have h := congrArg (V.X.germToFunctionField U.1) hcs
    simpa [map_sum, hp, smul_eq_mul] using h
  · have : Nonempty (V.X.basicOpen (σ (p a))) := ⟨⟨_, hMemBasic2 (p a)⟩⟩
    exact exists_pow_mul_regular hU _ f fun y hy => hf y (V.X.basicOpen_le _ hy) (hCover56 _ hy)

end ArithmeticCore.Complete2
