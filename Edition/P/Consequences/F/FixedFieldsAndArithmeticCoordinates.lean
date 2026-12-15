/- Reading edition
Proves a fixed-field criterion, describes the arithmetic action on coordinates, and
establishes finite-place integrality when every boundary index set is empty.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction

theorem mem_of_fixed_by_aut_over_intermediate {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [IsAlgClosure F E]
    (L : IntermediateField F E) {a : E} (h : ∀ τ : E ≃ₐ[F] E, (∀ t ∈ L, τ t = t) → τ a = a) : a ∈ L := by
  have : IsGalois F E := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  exact fun τ hτ => h τ ((IntermediateField.mem_fixingSubgroup_iff L τ).mp hτ)

theorem arithmetic_action_has_coords (S : ProductCompatibility) (τ : S.E ≃ₐ[S.k] S.E) {p : S.G.RationalPoint2 S.E}
    {x : Fin (S.r + 1) → S.E} (h : p.Has2 x) :
    (S.act2 τ p).Has2 fun l => τ (x l) := by
  exact S.G.map_has_coords S.homogeneous (τ : S.E →ₐ[S.k] S.E) h

theorem integral_at_finite_place_of_empty {r : ℕ} {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (hΛ : ∀ b, Λ b = ∅) {F : Type}
    [Field F] [NumberField F] (w : NumberField.FinitePlace F) {x : Fin (r + 1) → F} {o : Fin (r + 1)} (ho : x o = 1) :
    IntegralAtFinitePlace Λ w x := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => w (x l)) Finset.univ_nonempty
  refine ⟨m, hΛ m, fun h0 => ?_, fun l => hm l (Finset.mem_univ l)⟩
  have h1 := hm o (Finset.mem_univ o)
  rw [ho, h0, map_one, map_zero] at h1
  exact absurd h1 (by norm_num)

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
