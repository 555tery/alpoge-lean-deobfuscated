/- Reading edition
Constructs frames from generators of the residue field and proves existence of a power
frame when the reduced parameter is separating.
-/

module
public import P.Arithmetic.R.ResidueIndependentFrameValuations

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}

theorem span_reductions_eq_top_of_adjoin [hasGraphSizeBound residueField6 boundedField] {K : Type} [Field K] [Algebra K L] {x : L}
    (hx : Transcendental residueField6 (R.residueMap8 x))
    (hK : adjoin residueField6 (Set.range fun f : K => R.residueMap8 (algebraMap K L f)) = ⊤) :
    Submodule.span residueField6⟮R.residueMap8 x⟯ (Set.range fun f : K => R.residueMap8 (algebraMap K L f)) = ⊤ := by
  have := finite_dimensional_over_parameter hx
  set S := Set.range fun f : K => R.residueMap8 (algebraMap K L f)
  have hmul : ∀ {a b : boundedField}, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    by_cases hf : algebraMap K L f ∈ R.W
    · by_cases hg : algebraMap K L g ∈ R.W
      · exact ⟨f * g, by dsimp only; rw [map_mul, R.reduce_mul3 hf hg]⟩
      · exact ⟨0, by simp [R.reduce_of_not_mem hg]⟩
    · exact ⟨0, by simp [R.reduce_of_not_mem hf]⟩
  have hBase4 : (1 : boundedField) ∈ S := ⟨1, by simp⟩
  let M : Submonoid boundedField := ⟨⟨S, hmul⟩, hBase4⟩
  have htop : adjoin residueField6⟮R.residueMap8 x⟯ S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ adjoin residueField6 S := hK ▸ IntermediateField.mem_top
    have hle : adjoin residueField6 S ≤ (adjoin residueField6⟮R.residueMap8 x⟯ S).restrictScalars residueField6 :=
      adjoin_le_iff.2 fun s hs => subset_adjoin _ S hs
    exact hle hz
  have h := congrArg (fun E => Subalgebra.toSubmodule E.toSubalgebra) htop
  rw [adjoin_toSubalgebra_of_isAlgebraic fun s _ => Algebra.IsAlgebraic.isAlgebraic s,
    Algebra.adjoin_eq_span, show S = (M : Set boundedField) from rfl, Submonoid.closure_eq] at h
  exact h

theorem IsGoodReductionParameter.exists_frame_from_subfield [hasGraphSizeBound residueField6 boundedField] {K : Type} [Field K] [Algebra K L] {x : K}
    (hx : R.IsGoodReductionParameter (algebraMap K L x))
    (hK : adjoin residueField6 (Set.range fun f : K => R.residueMap8 (algebraMap K L f)) = ⊤) :
    ∃ (n : ℕ) (y : Fin (n + 1) → K), R.IsFrame2 (algebraMap K L x) fun j => algebraMap K L (y j) := by
  have := finite_dimensional_over_parameter hx.transcendental
  set S := Set.range fun f : K => R.residueMap8 (algebraMap K L f)
  obtain ⟨b, hUniform, hSpan, hli⟩ := exists_linearIndependent residueField6⟮R.residueMap8 (algebraMap K L x)⟯ S
  have hfin : Finite b := hli.finite
  have hNonzero : Nonempty b := by
    by_contra hb
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at hb
    have h := hSpan.trans (span_reductions_eq_top_of_adjoin hx.transcendental hK)
    rw [hb, Submodule.span_empty] at h
    exact bot_ne_top h
  obtain ⟨n, hn⟩ : ∃ n, Nat.card b = n + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  let e : Fin (n + 1) ≃ b := ((Finite.equivFin b).trans (finCongr hn)).symm
  let y : Fin (n + 1) → K := fun j => (hUniform (e j).2).choose
  have hy : (fun j => R.residueMap8 (algebraMap K L (y j))) = fun j => ((e j : b) : boundedField) :=
    funext fun j => (hUniform (e j).2).choose_spec
  refine ⟨n, y, hx, fun j => ?_, ?_, ?_⟩
  · by_contra h
    have h0 := hli.ne_zero (e j)
    rw [← congrFun hy j, R.reduce_of_not_mem h] at h0
    exact h0 rfl
  · rw [hy]
    exact hli.comp e e.injective
  · rw [hy, show (fun j => ((e j : b) : boundedField)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ,
      Set.image_univ, Subtype.range_coe, hSpan]
    exact span_reductions_eq_top_of_adjoin hx.transcendental hK

theorem IsGoodReductionParameter.exists_frame2 [hasGraphSizeBound residueField6 boundedField] {x : L} (hx : R.IsGoodReductionParameter x) :
    ∃ (n : ℕ) (y : Fin (n + 1) → L), R.IsFrame2 x y := by
  obtain ⟨n, y, h⟩ := IsGoodReductionParameter.exists_frame_from_subfield (K := L) (x := x)
    (by rwa [Algebra.algebraMap_self, RingHom.id_apply]) (by
    rw [eq_top_iff]
    intro z _
    obtain ⟨f, -, rfl⟩ := R.reduce_surjective z
    exact subset_adjoin _ _ ⟨f, by simp only [Algebra.algebraMap_self, RingHom.id_apply]⟩)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact ⟨n, y, h⟩

theorem IsGoodReductionOver.exists_frame2 [hasGraphSizeBound residueField6 boundedField] {K : Type} [Field K] [Algebra K L] (h : R.IsGoodReductionOver K) :
    ∃ (x : K) (n : ℕ) (y : Fin (n + 1) → K), R.IsFrame2 (algebraMap K L x) fun j => algebraMap K L (y j) := by
  obtain ⟨x, hx⟩ := h.exists_base_element
  exact ⟨x, hx.exists_frame_from_subfield h.heightBound22⟩

theorem IsGoodReductionParameter.power_frame_of_adjoin_eq_top [hasGraphSizeBound residueField6 boundedField] {x y : L} (hx : R.IsGoodReductionParameter x) (hy : y ∈ R.W)
    (hgen : adjoin residueField6 {R.residueMap8 x, R.residueMap8 y} = ⊤) :
    R.IsFrame2 x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := finite_dimensional_over_parameter hx.transcendental
  have htop : residueField6⟮R.residueMap8 x⟯⟮R.residueMap8 y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := residueField6), adjoin_simple_adjoin_simple]
    exact hgen
  have hint : IsIntegral residueField6⟮R.residueMap8 x⟯ (R.residueMap8 y) := .of_finite _ _
  have hdeg : (minpoly residueField6⟮R.residueMap8 x⟯ (R.residueMap8 y)).natDegree = finrank k⟮x⟯ L := by
    rw [← adjoin.finrank hint, htop, finrank_top', hx.finrank_eq]
  have hli : LinearIndependent residueField6⟮R.residueMap8 x⟯ fun j : Fin (finrank k⟮x⟯ L) => R.residueMap8 y ^ (j : ℕ) := by
    rw [← hdeg]
    exact linearIndependent_pow _
  have hres : (fun j : Fin (finrank k⟮x⟯ L) => R.residueMap8 (y ^ (j : ℕ))) =
      fun j : Fin (finrank k⟮x⟯ L) => R.residueMap8 y ^ (j : ℕ) :=
    funext fun j => R.reduce_pow2 _ _
  refine ⟨hx, fun j => pow_mem hy _, ?_, ?_⟩
  · rw [hres]
    exact hli
  · rw [hres]
    exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hx.finrank_eq])

theorem IsGoodReductionParameter.exists_power_frame_of_separating [hasGraphSizeBound residueField6 boundedField] {x : L} (hx : R.IsGoodReductionParameter x)
    (hs : IsSeparatingElement residueField6 (R.residueMap8 x)) :
    ∃ y ∈ R.W, R.IsFrame2 x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := finite_dimensional_over_parameter hx.transcendental
  have : Algebra.IsSeparable residueField6⟮R.residueMap8 x⟯ boundedField := hs.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element residueField6⟮R.residueMap8 x⟯ boundedField
  obtain ⟨y, hy, rfl⟩ := R.reduce_surjective α
  refine ⟨y, hy, hx.power_frame_of_adjoin_eq_top hy ?_⟩
  rw [← adjoin_simple_adjoin_simple, hα, restrictScalars_top]

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
