/- Reading edition
Relates finite sets of projective points to injective enumerations and uses them to
identify truncated, rescaled and limiting support fibres with chart interpolations and
fibre limits.
-/

module

public import P.PrimeCoordinates.P.PropertiesOfFibreLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreLimits
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

def Enumerates (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def finsetEnum (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem enumerates_finsetEnum (N : Finset (OnePoint K)) : Enumerates (finsetEnum N) N := fun v =>
  ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp [finsetEnum]⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem Enumerates.mem_hom_iff_intertwines (h : Enumerates nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem Enumerates.sum_eq_sum_enum (h : Enumerates nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  have : N = Finset.univ.map nd := Finset.ext fun v => by simpa using h v
  rw [this, Finset.sum_map]

theorem Enumerates.imported_height_final_tail [DecidableEq (OnePoint K)] (h : Enumerates nd N) (r : OnePoint K ↪ OnePoint K) :
    Enumerates (nd.trans r) (N.image r) := fun v => by
  simp only [Finset.mem_image, h _, Set.mem_range, exists_exists_eq_and, Function.Embedding.trans_apply]

theorem Enumerates.exists_embedding_of_subset {k' : ℕ} {targetNodes : Fin k' ↪ OnePoint K} {N' :
    Finset (OnePoint K)} (h : Enumerates nd N)
    (h' : Enumerates targetNodes N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, targetNodes (e v) = nd v) ∧
      ∀ w ∉ Set.range e, targetNodes w ∉ N := by
  choose e he using fun v => (h' _).1 (sub (h.mem_hom_iff_intertwines v))
  refine ⟨⟨e, fun v w hvw => nd.injective (by rw [← he, ← he, hvw])⟩, he, fun w hw hN => ?_⟩
  obtain ⟨v, hvEq⟩ := (h _).1 hN
  exact hw ⟨v, targetNodes.injective ((he v).trans hvEq)⟩
end Sets

variable [Infinite K] (h : Enumerates nd N) (z : OnePoint K → TriBits M) (s : OnePoint K)
include h

theorem Enumerates.truncatedSupportFiber_eq_filtration (R : ℕ) : truncatedSupportFiber N z R s = chartInterp nd (fun v =>
    z (nd v)) R s := by
  obtain ⟨e, he, heSpec⟩ := h.exists_embedding_of_subset (enumerates_finsetEnum N) subset_rfl
  exact chartInterp_extend_zero (targetNodes := finsetEnum N) (y' := fun v => z (finsetEnum N v)) _ _ _ _ e he (fun v => by rw [he])
    fun w hw => (heSpec w hw ((enumerates_finsetEnum N).mem_hom_iff_intertwines w)).elim

theorem Enumerates.rescaledSupportFiber_eq_approxFibre (Λ : FrobeniusData K) : rescaledSupportFiber Λ N z s =
    approxFibre Λ nd (fun v => z (nd v)) s := funext fun f => by
  classical
  have := (h.imported_height_final_tail (frobIterEmbedding Λ f)).truncatedSupportFiber_eq_filtration (fun v =>
      Λ.Q f • z (Λ.up f v)) (Λ.exists_root_of_pow_eq f s) (f * Λ.q ^ f)
  simp only [Function.Embedding.trans_apply, frobIterEmbedding, Function.Embedding.coeFn_mk, Λ.up_down2] at this
  exact congrArg ((Λ.Q f)⁻¹ • ·) this

theorem Enumerates.supportFiberLimit_add_weighted (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    supportFiberLimit p N z s = fibreLimit p nd (fun v => z (nd v)) s := by
  rw [supportFiberLimit, h.rescaledSupportFiber_eq_approxFibre, fibreLimit]

end AuxiliaryTheory.PrimeCoordinates.FibreLimits
