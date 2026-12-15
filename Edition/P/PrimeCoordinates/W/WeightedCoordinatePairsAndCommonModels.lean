/- Reading edition
Transfers paired cone membership from unit weights to admissible weights, establishes
compatibility of opposite coordinate pairs and constructs common source models with two
morphisms.
-/

module

public import P.PrimeCoordinates.S.ScaledDisjointCopiesOfTransportedFamilies
public import P.PrimeCoordinates.M.MatrixStepDimensionsOfDisjointCopies
public import P.PrimeCoordinates.F.FiniteCoordinateTransportOfFiltrations

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
open MetricCone
variable {p : ℕ} [Fact p.Prime]

theorem weighted_coord_pairs_mem_cone {M M' : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M)
    (B' : TransportedFamily p M') {𝒦 : Set (M.F × M'.F)}
    (hClosed16 : IsPairedFibreCone 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦) (hH : ∀ φ, IsAdmissibleForm p φ →
        (B.H 1 φ, B'.H 1 φ) ∈ 𝒦)
    {γ} (hγ : isAdmissibleWeight p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (coordForm2 p 0), B'.H γ (coordForm2 p 0)) ∈ 𝒦 :=
  have h := B.pair_cone_extend B' hClosed16 1 0 (fun d hd => hF d fun e => hd (by simp [e, supportBelow])) (fun φ hφ _ => hH φ hφ) hγ
  ⟨h.1 _ (e_ne_zero2 0), h.2 _ (admissible_coordForm 0) (by simp [vanishesBelow])⟩

theorem compatible_opposite_weighted_coords {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B :
    TransportedFamily p M) {σ : Type} [Fintype σ] [DecidableEq σ] {n : σ → ℕ}
    (hn : Function.Injective n) : Filtration2.CompatibleOppositePairs (fun j : σ × {γ : ℝ →
        ℝ≥0 // isAdmissibleWeight p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (coordForm2 p (n j.1)) := by
  obtain ⟨𝒦, -, mem, eval_pairing_cancels⟩ := B.exists_common_cancellation_set (fun α => e p (n α)) (fun α => coordForm2 p (n α))
    (fun _ => admissible_coordForm _) (by simp [hn.eq_iff])
  exact ⟨fun j => B.of_equiv2 j.2.2 (admissible_coordForm _) (by simp),
    fun i j => ⟨eval_pairing_cancels _ _ i.2.2 _ (mem _ _ j.2.2).1, eval_pairing_cancels _ _ i.2.2 _ (mem _ _ j.2.2).2⟩⟩

theorem exists_disjoint_embeddings (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, IsAdmissible4 t := by
  obtain ⟨c, hc⟩ := exists_injective_nat L
  refine ⟨fun l => ⟨Nat.pair (c l), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩, fun a b ne => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', e⟩
  exact ne (hc (Nat.pair_eq_pair.1 e).1).symm
theorem IsAdmissible4.app_injective2 {L : Type} {t : L → ℕ ↪ ℕ} (h : IsAdmissible4 t) : Function.Injective fun l => t l 0 :=
  fun _ _ e => by_contra fun ne => Set.disjoint_left.1 (h ne) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : ResidueClosureModel p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : IsAdmissible4 s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : IsAdmissible4 t)
include hq hs ht

theorem exists_common_source_morphisms : ∃ (M₀ : FiniteRankModel.{0} (PrimeFieldClosure p)) (φ ψ :
    M₀.toSubmoduleModel.Hom W.M.toSubmoduleModel)
    (hφ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (φ.app Unit S) = FiniteRankModel.size2 S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (ψ.app Unit S) = FiniteRankModel.size2 S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, LocallyTransportedFamily i y) → ∃ x, FiniteRankModel.mapFiltration φ hφ x = y (s α) ∧
      FiniteRankModel.mapFiltration ψ hψ x = (NNReal.sqrt (q α))⁻¹ • coneSum Finset.univ fun l => y (t ⟨α, l⟩) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := exists_common_source_of_step_dims_eq (M := W.M) (N := W.M)
    {z | ∀ᶠ i in atTop, z = (0, 0) ∨ ∃ α y, LocallyTransportedFamily i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • coneSum Finset.univ fun l => y (t ⟨α, l⟩))}
    (.of_forall fun _ => .inl rfl) fun v z a hz => by
      obtain ⟨i, hi⟩ := (eventually_all.2 hz).exists
      have c : ∀ α l, MapsIntegerSteps i (s α) (t ⟨α, l⟩) := fun α l => (MapsIntegerSteps.nonempty2 ..).some
      refine matrixStepDimension_disjoint_copies (I := fun α => initialCoordSet p (s α) i) (fun _ _ ne =>
          disjoint_initialCoordSet_of_avoids (hs ne)) hq
        (fun α l => (c α l).move) (fun _ _ ne => disjoint_initialCoordSet_of_avoids (ht ne)) v z a fun k => (hi k).imp_right ?_
      rintro ⟨α, y, hy, e⟩
      obtain ⟨x, on, hx⟩ := hy.exists_adapted_representative (s α)
      exact ⟨α, x, on, by simp only [e, hx, hy.carry]⟩
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => h _ (hy.mono fun i hi => .inr ⟨α, y, hi, rfl⟩)⟩

theorem exists_weighted_common_source [DecidableEq σ] (D : WeightedSupportSystem W) : ∃ (M₀ : FiniteRankModel.{0}
    (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleModel.Hom W.M.toSubmoduleModel)
    (hφ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (φ.app Unit S) = FiniteRankModel.size2 S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteRankModel.size2 (M := W.M) (ψ.app Unit S) = FiniteRankModel.size2 S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // isAdmissibleWeight p γ} → M₀.F), Filtration2.CompatibleOppositePairs x x' ∧ ∀ α γ,
      FiniteRankModel.mapFiltration φ hφ (x (α, γ)) = D.fibre_interp_indicator_eq_box_add γ.1 (coord2 p (s α 0)) ∧
          FiniteRankModel.mapFiltration ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • coneSum Finset.univ fun l => D.fibre_interp_indicator_eq_box_add (γ.1 ∘
            fractionalScale p √(q α)) (coord2 p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, h⟩ := exists_common_source_morphisms (W := W) hq hs ht
  have link : ∀ γ, isAdmissibleWeight p γ → ∀ n, (D.B all).F γ (e p n) = D.fibre_interp_indicator_eq_box_add γ
      (coord2 p n) := fun γ hγ n => by
    rw [D.link all γ _ hγ (e_ne_zero2 n), e, linear_form_single_one]; rfl
  have key : ∀ j : σ × {γ : ℝ → ℝ≥0 // isAdmissibleWeight p γ}, ∃ x x', FiniteRankModel.mapFiltration φ hφ x =
      (D.B all).F j.2.1 (e p (s j.1 0)) ∧
      FiniteRankModel.mapFiltration φ hφ x' = (D.B all).H j.2.1 (coordForm2 p (s j.1 0)) ∧
          FiniteRankModel.mapFiltration ψ hψ x = (NNReal.sqrt (q j.1))⁻¹ •
        coneSum Finset.univ fun l => D.fibre_interp_indicator_eq_box_add (j.2.1 ∘ fractionalScale p √(q j.1))
            (coord2 p (t ⟨j.1, l⟩ 0)) := by
    rintro ⟨α, γ, hγ⟩
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    have pos : 0 < NNReal.sqrt (q α) := by simpa using hq α
    obtain ⟨B, hB⟩ := exists_subquotient_orderHom (D.B all) (s α)
    obtain ⟨B', hB'⟩ := exists_scaled_disjoint_copy_family (D.B all) (t := fun l => t ⟨α, l⟩) (fun _ _ ne => ht (by simpa using ne)) pos
    have one : isAdmissibleWeight p 1 := isAdmissibleWeight.const 1
    obtain ⟨⟨x, hx⟩, x', hx'⟩ := weighted_coord_pairs_mem_cone B B' (graph_isCompatibleCone φ ψ hφ hψ)
      (fun d hd => (h α _ (eventually_locally_transported_F D hd)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).1 d).symm) (hx.2.trans ((hB' 1 one).1 d hd).symm))
      (fun χ hχ => (h α _ (eventually_locally_transported_H D hχ)).imp fun x hx =>
        Prod.ext (hx.1.trans ((hB 1 one).2 χ).symm) (hx.2.trans ((hB' 1 one).2 χ hχ).symm)) hγ
    rw [(hB γ hγ).1, (hB' γ hγ).1 _ (e_ne_zero2 0), embedVector_e, Prod.mk.injEq] at hx
    rw [(hB γ hγ).2, embedForm_coordForm, Prod.mk.injEq] at hx'
    refine ⟨x, x', hx.1, hx'.1, hx.2.trans ?_⟩
    simp only [embedVector_e, link _ (profile_comp_normalized_scaling hγ (NNReal.coe_pos.2 pos))]
    rw [Real.coe_sqrt, NNReal.coe_natCast]
  choose x x' hx hx' hPsiImage using key
  have comm := compatible_opposite_weighted_coords (D.B all) hs.app_injective2
  refine ⟨M₀, φ, ψ, hφ, hψ, x, x', ⟨fun j => (isoTransfer_equiv φ hφ).1 ?_, fun i j => ?_⟩,
    fun α γ => ⟨(hx _).trans (link _ γ.2 _), hPsiImage _⟩⟩
  · rw [hx, hx']; exact comm.of_equiv2 j
  · rw [← mapFiltration_cancelsOnSteps_iff φ hφ, ← mapFiltration_cancelsOnSteps_iff φ hφ, hx, hx', hx,
      hx']; exact comm.eval_pairing_cancels i j

end AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
