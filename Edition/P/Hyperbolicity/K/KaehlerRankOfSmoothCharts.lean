/- Reading edition
Shows base changes of a flat finite module have rank equal to the generic stalk rank, so
smooth algebras have constant Kähler rank, and charts have Kähler rank equal to
transcendence degree.
-/

import P.Hyperbolicity.T.TranscendenceBasisDualDerivations

namespace ArithmeticCore.Hyperbolic2.JacobianRankCriterion

open TensorProduct ArithmeticCore.V.SchemeSetting2

theorem finrank_baseChange_eq_generic_rank {S M F : Type} [CommRing S] [IsDomain S]
    [AddCommGroup M] [Module S M] [Module.Flat S M] [Module.Finite S M] [Field F] [Algebra S F] :
    Module.finrank F (F ⊗[S] M) = Module.rankAtStalk M (⊥ : PrimeSpectrum S) := by
  calc Module.finrank F (F ⊗[S] M) = Module.rankAtStalk (F ⊗[S] M) (⊥ : PrimeSpectrum F) :=
        (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := F) (M := F ⊗[S] M)) ⊥).symm
    _ = Module.rankAtStalk M ((⊥ : PrimeSpectrum F).comap (algebraMap S F)) :=
        Module.rankAtStalk_baseChange _
    _ = Module.rankAtStalk M (⊥ : PrimeSpectrum S) :=
        (Module.rankAtStalk_eq_of_le_of_finite_of_flat M bot_le).symm

theorem finrank_kaehler_baseChange_const {k S L F : Type} [Field k] [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra.Smooth k S] [Field L] [Algebra S L] [Field F] [Algebra S F] {d : ℕ}
    (hd : Module.finrank L (L ⊗[S] Ω[S⁄k]) = d) : Module.finrank F (F ⊗[S] Ω[S⁄k]) = d := by
  rw [finrank_baseChange_eq_generic_rank, ← hd, finrank_baseChange_eq_generic_rank]

theorem isFractionRing_chart {k K : Type} [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K)
    (b : Fin (Y.M + 1)) : IsFractionRing (Y.chart2 b) K := by
  set T : Set K := Set.range fun i => Y.x i / Y.x b
  have htop : IntermediateField.adjoin k T = ⊤ := by
    rw [eq_top_iff, ← Y.auxProof, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hx : Y.x i = (Y.x i / Y.x b) / (Y.x 0 / Y.x b) := by
      rw [Y.x_zero, div_div_div_cancel_right₀ (Y.x_ne b), div_one]
    rw [hx]
    exact div_mem (IntermediateField.subset_adjoin k T ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin k T ⟨0, rfl⟩)
  refine .of_field _ _ fun z => ?_
  have hz : z ∈ IntermediateField.adjoin k T := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, c, hc, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨a, ha⟩, ⟨c, hc⟩, rfl⟩

theorem finrank_kaehler_chart_eq_trdeg {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n : ℕ}
    (Y : ImportedModel k K) (hK : HasTrdeg2 k K n) (b : Fin (Y.M + 1)) :
    Module.finrank K (K ⊗[Y.chart2 b] Ω[Y.chart2 b⁄k]) = n := by
  have := isFractionRing_chart Y b
  have : Algebra.FormallyEtale (Y.chart2 b) K :=
    .of_isLocalization (nonZeroDivisors (Y.chart2 b))
  obtain ⟨ξ, hξ⟩ := hK
  obtain ⟨B, -⟩ := exists_kaehler_differential_basis hξ
  rw [(KaehlerDifferential.isBaseChange_of_formallyEtale k (Y.chart2 b) K).equiv.finrank_eq,
    Module.finrank_eq_card_basis B, Fintype.card_fin]

end ArithmeticCore.Hyperbolic2.JacobianRankCriterion
