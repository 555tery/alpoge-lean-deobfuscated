/- Reading edition
Combines a comparison of growth functions, a lifting hypothesis and size estimates to
derive an intermediate height transfer statement for specialized polynomial evaluations.
-/

import P.Arithmetic.I.ImportedHeightTransferBasics
import P.Arithmetic.Z.ZeroCoordinateReplacement

namespace ArithmeticCore.HeightTransfer2

open MvPolynomial NumberField Height Module StatementData V.Vojta

theorem intermediate_height_bound_of_lift : SectionHeightTransfer := by
  intro G₀ G G' le hL additionLawsExistIff periodBounds_simplify g M r N m k B e p X q hd hX hm ne hq hs sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.le_growth_iterate i g
  have two : g + 2 ≤ G^[1] g := hG.add_two_le_growth g
  have hM := hd.1
  have hn := X.basis_card_le_coord_count
  let P := ZeroCoordinateReplacement.pair2 X.one X.top X.D (fun j => (hd.2.1 j).1) ne
  have comp : ∀ (R : Type) [One R] (w : Fin (M + 1) → R), ZeroCoordinateReplacement.replaceZeroCoords X.x w ∘ X.T = w ∘ X.T := fun R _ w =>
    funext fun i => ZeroCoordinateReplacement.fill_eq_self_of_ne_zero w (X.transcendence_coord_ne_zero i)
  have size : ∀ b, AlgOfSize2 g (X.x ∘ X.T) (ZeroCoordinateReplacement.replaceZeroCoords X.x X.x b) := fun b => by
    obtain ⟨c, -, hc⟩ := ZeroCoordinateReplacement.exists_nonzero_coord_eq_fill X.one b
    rw [hc _ _ X.one]
    exact hX c
  have hFirstCoord2 : ∀ {s}, Bounded2 g s → Bounded2 (G^[5] g) (ZeroCoordinateReplacement.zeroCoordSubstitution X.x s) := fun h =>
    bounded_mono141 (hG.up (hG.val_add_le (up 0) (by simp)) (by norm_num)) (ZeroCoordinateReplacement.bounded_zero_coord_substitution h)
  have quot : ∀ i, QuotOfSize2 (G^[5] g) (ZeroCoordinateReplacement.replaceZeroCoords X.x X.x) (aeval X.x (p i) * q / X.determinantValue (X.x ∘ X.T) ^ m) := by
    intro i
    have h₄ : AlgOfSize2 (G (G^[3] g)) X.independentParameterField4.y (aeval X.x (p i) * q / X.determinantValue (X.x ∘ X.T) ^ m) := by
      refine (additionLawsExistIff.2.1 X.independentParameterField4 _ (Option (Fin (M + 1)))).1 (fun o => o.elim q X.x) _ ?_
        ⟨rename some (p i) * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.T c))) ^ m, 1, ?_, bounded_one,
          by simp, ?_⟩
      · rintro (_ | b)
        exacts [alg_of_size_mono2 (up 3) hs, alg_of_size_mono2 (up 3) (hX b)]
      · refine bounded_mono141 ?_ (bounded_mul36 (bounded_mul36 (bounded_rename34 (hd.2.2 i) _) (bounded_variable2 _)) (bounded_pow
          ((polynomial_bound_properties2 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => bounded_variable2 _).2 m))
        refine hG.val_add_le (hG.up (le_trans (by omega) two) (by norm_num)) (hG.val_prod_le_add (le_trans (by omega) two) ?_)
        simpa using le_trans (show X.n ≤ g + 2 by omega) two
      · rw [X.volume_coords_eq_inv_prod]
        simp [aeval_rename, Function.comp_def]
    have h₅ : G (G (G^[3] g)) = G^[5] g := by simp only [Function.iterate_succ_apply']
    have hundred_le_lam : g + 2 ≤ G (G^[3] g) := (hG.up two (by norm_num)).trans (hG.lowerTail _).le
    rw [← h₅]
    exact additionLawsExistIff.2.2.2.2.1 X.independentParameterField4 _ _ _ _ ⟨(Fintype.card_fin _).trans_le (le_trans (by omega) hundred_le_lam),
      (Fintype.card_fin _).trans_le (le_trans (by omega) hundred_le_lam), fun b => alg_of_size_mono2 (le_trans (by omega) hundred_le_lam) (size b)⟩
      h₄ (P.auxProof.ge trivial)
  have h₀ := ZeroCoordinateReplacement.specialises_coord_eq_zero hy
  have h₁ := ZeroCoordinateReplacement.specialises_first_coord_eq_one hy X.one
  have key := periodBounds_simplify (G^[5] g) P X.T m k N (fun i => aeval X.x (p i) * q) (fun i => ZeroCoordinateReplacement.zeroCoordSubstitution X.x (p i)) q⁻¹
    ⟨⟨le_trans (show M + r ≤ g by omega) (up 5), by rw [show P.x ∘ X.T = _ from comp _ _]; exact X.basis.1,
      fun b => by rw [show P.x ∘ X.T = _ from comp _ _]; exact alg_of_size_mono2 (up 5) (size b),
      fun j => hFirstCoord2 (hd.2.1 j).2⟩, hG.up (hG.val_add_le (i := 0) hm (show N ≤ g by omega)) (by norm_num),
      fun i => by rw [show P.x ∘ X.T = _ from comp _ _]; exact quot i⟩
    (fun i O b hO hb => by
      obtain ⟨c, hc, e₁, e₂, e₃⟩ := ZeroCoordinateReplacement.chart2 X.one O b hb
      obtain ⟨u, u₁, secondVolume, u₃⟩ := sec i O c hO hc e₂
      exact ⟨u, u₁, by rwa [← e₁] at secondVolume, fun ⟨j, hj⟩ => u₃ ⟨j, by rwa [← e₃]⟩⟩)
    (fun i => hFirstCoord2 (hd.2.2 i)) (fun i => by
      rw [show aeval P.x (ZeroCoordinateReplacement.zeroCoordSubstitution X.x (p i)) = _ from ZeroCoordinateReplacement.aeval_fill_zeroed (fun _ h => h) _]
      field_simp)
    F (ZeroCoordinateReplacement.replaceZeroCoords X.x y) (ZeroCoordinateReplacement.chartGenerators_specialise_at_point hy)
  set d := finrank ℚ F
  have hb : G₀ (G^[5] g + d) ≤ G^[7] (g + d) := (le _).trans (hG.growth_le_step (hG.val_add_le
    (hG.iterate_growth_le_tower le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_growth_iterate 5 _))))
  refine key.imp (fun h => exceptional_mono (hL.le hb (by norm_num)) (by rwa [comp] at h)) fun h => ?_
  have hc : P.truncCount2 (ZeroCoordinateReplacement.replaceZeroCoords X.x y) = count2 B e y / d := by
    simp only [Pair.truncCount2, count2, P, ZeroCoordinateReplacement.aeval_fill_zeroed h₀, ZeroCoordinateReplacement.exists_lt_valuation_fill_pow_iff _ X.one h₀ h₁]
    rfl
  simp only [ZeroCoordinateReplacement.aeval_fill_zeroed h₀] at h
  rw [hc, ZeroCoordinateReplacement.log_height_fill_eq h₀ h₁] at h
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hb' : (d * G₀ (G^[5] g + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast hL.le (hG.val_prod_le_add ((Nat.le_add_left _ _).trans (hG.le_growth_iterate 7 _)) hb) (by norm_num)
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  rw [div_le_iff₀ hd₀] at h
  refine h.trans (le_trans (le_of_eq ?_) (show m * (count2 B e y + Real.log |(discr F : ℝ)|) +
    (k + 1 / ((G^[5] g : ℕ) + 1)) * logHeight y + d * G₀ (G^[5] g + d) ≤ _ by linarith))
  field_simp
  ring

end ArithmeticCore.HeightTransfer2
