/- Reading edition
Uses nonvanishing determinants of distinct projective representatives and composition of
coordinate changes to obtain a normalized map when the point count exceeds two.
-/

module
public import P.Arithmetic.M.MinimalConjugateExistence

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

variable {F : Type} [Field F]

private theorem projective_eq_of_det_eq_zero {x y : Fin 2 → F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : wedge3 x y = 0) : Projectivization.mk F x hx = Projectivization.mk F y hy := by
  unfold wedge3 at h
  rw [Projectivization.mk_eq_mk_iff']
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun h1 => hy (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨x 1 / y 1, funext fun i => ?_⟩
    fin_cases i
    · have : x 0 = 0 := by
        rw [h0, mul_zero, sub_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h1
      simp [h0, this]
    · simp [h1]
  · refine ⟨x 0 / y 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      field_simp
      linear_combination h

private theorem det_rep_ne_zero_of_ne {P Q : Projectivization F (Fin 2 → F)} (hPQ : P ≠ Q) :
    wedge3 P.rep Q.rep ≠ 0 := fun h => hPQ <| by
  rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep Q]
  exact projective_eq_of_det_eq_zero _ _ h

theorem normalize_of_point_count_gt_two : MinimalConjugateReduction := by
  intro hDegTau hMainStep4 hTrans3 F _ _ δ f hf
  have hlt : (2 : ℕ∞) < {P : Projectivization F (Fin 2 → F) | f.isPreperiodic P.rep}.encard :=
    lt_of_not_ge hf
  obtain ⟨t, htSpec, ht⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  obtain ⟨P, Q, R, hPQ, hPR, hQR, rfl⟩ := Set.encard_eq_three.mp ht
  have hP : f.isPreperiodic P.rep := htSpec (by simp)
  have hQ : f.isPreperiodic Q.rep := htSpec (by simp)
  have hR : f.isPreperiodic R.rep := htSpec (by simp)
  obtain ⟨g₀, M₀, hg₀, hgZeroSpec3⟩ := hMainStep4 F δ f P.rep Q.rep R.rep hP hQ hR
    (det_rep_ne_zero_of_ne hPQ) (det_rep_ne_zero_of_ne hPR) (det_rep_ne_zero_of_ne hQR)
  set V : Set ℝ := {s | s ≤ g₀.size ∧ ∃ (g : HomogeneousMap2 F δ) (M : GL (Fin 2) F), f.IsConjugateBy g M ∧
      g.PreperiodicAtStandardPoints ∧ g.size = s}
  have hV : V.Finite := (hDegTau F δ g₀.size).subset fun s ⟨hs, g, _, _, _, hgs⟩ => ⟨hs, g, hgs⟩
  have hNonzero : V.Nonempty := ⟨g₀.size, le_rfl, g₀, M₀, hg₀, hgZeroSpec3, rfl⟩
  obtain ⟨s, ⟨hs, g, M, hg, hgf, rfl⟩, hMin2⟩ := Set.exists_min_image V id hV hNonzero
  refine ⟨g, M, hg, hgf, fun g' N hN hgPrimeSpec5 => ?_⟩
  by_cases hle : g'.size ≤ g₀.size
  · exact hMin2 _ ⟨hle, g', N * M, hTrans3 F δ f g g' M N hg hN, hgPrimeSpec5, rfl⟩
  · exact hs.trans (le_of_not_ge hle)

end ArithmeticCore.UniformDegreeBound2
