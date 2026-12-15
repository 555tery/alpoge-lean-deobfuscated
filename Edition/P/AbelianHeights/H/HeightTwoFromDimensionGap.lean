/- Reading edition
Shows that primes of a finitely generated domain lying over a nonzero ideal whose quotient
drops dimension by two have height at least two. It uses integrality and a dimension
inequality in extended naturals.
-/

module
public import P.AbelianHeights.K.KrullDimensionStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

private lemma not_le_of_dim_gap {a b : WithBot ℕ∞} {d : ℕ} (ha : a + 1 = d)
    (hb : b + 2 ≤ d) : ¬ a ≤ b := by
  intro hab
  have h : (d : WithBot ℕ∞) ≤ b + 1 := by
    rw [← ha]
    gcongr
  induction b using WithBot.recBotCoe with
  | bot => simp at h
  | coe b =>
    induction b using ENat.recTopCoe with
    | top => norm_cast at hb
    | coe n =>
      rw [← WithBot.coe_ofNat, ← WithBot.coe_add] at hb
      have hb' : ((n + 2 : ℕ) : WithBot ℕ∞) ≤ d := by exact_mod_cast hb
      norm_cast at h hb'
      omega

theorem height_two_of_dim_gap : HeightTwoOfPrereqs := by
  intro hA hK k S R _ _ _ _ _ _ _ _ I hinj hI hdim Q hQ hle
  obtain ⟨d, hdR, hdSpec⟩ := hA k R
  have hDimS : ringKrullDim S = d := (hK S R hinj inferInstance).symm.trans hdR
  by_contra hlt
  have hQNeBot : Q ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro hQBot
    apply hx0
    apply hinj
    rw [map_zero, ← Ideal.mem_bot, ← hQBot]
    exact hle (Ideal.mem_map_of_mem _ hxI)
  have hHeightOne : Q.height = 1 := by
    have h0 : Q.height ≠ 0 := fun h => hQNeBot (Ideal.height_eq_zero_iff_eq_bot.mp h)
    have h2 : Q.height < 2 := not_le.mp hlt
    generalize Q.height = h at h0 h2 ⊢
    induction h using ENat.recTopCoe with
    | top => simp at h2
    | coe n =>
      norm_cast at h0 h2 ⊢
      omega
  have hDimQuot := hdSpec Q hQ hHeightOne
  set q := Q.comap (algebraMap S R)
  have hIq : I ≤ q := Ideal.map_le_iff_le_comap.mp hle
  have hDimEq : ringKrullDim (S ⧸ q) = ringKrullDim (R ⧸ Q) :=
    (hK (S ⧸ q) (R ⧸ Q) Ideal.algebraMap_quotient_injective inferInstance).symm
  have hDimLe : ringKrullDim (S ⧸ q) ≤ ringKrullDim (S ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIq) (Ideal.Quotient.factor_surjective hIq)
  exact not_le_of_dim_gap hDimQuot (hDimS ▸ hdim) (hDimEq ▸ hDimLe)

end ArithmeticCore.AbelianHeights2.Growth4
