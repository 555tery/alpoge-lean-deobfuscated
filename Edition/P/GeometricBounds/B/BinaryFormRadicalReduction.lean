/- Reading edition
Factors an integer polynomial of degree d into linear factors over ℂ and uses size and
discriminant estimates to establish the binary form radical reduction.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open NumberField Height Module Polynomial

namespace binary_radical_reduction

theorem exists_complex_root_factorization2 (f : ℤ[X]) (d : ℕ) (hf : f.natDegree = d) :
    ∃ α : Fin d → ℂ, IsRootFactorization f α := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  set p := f.map (algebraMap ℤ ℂ) with hpDef
  have hcard : Multiset.card p.roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hpDef, natDegree_map_eq_of_injective hinj, hf]
  have hp : C p.leadingCoeff * (p.roots.map fun a => X - C a).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  set l := p.roots.toList with hlDef
  have hl : l.length = d := by rw [hlDef, Multiset.length_toList, hcard]
  subst hl
  clear_value l
  have hroots : p.roots = (l : Multiset ℂ) := by rw [hlDef, Multiset.coe_toList]
  refine ⟨fun i => l[(i : ℕ)], ?_⟩
  unfold IsRootFactorization
  rw [← leadingCoeff_map_of_injective hinj]
  show p = C p.leadingCoeff * ∏ i : Fin l.length, (X - C l[(i : ℕ)])
  conv_lhs => rw [← hp]
  congr 1
  rw [hroots, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem]
  exact Fintype.prod_equiv (finCongr (List.length_map _)) _ _ fun i => by simp

end binary_radical_reduction

open binary_radical_reduction in
theorem binary_radical_reduction : BinaryRadicalReduction := by
  intro discr hsize transform coefficientBound2 degreeBound5 d hd ε hε
  obtain ⟨cs, hVanish14, hcs⟩ := hsize.2 d
  obtain ⟨cc, hccNonneg, hcc⟩ := coefficientBound2 d (by omega)
  obtain ⟨spanCondition, hBD⟩ := degreeBound5 d ε hε
  refine ⟨cc * cs ^ (d - 2) * spanCondition, ?_⟩
  intro f hf hD x y V hxy hV hV0
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := exists_complex_root_factorization2 f d hf
  obtain ⟨hProdDeriv, g, β, hg, hgl, hEq3, hβ, hBetaPowBound2⟩ := transform f d x y V α hf hα hxy hV hV0
  have hNonzero : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [hProdDeriv, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := hcc α x y hNonzero
  obtain ⟨-, hdisc⟩ := discr ℤ ℂ f d α hfNe hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with hMonic71
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, hMonic71]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨hs1, -, -, -, hM, -⟩ := hcs f hfNe hf
  have hM' := hM α hα
  have hDiscrNe : g.discr ≠ 0 := hEq3 ▸ hD
  have hdiam := (hBD g hg hDiscrNe (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, hEq3] at hdiam
  rw [← hBetaPowBound2 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm hProdDeriv
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with hDiscrEq4
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have hMin2 : min |(f.discr : ℝ)| (radical3 f.discr * s) = s * min (radical3 f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← hDiscrEq4, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (radical3 _) s]
  rw [hMin2] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set SymplecticGrowth := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set BoxColumn := ‖β a - β b‖
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ SymplecticGrowth := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have hBasicBound : d - 1 = (d - 2) + 1 := by omega
  have key : s * H ^ (d - 2) ≤ s * (cc * cs ^ (d - 2) * spanCondition * radical3 V * min (radical3 f.discr) s *
      MilnorWood2.size f ^ (d - 2) * radical3 (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (cc * SymplecticGrowth ^ (d - 2) * Lp * BoxColumn) := by gcongr
      _ = cc * (A * SymplecticGrowth) ^ (d - 2) * ((A * Lp) * BoxColumn) := by rw [hBasicBound]; ring
      _ ≤ cc * (cs * MilnorWood2.size f) ^ (d - 2) * (|(V : ℝ)| * BoxColumn) := by
          rw [← hVn]; gcongr
      _ ≤ cc * (cs * MilnorWood2.size f) ^ (d - 2) *
          (spanCondition * radical3 V * (s * min (radical3 f.discr) s) * radical3 (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hs0

end ArithmeticCore.MilnorWood2.ArithmeticModel
