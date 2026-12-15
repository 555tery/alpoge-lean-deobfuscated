/- Reading edition
Uses polynomial normalization and resultants to lift fibrewise quotients to the height
controlled ring and construct denominators after a polynomial change of coordinate.
-/

module
public import P.Arithmetic.H.HeightControlledCoefficientRing
public import P.Arithmetic.P.PolynomialDescentByJointDetection
public import P.Arithmetic.P.PlaneModelResultantsAndNorms

@[expose] public section

noncomputable section

open Polynomial NumberField
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace heightControlledRing

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem values_jointly_detect_zero : JointlyDetectsZero fun o => (value2 o : heightControlledRing F H →+* F o) := by
  intro r hr
  exact Subtype.ext (funext hr)

private theorem shifted_normalized_coeff_mem (P D : (heightControlledRing F H)[X]) (s : Ω → ℕ) (i : ℕ) :
    (fun o => (X ^ s o * (C (D.map (value2 o)).leadingCoeff⁻¹ * P.map (value2 o))).coeff i) ∈
      heightControlledRing F H := by
  refine mem_of_zero_or_finite_choice (α := Fin (P.natDegree + 1) × Fin (D.natDegree + 1))
    (fun exists_fourth_roots => ⟨fun o => (P.coeff exists_fourth_roots.1).1 o * ((D.coeff exists_fourth_roots.2).1 o)⁻¹,
      (heightControlledRing F H).mul_mem (P.coeff exists_fourth_roots.1).2 (inv_mem_regularSubalgebra
          (D.coeff exists_fourth_roots.2).2)⟩) fun o => ?_
  rw [coeff_X_pow_mul', coeff_C_mul, coeff_map]
  split_ifs with h
  · by_cases hk : i - s o ≤ P.natDegree
    · refine Or.inr ⟨(⟨i - s o, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (value2 o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, mul_comm]
      rfl
    · exact Or.inl (by rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk), map_zero, mul_zero])
  · exact Or.inl rfl

private theorem natDegree_shifted_scaled_map_le (P : (heightControlledRing F H)[X]) (o : Ω) (s : ℕ) (a : F o) :
    (X ^ s * (C a * P.map (value2 o))).natDegree ≤ s + P.natDegree :=
  natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le _) ((natDegree_C_mul_le _ _).trans natDegree_map_le))

private theorem monicOfDegree_normalized_shift {K : Type} [Field K] {p : K[X]} (hp : p ≠ 0) {N : ℕ} (hN : p.natDegree ≤ N) :
    MonicOfDegree N (X ^ (N - p.natDegree) * (C p.leadingCoeff⁻¹ * p)) := by
  have hc : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.2 hp)
  have hm : (C p.leadingCoeff⁻¹ * p).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp))
  refine monic_of_degree_of_natDegree_eq ((monic_X_pow _).mul hm) ?_
  rw [(monic_X_pow _).natDegree_mul hm, natDegree_X_pow, natDegree_C_mul hc]
  omega

theorem exists_poly_of_fibrewise_quotient (D P : (heightControlledRing F H)[X]) (hD : ∀ o, D.map (value2 o) ≠ 0) (Q : ∀ o, (F o)[X])
    (hQ : ∀ o, Q o * D.map (value2 o) = P.map (value2 o)) :
    ∃ q : (heightControlledRing F H)[X], ∀ o, q.map (value2 o) = Q o := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (value2 o)).natDegree
  have hAddMem : ∀ o, MonicOfDegree D.natDegree (X ^ s o * (C (D.map (value2 o)).leadingCoeff⁻¹ * D.map (value2 o))) :=
    fun o => monicOfDegree_normalized_shift (hD o) natDegree_map_le
  obtain ⟨D', -, hD'⟩ := exists_poly_of_bounded_degree_coeff_mem
    (fun o => X ^ s o * (C (D.map (value2 o)).leadingCoeff⁻¹ * D.map (value2 o))) _ (fun o => (hAddMem o).2)
    (shifted_normalized_coeff_mem D D s)
  obtain ⟨P', -, hP'⟩ := exists_poly_of_bounded_degree_coeff_mem
    (fun o => X ^ s o * (C (D.map (value2 o)).leadingCoeff⁻¹ * P.map (value2 o))) (D.natDegree + P.natDegree)
    (fun o => (natDegree_shifted_scaled_map_le P o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _))
        (shifted_normalized_coeff_mem P D s)
  have hMon : MonicOfDegree D.natDegree D' := values_jointly_detect_zero.monicOfDegree_map fun o => by
    rw [hD']
    exact hAddMem o
  refine ⟨P' /ₘ D', fun o => ?_⟩
  rw [map_divByMonic _ hMon.monic3, hD', hP', ← hQ o,
    show ∀ a b c d : (F o)[X], a * (b * (c * d)) = a * (b * d) * c from fun _ _ _ _ => by ring,
    mul_divByMonic_cancel_left _ (hAddMem o).monic3]

theorem exists_mulCoeffOne (D : (heightControlledRing F H)[X]) (hD : ∀ o, D.map (value2 o) ≠ 0) :
    ∃ l : (heightControlledRing F H)[X], MulCoeffOne D.natDegree l D := by
  set s : Ω → ℕ := fun o => D.natDegree - (D.map (value2 o)).natDegree
  obtain ⟨l, -, hl⟩ := exists_poly_of_bounded_degree_coeff_mem
    (fun o => X ^ s o * (C (D.map (value2 o)).leadingCoeff⁻¹ * (1 : (heightControlledRing F H)[X]).map (value2 o)))
    (D.natDegree + (1 : (heightControlledRing F H)[X]).natDegree)
    (fun o => (natDegree_shifted_scaled_map_le 1 o (s o) _).trans (Nat.add_le_add_right (Nat.sub_le _ _) _))
        (shifted_normalized_coeff_mem 1 D s)
  refine ⟨l, values_jointly_detect_zero.coeffProduct_eq_one_map fun o => ?_⟩
  unfold MulCoeffOne
  rw [hl, Polynomial.map_one, mul_one, mul_assoc]
  exact (monicOfDegree_normalized_shift (hD o) natDegree_map_le).1

private theorem map_resultant_ne_zero {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y : ∀ o, K o} {n : ℕ} {G : (heightControlledRing F H)[X][Y]} (hG : MonicOfDegree n G)
    (hxy : ∀ o, IsPlaneModel (x o) (y o) (G.map (mapRingHom (value2 o)))) (D : (heightControlledRing F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (value2 o))) ≠ 0) (o : Ω) :
    (resultant G D n D.natDegree).map (value2 o) ≠ 0 := by
  have := (hxy o).finite_dimensional
  have hnorm := (hxy o).aeval_resultant_eq_norm (D.map (mapRingHom (value2 o))) natDegree_map_le
  rw [(hG.map _).natDegree_eq3, resultant_map_map, coe_mapRingHom] at hnorm
  intro h0
  rw [h0, map_zero, eq_comm, Algebra.norm_eq_zero_iff] at hnorm
  exact hD o hnorm

theorem exists_plane_quotient_lift {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n : ℕ}
    (hn : 0 < n) {G : (heightControlledRing F H)[X][Y]} (hG : MonicOfDegree n G)
    (hxy : ∀ o, IsPlaneModel (x o) (y o) (G.map (mapRingHom (value2 o)))) (D E : (heightControlledRing F H)[X][Y])
    (hD : ∀ o, aevalAeval (x o) (y o) (D.map (mapRingHom (value2 o))) ≠ 0) (Q : ∀ o, (F o)[X][Y])
    (hIndexWeightEq : ∀ o, (Q o).degree < n)
    (hQ : ∀ o, aevalAeval (x o) (y o) (Q o * D.map (mapRingHom (value2 o)) - E.map (mapRingHom (value2 o))) = 0) :
    ∃ q : (heightControlledRing F H)[X][Y], ∀ o, q.map (mapRingHom (value2 o)) = Q o := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G D hG.2 le_rfl (Or.inl hn.ne')
  have hr := map_resultant_ne_zero hG hxy D hD
  have key : ∀ o, Q o * C ((resultant G D n D.natDegree).map (value2 o)) =
      ((E * q) %ₘ G).map (mapRingHom (value2 o)) := by
    intro o
    have hOrder7 : (G.map (mapRingHom (value2 o))).Monic := (hG.map _).monic3
    rw [map_modByMonic _ hG.monic3]
    refine sub_eq_zero.1 ((hxy o).eq_zero_of_degree_lt_of_eval_zero ?_ ?_)
    · rw [(hG.map _).natDegree_eq3]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [degree_mul_C (hr o)]
        exact hIndexWeightEq o
      · exact (degree_modByMonic_lt _ hOrder7).trans_eq
          (by rw [degree_eq_natDegree hOrder7.ne_zero, (hG.map _).natDegree_eq3])
    · have hGNonneg := (hxy o).aeval_eq_zero
      have hQNonneg := hQ o
      have hB := congrArg (fun u => aevalAeval (x o) (y o) (u.map (mapRingHom (value2 o)))) hpq
      have hCongr3 := congrArg (aevalAeval (x o) (y o))
        (modByMonic_add_div ((E * q).map (mapRingHom (value2 o))) (G.map (mapRingHom (value2 o))))
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, map_sub, hGNonneg, zero_mul,
        add_zero, zero_add, coe_mapRingHom] at hB hCongr3 hQNonneg ⊢
      rw [hCongr3]
      linear_combination (aevalAeval (x o) (y o) (q.map (mapRingHom (value2 o)))) * hQNonneg -
        (aevalAeval (x o) (y o) (Q o)) * hB
  have hCoeffBound : ∀ j, ∃ evalMatrix : (heightControlledRing F H)[X], ∀ o, evalMatrix.map (value2 o) = (Q o).coeff j := fun j =>
    exists_poly_of_fibrewise_quotient _ (((E * q) %ₘ G).coeff j) hr (fun o => (Q o).coeff j) fun o => by
      have := congrArg (fun u => u.coeff j) (key o)
      simpa [coeff_mul_C, coeff_map] using this
  choose evalMatrix hJZero using hCoeffBound
  refine ⟨∑ j ∈ Finset.range n, monomial j (evalMatrix j), fun o => Polynomial.ext fun j => ?_⟩
  simp only [Polynomial.map_sum, Polynomial.map_monomial, finsetSum_coeff, coeff_monomial, coe_mapRingHom, hJZero,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_degree_lt ((hIndexWeightEq o).trans_le (by exact_mod_cast not_lt.1 hj))).symm

private theorem isCoprime_sub_transcendental {k K : Type} [Field k] [Field K] (ι : k →+* K) (p : k[X]) {r : k[X]}
    (hr : r ≠ 0) {s : K} (hs : ∀ χ : k[X], χ.Monic → χ.eval₂ ι s ≠ 0) :
    IsCoprime (p.map ι - C s) (r.map ι) := by
  have := (AdjoinRoot.powerBasis hr).finite
  obtain ⟨χ, hChiMonic, hχ⟩ := IsIntegral.of_finite k (AdjoinRoot.mk r p)
  obtain ⟨u, hu⟩ : r ∣ χ.comp p := by
    rw [← AdjoinRoot.mk_eq_zero, comp, hom_eval₂]
    exact hχ
  have hMeas : (mapRingHom ι).comp C = C.comp ι := RingHom.ext fun a => by simp
  have e1 : (χ.map (C.comp ι)).eval (p.map ι) = r.map ι * u.map ι := by
    rw [eval_map, ← Polynomial.map_mul, ← hu, comp, ← coe_mapRingHom, hom_eval₂, hMeas]
  have e2 : (χ.map (C.comp ι)).eval (C s) = C (χ.eval₂ ι s) := by
    rw [eval_map, hom_eval₂]
  obtain ⟨d, hd⟩ := sub_dvd_eval_sub (p.map ι) (C s) (χ.map (C.comp ι))
  rw [e1, e2] at hd
  have hc : C (χ.eval₂ ι s)⁻¹ * C (χ.eval₂ ι s) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (hs χ hChiMonic), C_1]
  exact ⟨-(C (χ.eval₂ ι s)⁻¹ * d), C (χ.eval₂ ι s)⁻¹ * u.map ι, by
    linear_combination (C (χ.eval₂ ι s)⁻¹) * hd + hc⟩

private theorem resultant_sub_affine_ne_zero {k : Type} [Field k] {p r : k[X]} {m d : ℕ} (hm : 0 < m)
    (hp : MonicOfDegree m p) (hr : r ≠ 0) (hd : r.natDegree ≤ d) {c e : k} (hc : c ≠ 0) :
    resultant (p.map C - C (C c * X + C e)) (r.map C) m d ≠ 0 := by
  set f : k[X][X] := p.map C - C (C c * X + C e)
  have hf : MonicOfDegree m f := by
    refine ⟨?_, (natDegree_sub_le_of_le (natDegree_map_le.trans hp.2) (natDegree_C _).le).trans
      (max_le le_rfl (Nat.zero_le _))⟩
    rw [coeff_sub, coeff_map, hp.1, map_one, coeff_C_of_ne_zero hm.ne', sub_zero]
  have hrd : (r.map C).natDegree = r.natDegree := natDegree_map_eq_of_injective C_injective _
  obtain ⟨j, rfl⟩ : ∃ j, d = (r.map C).natDegree + j := ⟨d - r.natDegree, by omega⟩
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hf.1, one_pow, one_mul]
  set ψ := algebraMap k[X] (FractionRing k[X])
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  have hfm : (f.map ψ).natDegree = m := (hf.map ψ).natDegree_eq3
  have hrm : ((r.map C).map ψ).natDegree = (r.map C).natDegree := natDegree_map_eq_of_injective hψ _
  have hcop : IsCoprime (f.map ψ) ((r.map C).map ψ) := by
    have h1 : f.map ψ = p.map (ψ.comp C) - C (ψ (C c * X + C e)) := by
      simp only [f, Polynomial.map_sub, Polynomial.map_map, map_C]
    have h2 : (r.map C).map ψ = r.map (ψ.comp C) := Polynomial.map_map _ _ _
    rw [h1, h2]
    refine isCoprime_sub_transcendental _ p hr fun χ hχ h0 => hχ.ne_zero ?_
    rw [← hom_eval₂, ← comp, map_eq_zero_iff _ hψ] at h0
    have hX : (C c * X + C e).comp (C c⁻¹ * (X - C e)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, sub_add_cancel]
    rw [← comp_X (p := χ), ← hX, ← comp_assoc, h0, zero_comp]
  have := resultant_ne_zero _ _ hcop
  rw [hfm, hrm, resultant_map_map] at this
  exact fun h0 => this (by rw [h0, map_zero])

theorem exists_coordinate_denominator2 {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) {G : (heightControlledRing F H)[X][Y]} (hG : MonicOfDegree n G)
    (hxy : ∀ o, IsPlaneModel (x o) (y o) (G.map (mapRingHom (value2 o)))) {π : (heightControlledRing F H)[X]}
    (hπ : MonicOfDegree m π) {b ρ ρ' : heightControlledRing F H} (hρ : ρ * ρ' = 1) (E : (heightControlledRing F H)[X][Y])
    (hE : ∀ o, aevalAeval (x o) (y o) (E.map (mapRingHom (value2 o))) ≠ 0) :
    ∃ (U : (heightControlledRing F H)[X][Y]) (D : (heightControlledRing F H)[X]), (∀ o, D.map (value2 o) ≠ 0) ∧
      G ∣ U * E - C (D.comp (C ρ' * (π - C b))) := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G E hG.2 le_rfl (Or.inl hn.ne')
  have hr := map_resultant_ne_zero hG hxy E hE
  set r := resultant G E n E.natDegree
  set shiftedPoly : (heightControlledRing F H)[X][X] := π.map C - C (C ρ * X + C b)
  have hMapAux12 : shiftedPoly.natDegree ≤ m :=
    (natDegree_sub_le_of_le (natDegree_map_le.trans hπ.2) (natDegree_C _).le).trans (max_le le_rfl (Nat.zero_le _))
  obtain ⟨a', b', -, -, hab⟩ := exists_mul_add_mul_eq_C_resultant shiftedPoly (r.map C) hMapAux12 natDegree_map_le (Or.inl hm.ne')
  set w : (heightControlledRing F H)[X] := C ρ' * (π - C b)
  set φ : (heightControlledRing F H)[X][X] →+* (heightControlledRing F H)[X] := eval₂RingHom (compRingHom w) X
  have hPhiC : ∀ s : (heightControlledRing F H)[X], φ (s.map C) = s := fun s => by
    have : (compRingHom w).comp C = C := RingHom.ext fun a => by simp
    simp only [φ, coe_eval₂RingHom, eval₂_map, this, eval₂_C_X]
  have hPhiNonneg : ∀ s : (heightControlledRing F H)[X], φ (C s) = s.comp w := fun s => by
    simp [φ]
  have hPhiComp4 : φ shiftedPoly = 0 := by
    have hRhoBound2 : C ρ * C ρ' = (1 : (heightControlledRing F H)[X]) := by rw [← C_mul, hρ, C_1]
    simp only [shiftedPoly, map_sub, hPhiC, hPhiNonneg, add_comp, mul_comp, C_comp, X_comp, w]
    linear_combination (-(π - C b)) * hRhoBound2
  have hcomp : (resultant shiftedPoly (r.map C) m r.natDegree).comp w = r * φ b' := by
    have := congrArg φ hab
    rw [map_add, map_mul, map_mul, hPhiComp4, zero_mul, zero_add, hPhiC, hPhiNonneg] at this
    exact this.symm
  refine ⟨C (φ b') * q, resultant shiftedPoly (r.map C) m r.natDegree, fun o => ?_,
    ⟨-(C (φ b') * p), ?_⟩⟩
  · have hc : value2 o ρ ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul, hρ, map_one])
    have e : (resultant shiftedPoly (r.map C) m r.natDegree).map (value2 o) =
        resultant ((π.map (value2 o)).map C - C (C (value2 o ρ) * X + C (value2 o b)))
          ((r.map (value2 o)).map C) m r.natDegree := by
      rw [← coe_mapRingHom, ← resultant_map_map]
      congr 1
      · simp [shiftedPoly, Polynomial.map_map, mapRingHom_comp_C]
      · simp [Polynomial.map_map, mapRingHom_comp_C]
    rw [e]
    exact resultant_sub_affine_ne_zero hm (hπ.map _) (hr o) natDegree_map_le hc
  · rw [hcomp, C_mul]
    linear_combination (C (φ b')) * hpq

end heightControlledRing

end ArithmeticCore.FrobeniusProjectiveFiltration
