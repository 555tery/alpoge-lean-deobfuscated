/- Reading edition
Bounds the common rational zeros of an irreducible bivariate polynomial and a polynomial
it does not divide by 2r³, splitting by whether it is constant in the second variable and
using fibre root counts.
-/

module
public import P.Arithmetic.C.CurveCountingInputStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial

namespace CommonZeroCubicBound

theorem encard_le_mul_of_fibre_root_counts (S : Set (ℚ × ℚ)) (P : ℚ[X]) (Q : ℚ → ℚ[X]) (a b : ℕ) (hP : P ≠ 0)
    (hPa : P.natDegree ≤ a) (hQ : ∀ x, P.eval x = 0 → Q x ≠ 0) (hQb : ∀ x, (Q x).natDegree ≤ b)
    (hS : ∀ p ∈ S, P.eval p.1 = 0 ∧ (Q p.1).eval p.2 = 0) : S.encard ≤ (a * b : ℕ) := by
  classical
  let T : Finset (ℚ × ℚ) := P.roots.toFinset.biUnion fun x => (Q x).roots.toFinset.image fun y => (x, y)
  have hST : S ⊆ T := by
    intro p hp
    obtain ⟨h1, h2⟩ := hS p hp
    simp only [T, Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_coe,
      Multiset.mem_toFinset]
    refine ⟨p.1, (mem_roots hP).2 h1, p.2, (mem_roots (hQ _ h1)).2 h2, rfl⟩
  have hT : T.card ≤ a * b := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ x ∈ P.roots.toFinset, ((Q x).roots.toFinset.image fun y => (x, y)).card
        ≤ ∑ _x ∈ P.roots.toFinset, b := Finset.sum_le_sum fun x _ =>
          Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hQb x)))
      _ = P.roots.toFinset.card * b := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ a * b := Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hPa))
  calc S.encard ≤ (T : Set (ℚ × ℚ)).encard := Set.encard_le_encard hST
    _ = T.card := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ (a * b : ℕ) := by exact_mod_cast hT

theorem nat_degree_coeff_le_of_total_degree_le {G : ℚ[X][X]} {r : ℕ} (hG : totalDegreeLe G r) (i : ℕ) : (G.coeff i).natDegree ≤ r :=
  natDegree_le_iff_coeff_eq_zero.2 fun j hj => hG i j (by omega)

theorem natDegree_le2 {G : ℚ[X][X]} {r : ℕ} (hG : totalDegreeLe G r) : G.natDegree ≤ r :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => Polynomial.ext fun j => by
    rw [coeff_zero]; exact hG i j (by omega)

theorem C_X_sub_C_dvd_of_map_eval_eq_zero {G : ℚ[X][X]} {x : ℚ} (h : G.map (evalRingHom x) = 0) : C (X - C x) ∣ G := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [dvd_iff_isRoot]
  have := congrArg (fun q => q.coeff i) h
  simpa [coeff_map] using this

theorem map_eval_ne_zero_of_irreducible2 {G : ℚ[X][X]} (hG : Irreducible G) (h0 : G.natDegree ≠ 0) (x : ℚ) :
    G.map (evalRingHom x) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := C_X_sub_C_dvd_of_map_eval_eq_zero h
  rcases hG.isUnit_or_isUnit hk with hu | hu
  · exact not_isUnit_X_sub_C x (isUnit_C.1 hu)
  · apply h0
    rw [hk]
    exact Nat.le_zero.1 ((natDegree_C_mul_le _ _).trans (natDegree_eq_zero_of_isUnit hu).le)

theorem nat_degree_det_le4 {k r : ℕ} (M : Matrix (Fin k) (Fin k) ℚ[X]) (h : ∀ i j, (M i j).natDegree ≤ r) :
    M.det.natDegree ≤ k * r := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, r := Finset.sum_le_sum fun i _ => h _ _
    _ = k * r := by simp

theorem nat_degree_resultant_le5 {f g : ℚ[X][X]} {r : ℕ} (m n : ℕ) (hf : ∀ i, (f.coeff i).natDegree ≤ r)
    (hg : ∀ i, (g.coeff i).natDegree ≤ r) : (resultant f g m n).natDegree ≤ (m + n) * r := by
  refine nat_degree_det_le4 _ fun i j => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> simp [hg]
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> simp [hf]

theorem common_zeros_card_le_of_natDegree_zero {r : ℕ} {G H : ℚ[X][X]} (hG : Irreducible G) (hGH : ¬ G ∣ H)
    (hGBound3 : totalDegreeLe G r) (hHBound : totalDegreeLe H r) (h0 : G.natDegree = 0) :
    {p : ℚ × ℚ | G.evalEval p.1 p.2 = 0 ∧ H.evalEval p.1 p.2 = 0}.encard ≤ (r * r : ℕ) := by
  have hGAux8 : G = C (G.coeff 0) := eq_C_of_natDegree_eq_zero h0
  have hg : G.coeff 0 ≠ 0 := fun h => hG.ne_zero (by rw [hGAux8, h, C_0])
  refine encard_le_mul_of_fibre_root_counts _ (G.coeff 0) (fun x => H.map (evalRingHom x)) r r hg
      (nat_degree_coeff_le_of_total_degree_le hGBound3 0)
    (fun x hx hH => hGH ?_) (fun x => (natDegree_map_le).trans (natDegree_le2 hHBound)) ?_
  · obtain ⟨u, hu⟩ := (dvd_iff_isRoot).2 hx
    have hk : G = C (X - C x) * C u := by rw [hGAux8, hu, C_mul]
    rcases hG.isUnit_or_isUnit hk with h | h
    · exact absurd (isUnit_C.1 h) (not_isUnit_X_sub_C x)
    · exact (h.dvd_mul_right.1 (hk ▸ dvd_rfl)).trans (C_X_sub_C_dvd_of_map_eval_eq_zero hH)
  · rintro ⟨x, y⟩ ⟨h1, h2⟩
    refine ⟨?_, by rwa [map_evalRingHom_eval]⟩
    rwa [hGAux8, evalEval_C] at h1

theorem common_zeros_card_le_of_natDegree_ne_zero {r : ℕ} {G H : ℚ[X][X]} (hG : Irreducible G) (hGH : ¬ G ∣ H)
    (hGBound3 : totalDegreeLe G r) (hHBound : totalDegreeLe H r) (h0 : G.natDegree ≠ 0) :
    {p : ℚ × ℚ | G.evalEval p.1 p.2 = 0 ∧ H.evalEval p.1 p.2 = 0}.encard ≤ (2 * r ^ 2 * r : ℕ) := by
  let K := FractionRing ℚ[X]
  have hinj : Function.Injective (algebraMap ℚ[X] K) := IsFractionRing.injective ℚ[X] K
  have hprim : G.IsPrimitive := hG.isPrimitive h0
  have hcop : IsCoprime (G.map (algebraMap ℚ[X] K)) (H.map (algebraMap ℚ[X] K)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map.1 hG).coprime_iff_not_dvd.2
      fun h => hGH (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hR : resultant G H ≠ 0 := by
    intro h
    apply resultant_ne_zero _ _ hcop
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, resultant_map_map, h, map_zero]
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G H le_rfl le_rfl (Or.inl h0)
  refine encard_le_mul_of_fibre_root_counts _ (resultant G H) (fun x => G.map (evalRingHom x)) (2 * r ^ 2) r hR ?_
    (fun x _ => map_eval_ne_zero_of_irreducible2 hG h0 x) (fun x => (natDegree_map_le).trans (natDegree_le2 hGBound3)) ?_
  · refine (nat_degree_resultant_le5 _ _ (nat_degree_coeff_le_of_total_degree_le hGBound3)
      (nat_degree_coeff_le_of_total_degree_le hHBound)).trans ?_
    have := Nat.mul_le_mul_right r (Nat.add_le_add (natDegree_le2 hGBound3) (natDegree_le2 hHBound))
    nlinarith
  · rintro ⟨x, y⟩ ⟨h1, h2⟩
    refine ⟨?_, by rwa [map_evalRingHom_eval]⟩
    have := congrArg (evalEval x y) hpq
    rwa [evalEval_add, evalEval_mul, evalEval_mul, h1, h2, zero_mul, zero_mul, add_zero, evalEval_C, eq_comm] at this

end CommonZeroCubicBound

open CommonZeroCubicBound in
theorem common_zero_bound_holds : CommonZeroCubicBound := by
  intro r G H hG hGH hGBound3 hHBound
  by_cases h0 : G.natDegree = 0
  · refine (common_zeros_card_le_of_natDegree_zero hG hGH hGBound3 hHBound h0).trans ?_
    have : r * r ≤ 2 * r ^ 3 := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp
      · nlinarith
    exact_mod_cast this
  · refine (common_zeros_card_le_of_natDegree_ne_zero hG hGH hGBound3 hHBound h0).trans ?_
    exact_mod_cast (by ring : 2 * r ^ 2 * r = 2 * r ^ 3).le

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
