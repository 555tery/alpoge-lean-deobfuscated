/- Reading edition
Defines perturbed filtration generators of pole orders 4g+1 and 4g, verifies their ring
membership, monic poles, and base-change equivariance, and shows the normalized partial
derivative of a monic pair relation has a monic pole.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.S.StandardFiltrationRing

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.PerturbedPoleGenerators

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def perturbedPoleOdd (C : SaturatedFiltration R g) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g + 1) + ∑ j, ((t j : ℕ) : R) • C.f j

def perturbedPoleEven (C : SaturatedFiltration R g) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : R⸨X⸩ :=
  C.f (4 * g) + ∑ j, ((u j : ℕ) : R) • C.f j

private theorem f_mem_ring (C : SaturatedFiltration R g) (j : ℕ) : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩

theorem perturbedPoleOdd_mem_ring {C : SaturatedFiltration R g} {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) : perturbedPoleOdd C t ∈ C.ring :=
  C.ring.add_mem (f_mem_ring C _) (C.ring.sum_mem fun _ _ => smul_mem_laurent_subalgebra _ _ (f_mem_ring C _))

theorem perturbedPoleEven_mem_ring {C : SaturatedFiltration R g} {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) : perturbedPoleEven C u ∈ C.ring :=
  C.ring.add_mem (f_mem_ring C _) (C.ring.sum_mem fun _ _ => smul_mem_laurent_subalgebra _ _ (f_mem_ring C _))

private theorem isMonicPole_add_sum_lower {k : ℕ} {ι : Type} (s : Finset ι) (c : ι → R) (h : ι → R⸨X⸩) {x : R⸨X⸩}
    (hx : IsMonicPole k x) (hh : ∀ i ∈ s, ∀ n ≤ -(k : ℤ), (h i).coeff n = 0) :
    IsMonicPole k (x + ∑ i ∈ s, c i • h i) := by
  have key : ∀ n ≤ -(k : ℤ), (∑ i ∈ s, c i • h i).coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [HahnSeries.coeff_smul, hh i hi n hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_add, hx.1, key _ le_rfl, add_zero]
  · rw [HahnSeries.coeff_add, hx.2 n hn, key _ hn.le, add_zero]

private theorem coeff_f_eq_zero_of_lt_of_le_neg {C : SaturatedFiltration R g} (hC : C.IsStandard) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [StandardFiltrationRing.basis_coeff_neg_nongap hC (StandardFiltrationRing.not_mem_gaps_of_two_genus_le hC (by omega))]
  split_ifs with h
  · omega
  · rfl

theorem perturbedPoleOdd_isMonicPole {C : SaturatedFiltration R g} (hC : C.IsStandard) {N : ℕ} (t : Fin (4 * g + 1) → Fin (N + 1)) :
    IsMonicPole (4 * g + 1) (perturbedPoleOdd C t) :=
  isMonicPole_add_sum_lower _ _ (fun j : Fin (4 * g + 1) => C.f j) (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC (by omega))
    fun j _ => coeff_f_eq_zero_of_lt_of_le_neg hC (by omega) j.2

theorem perturbedPoleEven_isMonicPole {C : SaturatedFiltration R g} (hC : C.IsStandard) {N : ℕ} (u : Fin (4 * g) → Fin (N + 1)) :
    IsMonicPole (4 * g) (perturbedPoleEven C u) :=
  isMonicPole_add_sum_lower _ _ (fun j : Fin (4 * g) => C.f j) (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC (by omega))
    fun j _ => coeff_f_eq_zero_of_lt_of_le_neg hC (by omega) j.2

theorem map_perturbedPoleOdd {R' : Type} [CommRing R'] (ρ : R →+* R') (C : SaturatedFiltration R g) {N : ℕ}
    (t : Fin (4 * g + 1) → Fin (N + 1)) : (perturbedPoleOdd C t).map ρ = perturbedPoleOdd (C.map ρ) t := by
  rw [← BaseChange.laurent_base_change_apply, perturbedPoleOdd, perturbedPoleOdd, map_add, map_sum]
  simp only [BaseChange.laurent_base_change_apply, BaseChange.map_smul7, map_natCast]
  rfl

theorem map_perturbedPoleEven {R' : Type} [CommRing R'] (ρ : R →+* R') (C : SaturatedFiltration R g) {N : ℕ}
    (u : Fin (4 * g) → Fin (N + 1)) : (perturbedPoleEven C u).map ρ = perturbedPoleEven (C.map ρ) u := by
  rw [← BaseChange.laurent_base_change_apply, perturbedPoleEven, perturbedPoleEven, map_add, map_sum]
  simp only [BaseChange.laurent_base_change_apply, BaseChange.map_smul7, map_natCast]
  rfl

theorem map_aeval_bivariate {R' : Type} [CommRing R'] (ρ : R →+* R') (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩) :
    (MvPolynomial.aeval ![y, z] P).map ρ = MvPolynomial.aeval ![y.map ρ, z.map ρ] (MvPolynomial.map ρ P) := by
  have h : (BaseChange.mapRingHom3 ρ).comp (MvPolynomial.aeval ![y, z]).toRingHom =
      (MvPolynomial.aeval ![y.map ρ, z.map ρ]).toRingHom.comp (MvPolynomial.map ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [BaseChange.laurent_base_change_apply, algebraMap_eq_single_zero, BaseChange.map_single2]
    · intro i
      fin_cases i <;> simp [BaseChange.laurent_base_change_apply]
  exact RingHom.congr_fun h P

theorem is_monic_pair_relation_map {R' : Type} [CommRing R'] (ρ : R →+* R') {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hF : IsMonicPairRelation a b y z F) :
    IsMonicPairRelation a b (y.map ρ) (z.map ρ) (MvPolynomial.map ρ F) := by
  refine ⟨?_, fun m hm => hF.2 m ?_⟩
  · rw [← map_aeval_bivariate, hF.1]
    ext n
    simp
  · have : MvPolynomial.map ρ F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b =
        MvPolynomial.map ρ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b) := by simp
    rw [this] at hm
    exact MvPolynomial.support_map_subset _ _ hm


private theorem is_monic_pole_pow3 {a : ℕ} {y : R⸨X⸩} (hy : IsMonicPole a y) (p : ℕ) : IsMonicPole (p * a) (y ^ p) := by
  induction p with
  | zero =>
    refine ⟨by simp [HahnSeries.coeff_one], fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | rfl | omega
  | succ p ih =>
    rw [pow_succ, show (p + 1) * a = p * a + a by ring]
    exact StandardFiltrationRing.is_monic_pole_mul5 ih hy

private theorem aeval_coeff_eq_zero_of_weight_lt {a b W : ℕ} {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z)
    (Q : MvPolynomial (Fin 2) R) (hQ : ∀ m ∈ Q.support, m 0 * a + m 1 * b < W) :
    ∀ n ≤ -(W : ℤ), (MvPolynomial.aeval ![y, z] Q).coeff n = 0 := by
  intro n hn
  conv_lhs => rw [Q.as_sum, map_sum]
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hw := hQ m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [algebraMap_eq_single_zero, HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul,
    (StandardFiltrationRing.is_monic_pole_mul5 (is_monic_pole_pow3 hy (m 0)) (is_monic_pole_pow3 hz (m 1))).2 n (by push_cast; omega),
    smul_zero]

theorem isMonicPole_scaled_pderiv_snd {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} (ha : 0 < a)
    (hu : IsUnit (a : R)) (hy : IsMonicPole a y) (hz : IsMonicPole b z) (hF : IsMonicPairRelation a b y z F) :
    IsMonicPole ((a - 1) * b) ((↑hu.unit⁻¹ : R) • MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F)) := by
  classical
  set G := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hG
  have hFG : F = G + MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b := by rw [hG]; ring
  have hDLeG : ∀ n ≤ -(((a - 1) * b : ℕ) : ℤ),
      (MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G)).coeff n = 0 := by
    intro n hn
    conv_lhs => rw [G.as_sum, map_sum, map_sum]
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hw := hF.2 m hm
    rw [MvPolynomial.pderiv_monomial]
    by_cases h1 : m 1 = 0
    · simp [h1]
    refine aeval_coeff_eq_zero_of_weight_lt hy hz _ (fun m' hm' => ?_) n hn
    rw [MvPolynomial.support_monomial] at hm'
    split_ifs at hm'
    · simp at hm'
    rw [Finset.mem_singleton] at hm'
    subst hm'
    have h0 : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = m 0 := by simp
    have hFirst : (m - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = m 1 - 1 := by simp
    rw [h0, hFirst]
    have e1 : (m 1 - 1) * b + b = m 1 * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]
    have e2 : (a - 1) * b + b = a * b := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
    have := hw
    generalize (m 1 - 1) * b = P at e1 ⊢
    generalize (a - 1) * b = Q at e2 ⊢
    generalize m 1 * b = P' at e1 this
    generalize a * b = Q' at e2 this
    omega
  have hpd : MvPolynomial.pderiv 1 F = MvPolynomial.pderiv 1 G + a • MvPolynomial.X 1 ^ (a - 1) := by
    rw [hFG, map_sub, map_add, Derivation.leibniz_pow, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have hza := is_monic_pole_pow3 hz (a - 1)
  have hRealization : MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) =
      MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 G) + a • z ^ (a - 1) := by
    rw [hpd, map_add, map_nsmul, map_pow, MvPolynomial.aeval_X]
    simp
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, hRealization, HahnSeries.coeff_add, hDLeG _ le_rfl, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.1,
      zero_add, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact hu.val_inv_mul
  · rw [HahnSeries.coeff_smul, hRealization, HahnSeries.coeff_add, hDLeG _ hn.le, HahnSeries.coeff_nsmul, Pi.smul_apply, hza.2 n hn]
    simp

end ArithmeticCore.MilnorWood2.Genus2.PerturbedPoleGenerators
