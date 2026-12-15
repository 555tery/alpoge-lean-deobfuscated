/- Reading edition
Bounds polynomial size expressions by four iterations of a growth function and uses
coefficient height nonnegativity in the resulting height estimate.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements
public import P.Consequences.Z.ZeroLocusHomogeneousPowerBound
public import P.Consequences.H.HomogeneousIdealHeightEstimate

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

namespace CoefficientHeightEstimate

section Bounds
variable {G G' : ℕ → ℕ}

private theorem lt_growth (hG : Good G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem iterate_mono_in_count (hG : Good G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_growth hG _).le

private theorem add_le_iterate (hG : Good G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := lt_growth hG (G^[n] b)
    omega

private theorem iterate_le_step_bound (hIndexJ : IteratedLift 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    iterate_mono_in_count hIndexJ.1 g (by have := add_le_iterate hIndexJ.1 g 99; omega)
  have h3 : jump2 G g ≤ G' g := by simpa using hIndexJ.2 g
  exact h2.trans h3

private theorem pow_le_growth (hG : Good G) {x e : ℕ} (he : e ≤ x + 2) : x ^ e ≤ G x :=
  calc x ^ e ≤ (x + 2) ^ e := Nat.pow_le_pow_left (by omega) _
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) he
    _ ≤ G x := hG.2 x

theorem size_bounds_le_four_iterates (hG : Good G) {g n k m N : ℕ} (hn : n ≤ g) (hk : k ≤ g) (hm : m ≤ g)
    (hN : N ≤ (n * m + 1) ^ n) :
    N + m ≤ G^[4] g ∧ (k * (N + m + 1) ^ n + 1) ^ 3 ≤ G^[4] g := by
  have hEstimate12 : G^[4] g = G (G (G (G g))) := rfl
  rw [hEstimate12]
  set t := G g with ht
  set T := G t with hT
  set V := G T with hV
  have hgt : g + 2 ≤ t := by
    have := hG.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have htT : t < T := lt_growth hG t
  have hTAction : T < V := lt_growth hG T
  have hVW : V < G V := lt_growth hG V
  have ha : n * m + 1 ≤ t := by
    have h1 : n * m ≤ g * g := Nat.mul_le_mul hn hm
    have h2 : g * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    omega
  have hUpper7 : N ≤ t ^ t :=
    hN.trans ((Nat.pow_le_pow_left ha n).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hb : N + m + 1 ≤ T := by
    have h1 : t ^ t ≤ (t + 2) ^ t := Nat.pow_le_pow_left (by omega) _
    have h2 : (t + 2) ^ (t + 2) = (t + 2) ^ t * (t + 2) ^ 2 := pow_add _ _ _
    have h3 : 1 ≤ (t + 2) ^ t := Nat.one_le_pow _ _ (by omega)
    have h4 := hG.2 t
    have h5 : (t + 2) ^ t + t + 1 ≤ (t + 2) ^ t * (t + 2) ^ 2 := by
      have hQ : t + 4 ≤ (t + 2) ^ 2 := by nlinarith
      have h6 := Nat.mul_le_mul_left ((t + 2) ^ t) hQ
      have h7 : t ≤ (t + 2) ^ t * t := Nat.le_mul_of_pos_left t h3
      have hMulLe33 : (t + 2) ^ t * (t + 4) = (t + 2) ^ t * t + 4 * (t + 2) ^ t := by ring
      omega
    omega
  have hc : k * (N + m + 1) ^ n + 1 ≤ V := by
    have h1 : (N + m + 1) ^ n ≤ T ^ T :=
      (Nat.pow_le_pow_left hb n).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : k * (N + m + 1) ^ n ≤ T * T ^ T := Nat.mul_le_mul (by omega) h1
    have h4 : T * T ^ T ≤ (T + 2) ^ (T + 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_left (by omega) _
    have h5 : (T + 2) ^ (T + 2) = (T + 2) ^ (T + 1) * (T + 2) := pow_succ _ _
    have h6 : 1 ≤ (T + 2) ^ (T + 1) := Nat.one_le_pow _ _ (by omega)
    have h7 := hG.2 T
    have hMulLe33 : (T + 2) ^ (T + 1) + 1 ≤ (T + 2) ^ (T + 1) * (T + 2) := by
      have hGrowth : (T + 2) ^ (T + 1) * (T + 2) = (T + 2) ^ (T + 1) * T + 2 * (T + 2) ^ (T + 1) := by ring
      omega
    omega
  refine ⟨by omega, ?_⟩
  calc (k * (N + m + 1) ^ n + 1) ^ 3 ≤ V ^ 3 := Nat.pow_le_pow_left hc 3
    _ ≤ G V := pow_le_growth hG (by omega)

end Bounds

theorem coeff_height_nonneg {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : 0 ≤ coeffHeight2 p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

end CoefficientHeightEstimate

open CoefficientHeightEstimate in
theorem height_estimate_of_step_bound : CoefficientHeightEstimate := by
  intro G G' hIndexJ g m F ι κ _ _ _ _ f hcard hf h0 b
  classical
  have hG := hIndexJ.1
  have hS : 0 ≤ ∑ j, coeffHeight2 (f j) + (finrank ℚ F : ℝ) :=
    add_nonneg (Finset.sum_nonneg fun j _ => coeff_height_nonneg _) (Nat.cast_nonneg _)
  have h4 : G^[4] g ≤ G' g := iterate_le_step_bound hIndexJ g (by norm_num)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hC : ∀ k, f k = C ((f k).coeff 0) := fun k =>
      totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hf k).totalDegree_le)
    obtain ⟨k₀, hk₀⟩ : ∃ k, (f k).coeff 0 ≠ 0 := by
      by_contra h
      push_neg at h
      have := congrFun (h0 (fun _ => 1) fun k => by rw [hC k, h k]; simp) b
      simp at this
    set c := (f k₀).coeff 0 with hc
    have hfNeZero : f k₀ = C c := hC k₀
    have h1 : (1 : ℝ) ≤ G' g := by
      have h' : G^[1] g ≤ G^[4] g := iterate_mono_in_count hG g (by norm_num)
      have : g < G' g := (lt_growth hG g).trans_le (h'.trans h4)
      exact_mod_cast (by omega : 1 ≤ G' g)
    refine ⟨0, fun k => if k = k₀ then C c⁻¹ else 0, ?_, fun k => ?_⟩
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, pow_zero]
      rw [hfNeZero, ← C_mul, inv_mul_cancel₀ hk₀, C_1]
    · dsimp only
      split_ifs with hk
      · refine ⟨by simp, ?_⟩
        have hle : logHeight₁ c ≤ coeffHeight2 (f k₀) := by
          unfold coeffHeight2
          rw [hfNeZero, C_apply, support_monomial, if_neg hk₀, Finset.sum_singleton, coeff_monomial, if_pos rfl]
        have hle' : coeffHeight2 (f k₀) ≤ ∑ j, coeffHeight2 (f j) :=
          Finset.single_le_sum (fun j _ => coeff_height_nonneg (f j)) (Finset.mem_univ k₀)
        have hVal2 : coeffHeight2 (C c⁻¹ : MvPolynomial ι F) = logHeight₁ c := by
          unfold coeffHeight2
          rw [C_apply, support_monomial, if_neg (inv_ne_zero hk₀), Finset.sum_singleton, coeff_monomial, if_pos rfl,
            logHeight₁_inv]
        rw [hVal2]
        have hmul := le_mul_of_one_le_left hS h1
        have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
        linarith
      · refine ⟨by simp, ?_⟩
        simp only [coeffHeight2, support_zero, Finset.sum_empty]
        exact mul_nonneg (Nat.cast_nonneg _) hS
  · obtain ⟨N, -, hN, hmem⟩ := exists_X_pow_mem_span_of_only_zero f hm hf h0 b
    have hMem7 : X b ^ (N + m) ∈ Ideal.span (Set.range f) := by
      rw [pow_add]
      exact Ideal.mul_mem_right _ _ hmem
    obtain ⟨a, ha, hab⟩ := exists_homog_repr_coeffHeight_le f hf (by omega : m ≤ N + m) b hMem7
    obtain ⟨hb1, hb2⟩ := size_bounds_le_four_iterates (g := g) (n := Fintype.card ι) (k := Fintype.card κ) (m :=
        m) (N := N) hG (by omega) (by omega) (by omega) hN
    refine ⟨N + m, a, ha, fun k => ⟨(hab k).1.totalDegree_le.trans (by omega), (hab k).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb2.trans h4) hS

end ArithmeticResults.LogCotangent2
