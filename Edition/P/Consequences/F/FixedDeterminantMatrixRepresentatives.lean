/- Reading edition
Constructs unique upper triangular representatives modulo right multiplication by SL2(ℤ),
proves invariance of representative sums, and establishes transformation laws for their
inverse fractional linear maps.
-/

module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix
open scoped MatrixGroups

def triangularRepIndices (M : ℕ) : Finset (ℕ × ℕ) :=
  (M.divisors ×ˢ Finset.range M).filter fun x => x.2 < x.1

def triangularRep (M : ℕ) (x : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.1 : ℤ), (x.2 : ℤ); 0, ((M / x.1 : ℕ) : ℤ)]

private theorem mem_triangular_rep_indices {M : ℕ} {x : ℕ × ℕ} :
    x ∈ triangularRepIndices M ↔ x.1 ∣ M ∧ M ≠ 0 ∧ x.2 < M ∧ x.2 < x.1 := by
  simp [triangularRepIndices, Nat.mem_divisors, and_assoc]

theorem triangular_rep_det {M : ℕ} {x : ℕ × ℕ} (hx : x ∈ triangularRepIndices M) : (triangularRep M x).det = M := by
  obtain ⟨hdvd, -, -, -⟩ := mem_triangular_rep_indices.mp hx
  rw [triangularRep, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero]
  exact_mod_cast Nat.mul_div_cancel' hdvd

theorem exists_triangular_rep_mul_sl {M : ℕ} (hM : 0 < M) (Z : Matrix (Fin 2) (Fin 2) ℤ) (hDataZ : Z.det = M) :
    ∃ x ∈ triangularRepIndices M, ∃ γ : SL(2, ℤ), Z = triangularRep M x * γ.1 := by
  have hDetAux4 : Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 = M := by rw [← hDataZ, Matrix.det_fin_two]
  have hBezout := Int.gcd_eq_gcd_ab (Z 1 0) (Z 1 1)
  obtain ⟨c', hc'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 0 := Int.gcd_dvd_left ..
  obtain ⟨d', hd'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 1 := Int.gcd_dvd_right ..
  have hg0 : (0 : ℤ) ≤ ((Z 1 0).gcd (Z 1 1) : ℤ) := Int.natCast_nonneg _
  generalize ((Z 1 0).gcd (Z 1 1) : ℤ) = g at hBezout hc' hd' hg0
  generalize Int.gcdA (Z 1 0) (Z 1 1) = A at hBezout
  generalize Int.gcdB (Z 1 0) (Z 1 1) = B at hBezout
  have hMFactor : (M : ℤ) = (Z 0 0 * d' - Z 0 1 * c') * g := by
    rw [← hDetAux4, hc', hd']
    ring
  have hMPos : (0 : ℤ) < M := by exact_mod_cast hM
  have hg : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hMFactor
      omega
  have ha : 0 < Z 0 0 * d' - Z 0 1 * c' := by nlinarith
  generalize haDef : Z 0 0 * d' - Z 0 1 * c' = a at hMFactor ha
  have hunit : c' * A + d' * B = 1 := by
    have h1 : g * (c' * A + d' * B) = g * 1 := by rw [hc', hd'] at hBezout; linear_combination -hBezout
    exact mul_left_cancel₀ hg.ne' h1
  set b : ℤ := Z 0 0 * A + Z 0 1 * B with hb
  set k : ℤ := -(b / a) with hk
  let S : SL(2, ℤ) := ⟨!![d', A + d' * k; -c', B - c' * k], by
    rw [Matrix.det_fin_two_of]
    linear_combination hunit⟩
  have hr0 : 0 ≤ b % a := Int.emod_nonneg _ ha.ne'
  have hr1 : b % a < a := Int.emod_lt_of_pos _ ha
  have haM : a ≤ M := by nlinarith
  have hMDivEq : ((M / a.toNat : ℕ) : ℤ) = g := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, hMFactor]
      exact_mod_cast this.symm
    rw [hM', Nat.mul_div_cancel_left _ (by omega)]
    exact Int.toNat_of_nonneg hg.le
  have hmem : (a.toNat, (b % a).toNat) ∈ triangularRepIndices M := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, hMFactor]
      exact_mod_cast this.symm
    refine mem_triangular_rep_indices.mpr ⟨⟨g.toNat, hM'⟩, hM.ne', ?_, ?_⟩ <;> simp only <;> omega
  have hH : triangularRep M (a.toNat, (b % a).toNat) = !![a, b % a; 0, g] := by
    rw [triangularRep]
    simp only [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hr0, hMDivEq]
  have hZS : Z * S.1 = triangularRep M (a.toNat, (b % a).toNat) := by
    rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two, Int.emod_def]
    · linear_combination haDef
    · linear_combination -hb + k * haDef + a * hk
    · linear_combination d' * hc' - c' * hd'
    · linear_combination -hBezout + k * (d' * hc' - c' * hd')
  refine ⟨_, hmem, S⁻¹, ?_⟩
  rw [← hZS, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]

theorem triangular_rep_index_unique {M : ℕ} {x y : ℕ × ℕ} (hx : x ∈ triangularRepIndices M) (hy : y ∈ triangularRepIndices M)
    (γ : SL(2, ℤ)) (h : triangularRep M x * γ.1 = triangularRep M y) : x = y := by
  obtain ⟨hxd, hMBound, hxBound8, hxAux10⟩ := mem_triangular_rep_indices.mp hx
  obtain ⟨hyStep, -, hyBound12, hyAux10⟩ := mem_triangular_rep_indices.mp hy
  have hex : 0 < M / x.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hMBound) hxd) (by omega)
  have hLoc5 : 0 < M / y.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hMBound) hyStep) (by omega)
  have hDetAux4 : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.2
  have hTopLeft := congrFun (congrFun h 0) 0
  have hEntry01 := congrFun (congrFun h 0) 1
  have hEntry2 := congrFun (congrFun h 1) 0
  have hPowEq := congrFun (congrFun h 1) 1
  simp only [triangularRep, Int.natCast_ediv, Fin.isValue, Matrix.mul_apply, of_apply, cons_val',
    cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one, zero_mul, zero_add,
    mul_eq_zero] at hTopLeft hEntry01 hEntry2 hPowEq
  have hex' : (0 : ℤ) < (M : ℤ) / (x.1 : ℤ) := by exact_mod_cast hex
  have hMDivPos : (0 : ℤ) < (M : ℤ) / (y.1 : ℤ) := by exact_mod_cast hLoc5
  have hr : γ.1 1 0 = 0 := hEntry2.resolve_left hex'.ne'
  rw [hr, mul_zero, sub_zero] at hDetAux4
  rw [hr, mul_zero, add_zero] at hTopLeft
  have hs : 0 < γ.1 1 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hp : 0 < γ.1 0 0 := by nlinarith
  have hs1 : γ.1 1 1 = 1 := by nlinarith
  have hp1 : γ.1 0 0 = 1 := by nlinarith
  rw [hp1, mul_one] at hTopLeft
  rw [hs1, mul_one] at hEntry01
  have h21 : (x.2 : ℤ) < x.1 := by exact_mod_cast hxAux10
  have hStrictLt2 : (y.2 : ℤ) < y.1 := by exact_mod_cast hyAux10
  have hxTwo2 : (0 : ℤ) ≤ x.2 := Int.natCast_nonneg _
  have hyTwo : (0 : ℤ) ≤ y.2 := Int.natCast_nonneg _
  have hq : γ.1 0 1 = 0 := by
    rcases lt_trichotomy (γ.1 0 1) 0 with hq | hq | hq
    · nlinarith
    · exact hq
    · nlinarith
  rw [hq, mul_zero, zero_add] at hEntry01
  exact Prod.ext (by exact_mod_cast hTopLeft) (by exact_mod_cast hEntry01)

private noncomputable def chooseTriangularIndex (M : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℤ) : ℕ × ℕ :=
  Classical.epsilon fun x => x ∈ triangularRepIndices M ∧ ∃ γ : SL(2, ℤ), Z = triangularRep M x * γ.1

private theorem choose_triangular_index_spec {M : ℕ} (hM : 0 < M) {Z : Matrix (Fin 2) (Fin 2) ℤ}
    (hDataZ : Z.det = M) :
    chooseTriangularIndex M Z ∈ triangularRepIndices M ∧ ∃ γ : SL(2, ℤ), Z = triangularRep M (chooseTriangularIndex M Z) * γ.1 := by
  obtain ⟨x, hx, γ, h⟩ := exists_triangular_rep_mul_sl hM Z hDataZ
  exact Classical.epsilon_spec (p := fun x => x ∈ triangularRepIndices M ∧ ∃ γ : SL(2, ℤ),
    Z = triangularRep M x * γ.1) ⟨x, hx, γ, h⟩

private theorem choose_index_inv_mul_choose_index {M : ℕ} (hM : 0 < M) (g : SL(2, ℤ)) {x : ℕ × ℕ}
    (hx : x ∈ triangularRepIndices M) :
    chooseTriangularIndex M (g⁻¹.1 * triangularRep M (chooseTriangularIndex M (g.1 * triangularRep M x))) = x := by
  obtain ⟨hy, hGammaAux5, h1⟩ := choose_triangular_index_spec hM (Z := g.1 * triangularRep M x)
    (by rw [Matrix.det_mul, g.2, one_mul, triangular_rep_det hx])
  generalize chooseTriangularIndex M (g.1 * triangularRep M x) = y at hy h1 ⊢
  obtain ⟨hz, invGamma, h2⟩ := choose_triangular_index_spec hM (Z := g⁻¹.1 * triangularRep M y)
    (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, triangular_rep_det hy])
  generalize chooseTriangularIndex M (g⁻¹.1 * triangularRep M y) = z at hz h2 ⊢
  apply triangular_rep_index_unique hz hx (invGamma * hGammaAux5)
  calc triangularRep M z * (invGamma * hGammaAux5).1 = triangularRep M z * invGamma.1 * hGammaAux5.1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = g⁻¹.1 * (triangularRep M y * hGammaAux5.1) := by rw [← h2, Matrix.mul_assoc]
    _ = triangularRep M x := by
        rw [← h1, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

theorem sum_triangular_reps_left_invariant {β : Type*} [AddCommMonoid β] {M : ℕ} (hM : 0 < M)
    (Φ : Matrix (Fin 2) (Fin 2) ℤ → β)
    (hΦ : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ, Z.det = M → ∀ γ : SL(2, ℤ), Φ (Z * γ.1) = Φ Z)
    (g : SL(2, ℤ)) :
    ∑ x ∈ triangularRepIndices M, Φ (g.1 * triangularRep M x) = ∑ x ∈ triangularRepIndices M, Φ (triangularRep M x) := by
  refine Finset.sum_nbij' (fun x => chooseTriangularIndex M (g.1 * triangularRep M x))
    (fun y => chooseTriangularIndex M (g⁻¹.1 * triangularRep M y)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (choose_triangular_index_spec hM (by rw [Matrix.det_mul, g.2, one_mul, triangular_rep_det hx])).1
  · intro y hy
    exact (choose_triangular_index_spec hM (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, triangular_rep_det hy])).1
  · intro x hx
    exact choose_index_inv_mul_choose_index hM g hx
  · intro y hy
    have := choose_index_inv_mul_choose_index hM g⁻¹ hy
    rwa [inv_inv] at this
  · intro x hx
    obtain ⟨hy, γ, h⟩ := choose_triangular_index_spec hM (Z := g.1 * triangularRep M x)
      (by rw [Matrix.det_mul, g.2, one_mul, triangular_rep_det hx])
    exact (congrArg Φ h).trans (hΦ _ (triangular_rep_det hy) γ)

noncomputable def inverseMobius (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℍ :=
  ofComplex (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ))

private theorem int_linear_form_ne_zero {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) (τ : ℍ) : (u : ℂ) * τ + v ≠ 0 := by
  intro h0
  have hMapAux4 := congrArg Complex.im h0
  have hTailBound := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at hMapAux4 hTailBound
  have hu : (u : ℝ) = 0 := by
    rcases mul_eq_zero.mp hMapAux4 with h1 | h1
    · exact h1
    · exact absurd h1 τ.im_pos.ne'
  rw [hu, zero_mul, zero_add] at hTailBound
  have hu' : u = 0 := by exact_mod_cast hu
  have hv' : v = 0 := by exact_mod_cast hTailBound
  rcases h with h | h <;> contradiction

private theorem inverse_mobius_denom_ne_zero {Z : Matrix (Fin 2) (Fin 2) ℤ} (hDataZ : Z.det ≠ 0) (τ : ℍ) :
    (Z 0 0 : ℂ) - Z 1 0 * τ ≠ 0 := by
  have h : -Z 1 0 ≠ 0 ∨ Z 0 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hDataZ
    rw [Matrix.det_fin_two, neg_eq_zero.mp hc.1, hc.2]
    ring
  have := int_linear_form_ne_zero h τ
  push_cast at this
  convert this using 1
  ring

private theorem inverse_mobius_im (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im =
      (Z.det : ℝ) * τ.im / Complex.normSq ((Z 0 0 : ℂ) - Z 1 0 * τ) := by
  rw [Complex.div_im, Matrix.det_fin_two]
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero]
  push_cast
  rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  ring

theorem coe_inverse_mobius {Z : Matrix (Fin 2) (Fin 2) ℤ} (hDataZ : 0 < Z.det) (τ : ℍ) :
    (inverseMobius Z τ : ℂ) = ((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ) := by
  have hMapAux4 : 0 < (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im := by
    rw [inverse_mobius_im]
    have hd : (0 : ℝ) < Z.det := by exact_mod_cast hDataZ
    exact div_pos (mul_pos hd τ.im_pos) (Complex.normSq_pos.mpr (inverse_mobius_denom_ne_zero hDataZ.ne' τ))
  rw [inverseMobius, ofComplex_apply_of_im_pos hMapAux4]

private theorem mobius_div_clear_denom (N D p q r s : ℂ) (hD : D ≠ 0) :
    (p * (N / D) + q) / (r * (N / D) + s) = (p * N + q * D) / (r * N + s * D) := by
  rw [show p * (N / D) + q = (p * N + q * D) / D by field_simp,
    show r * (N / D) + s = (r * N + s * D) / D by field_simp, div_div_div_cancel_right₀ hD]

private theorem inverse_mobius_div_clear_denom (N D a b c d : ℂ) (hD : D ≠ 0) :
    (d * (N / D) - b) / (a - c * (N / D)) = (d * N - b * D) / (a * D - c * N) := by
  rw [show d * (N / D) - b = (d * N - b * D) / D by field_simp,
    show a - c * (N / D) = (a * D - c * N) / D by field_simp, div_div_div_cancel_right₀ hD]

theorem inverse_mobius_mul_sl_right {Z : Matrix (Fin 2) (Fin 2) ℤ} (hDataZ : 0 < Z.det) (γ : SL(2, ℤ)) (τ : ℍ) :
    inverseMobius (Z * γ.1) τ = γ⁻¹ • inverseMobius Z τ := by
  have hDetAux4 : 0 < (Z * γ.1).det := by rw [Matrix.det_mul, γ.2, mul_one]; exact hDataZ
  apply UpperHalfPlane.ext
  rw [coe_inverse_mobius hDetAux4, coe_specialLinearGroup_apply, coe_inverse_mobius hDataZ,
    mobius_div_clear_denom _ _ _ _ _ _ (inverse_mobius_denom_ne_zero hDataZ.ne' τ), Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  congr 1 <;> ring

theorem inverse_mobius_mul_sl_left {Z : Matrix (Fin 2) (Fin 2) ℤ} (hDataZ : 0 < Z.det) (g : SL(2, ℤ)) (τ : ℍ) :
    inverseMobius (g.1 * Z) (g • τ) = inverseMobius Z τ := by
  have hDetAux4 : 0 < (g.1 * Z).det := by rw [Matrix.det_mul, g.2, one_mul]; exact hDataZ
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have hD : (g.1 1 0 : ℂ) * τ + g.1 1 1 ≠ 0 := by
    refine int_linear_form_ne_zero ?_ τ
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hg
    simp at hg
  apply UpperHalfPlane.ext
  rw [coe_inverse_mobius hDetAux4, coe_specialLinearGroup_apply, coe_inverse_mobius hDataZ]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [inverse_mobius_div_clear_denom _ _ _ _ _ _ hD]
  have hgAux6 : (g.1 0 0 : ℂ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by exact_mod_cast hg
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  congr 1
  · linear_combination ((Z 1 1 : ℂ) * τ - Z 0 1) * hgAux6
  · linear_combination ((Z 0 0 : ℂ) - Z 1 0 * τ) * hgAux6

end ArithmeticResults
