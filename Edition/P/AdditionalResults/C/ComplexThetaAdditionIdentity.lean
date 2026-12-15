/- Reading edition
Expands finite products of complex theta series, proves involution invariance of their
quadratic exponents and finite character orthogonality, deduces the abstract theta axioms
for admissible complex matrices, and transfers those axioms across ring homomorphisms.
-/

import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.T.ThetaAnalyticityAndTranslations

namespace Torsion5

open Matrix MvPolynomial Transcendence.K
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}
namespace ComplexThetaFormula

theorem tsum_prod_eq_prod_tsum3 {Z : Type} (R : ℕ) (f : Fin R → Z → ℂ) (h : ∀ i, Summable fun l => ‖f i l‖) :
    (Summable fun L : Fin R → Z => ‖∏ i, f i (L i)‖) ∧
      ∑' L : Fin R → Z, ∏ i, f i (L i) = ∏ i, ∑' l, f i l := by
  induction R with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ R ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    have e : ∀ t : Z × (Fin R → Z), ∏ i, f i (Fin.consEquiv (fun _ => Z) t i) =
        f 0 t.1 * ∏ i : Fin R, f i.succ (t.2 i) := fun t => Fin.prod_univ_succ _
    constructor
    · refine (Fin.consEquiv fun _ => Z).summable_iff.1 ?_
      simp only [Function.comp_def, e]
      exact Summable.mul_norm (f := f 0) (g := fun L : Fin R → Z => ∏ i : Fin R, f i.succ (L i))
        (h 0) a
    · rw [← (Fin.consEquiv fun _ => Z).tsum_eq, Fin.prod_univ_succ, ← b]
      simp only [e]
      exact (tsum_mul_tsum_of_summable_norm (f := f 0)
        (g := fun L : Fin R → Z => ∏ i : Fin R, f i.succ (L i)) (h 0) a).symm

def thetaPhase (Ω : Matrix n n ℂ) (m y x : n → ℂ) : ℂ := m ⬝ᵥ Ω *ᵥ m + 2 * m ⬝ᵥ y - x ⬝ᵥ y

theorem has_sum_prod_theta (h : CellAssignment Ω) {R : ℕ} (a : Fin R → RatCharSpace n) : HasSum (fun L : Fin R → n → ℤ =>
    ex (∑ i, thetaPhase Ω ((fun j => (L i j : ℂ)) + fun j => ((a i).1 j : ℂ)) (fun j => (a i).2 j)
      fun j => (a i).1 j)) (∏ i, thetaChar Ω (withTensor (a i))) := by
  obtain ⟨c, c0, hc⟩ := exists_posDef_l1_lower_bound h.2
  obtain ⟨s, e⟩ := tsum_prod_eq_prod_tsum3 R (fun i (l : n → ℤ) => ex (hcLe2 (withTensor (a i)).1 ⬝ᵥ remaining_condition Ω (withTensor (a i))) *
    ex ((fun j => (l j : ℂ)) ⬝ᵥ (Ω *ᵥ (fun j => (l j : ℂ)) + 2 • remaining_condition Ω (withTensor (a i))))) fun i => by
      simp only [norm_mul]
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_thetaTerm_le (half_pos c0)
        (fun x => by simpa [mul_div_cancel₀] using hc x) (fun i j => by simpa using (half_pos c0).le)
        fun j => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ j))
        (summable_exp_neg_abs.mul_left _)).mul_left _
  simp only [tsum_mul_left] at e
  have := s.of_norm.hasSum
  rw [e] at this
  refine this.congr_fun fun L => ?_
  rw [ex_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← ex_add2]
  congr 1
  have e1 : hcLe2 (withTensor (a i)).1 = fun j => ((a i).1 j : ℂ) := by funext j; simp [hcLe2, withTensor]
  have e2 : hcLe2 (withTensor (a i)).2 = fun j => ((a i).2 j : ℂ) := by funext j; simp [hcLe2, withTensor]
  rw [thetaPhase, remaining_condition, e1, e2]
  generalize (fun j => ((a i).1 j : ℂ)) = x
  generalize (fun j => ((a i).2 j : ℂ)) = y
  generalize (fun j => (L i j : ℂ)) = l
  have : x ⬝ᵥ Ω *ᵥ l = l ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, two_smul, this]
  ring

omit [DecidableEq n] in
theorem sum_dot_product_reflection_invariant {r : ℕ} (hr : r ≠ 0) (M : (n → ℂ) →ₗ[ℂ] n → ℂ) (u v : Fin (2 * r) → n → ℂ) :
    ∑ i, (u i - (r : ℂ)⁻¹ • ∑ j, u j) ⬝ᵥ M (v i - (r : ℂ)⁻¹ • ∑ j, v j) = ∑ i, u i ⬝ᵥ M (v i) := by
  have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  simp only [map_sub, map_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    Finset.sum_sub_distrib, smul_eq_mul, ← Finset.mul_sum, Finset.sum_const]
  simp only [← sum_dotProduct, ← dotProduct_sum, ← map_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [DecidableEq n] in
theorem sum_theta_exponent_involution {r : ℕ} (hr : r ≠ 0) (m y x : Fin (2 * r) → n → ℂ) :
    ∑ i, thetaPhase Ω (m i - (r : ℂ)⁻¹ • ∑ j, m j) (y i - (r : ℂ)⁻¹ • ∑ j, y j)
      (x i - (r : ℂ)⁻¹ • ∑ j, x j) = ∑ i, thetaPhase Ω (m i) (y i) (x i) := by
  simp only [thetaPhase, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact congrArg₂ _ (congrArg₂ _ (sum_dot_product_reflection_invariant hr Ω.mulVecLin m m) (congrArg _ (sum_dot_product_reflection_invariant hr .id m y)))
    (sum_dot_product_reflection_invariant hr .id x y)

theorem sum_characters_eq_ite_dvd {r : ℕ} (hr : r ≠ 0) (w : n → ℤ) :
    ∑ b : n → Fin r, ex (∑ j, 2 * (w j : ℂ) / r * (b j : ℕ)) =
      if ∀ j, (r : ℤ) ∣ w j then (r : ℂ) ^ Fintype.card n else 0 := by
  have hRNe7 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have scale2 : ∀ (t : ℂ) (k : ℕ), ex (t * k) = ex t ^ k := fun t k => by
    rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; ring
  simp only [ex_sum, scale2]
  rw [← Fintype.prod_sum fun j (k : Fin r) => ex (2 * (w j : ℂ) / r) ^ (k : ℕ)]
  split_ifs with H
  · rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨u, hu⟩ := H j
    rw [hu, show 2 * ((r * u : ℤ) : ℂ) / r = 2 * u by push_cast; field_simp, ex_two_mul_int]
    simp
  · obtain ⟨j, hj⟩ := not_forall.1 H
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => ex (2 * (w j : ℂ) / r) ^ k), geom_sum_eq, ← scale2,
      div_mul_cancel₀ _ hRNe7, ex_two_mul_int, sub_self, zero_div]
    intro e
    obtain ⟨u, hu⟩ := Complex.exp_eq_one_iff.1 e
    refine hj ⟨u, Int.cast_injective (α := ℂ) ?_⟩
    have p0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp at hu
    linear_combination hu

end ComplexThetaFormula

theorem complex_theta_system (h : CellAssignment Ω) {r : ℕ} (hr : r ≠ 0) :
    AbstractTheta r (fun t => ex t) fun a => thetaChar Ω (withTensor a) := by
  have := NeZero.mk hr
  have hRNe7 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  refine ⟨fun s t => by rw [Rat.cast_add, ex_add2], by simpa using ex_intCast2 1,
    fun a => ?_, fun a l hl => ?_, 0, fun a => ?_⟩
  · rw [← thetaChar_neg]
    congr 1
    ext <;> simp [withTensor]
  · choose k₁ h₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 (hl.1 i trivial)
    choose k₂ h₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 (hl.2 i trivial)
    obtain rfl : l = (fun i => (k₁ i : ℚ), fun i => (k₂ i : ℚ)) := by
      ext i
      · simpa using (h₁ i).symm
      · simpa using (h₂ i).symm
    have := congrFun (h.translate_lattice_thetaChar (k₁, k₂)) (withTensor a)
    rw [translateWitt, ← ex_intCast2, Pi.smul_apply, smul_eq_mul, ← eq_inv_mul_iff_mul_eq₀ (ex_ne_zero2 _),
      ← mul_assoc, ex, ← Complex.exp_neg, ex, ← Complex.exp_add] at this
    refine (congrArg _ (by ext <;> simp [withTensor, localShiftPoint])).trans (this.trans ?_)
    rw [ex]
    congr 2
    simp [hyPolar, sym, withTensor, localShiftPoint, dotProduct, mul_comm]
    ring
  let x : Fin (2 * r) → n → ℂ := fun i j => (a i).1 j
  let y : Fin (2 * r) → n → ℂ := fun i j => (a i).2 j
  let G : (Fin (2 * r) → n → ℂ) → ℂ := fun d => ex (∑ i, ComplexThetaFormula.thetaPhase Ω (d i + x i) (y i) (x i))
  let c : (n → ℤ) → n → ℂ := fun l j => l j
  have cs : ∀ L : Fin (2 * r) → n → ℤ, c (∑ i, L i) = ∑ i, c (L i) := fun L => by
    funext j
    simp [c]
  have lhs : HasSum (fun L : Fin (2 * r) → n → ℤ => G fun i => c (L i) - (r : ℂ)⁻¹ • ∑ j, c (L j))
      (∏ i, thetaChar Ω (withTensor (a i - (r : ℚ)⁻¹ • ∑ j, a j))) := by
    convert ComplexThetaFormula.has_sum_prod_theta h fun i => a i - (r : ℚ)⁻¹ • ∑ j, a j using 2 with L
    refine congrArg ex ((ComplexThetaFormula.sum_theta_exponent_involution hr _ _ _).symm.trans (Finset.sum_congr rfl fun i _ => ?_))
    congr 1 <;> funext j <;> simp [x, y, c, Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum]
    field_simp
    ring
  have rhs : ∀ b : LayeredIndex n r, HasSum (fun K : Fin (2 * r) → n → ℤ =>
      ex (∑ j, 2 * ((∑ i, K i j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i j => K i j + (b.1 j : ℕ) / r)
      (ex ((0 : LayeredIndex n r → ℚ) b + hyPolar (hpq2 b) (∑ j, a j) : ℚ) * ∏ i, thetaChar Ω (withTensor (a i + hpq2 b))) := fun b => by
    refine ((ComplexThetaFormula.has_sum_prod_theta h fun i => a i + hpq2 b).mul_left _).congr_fun fun K => ?_
    rw [← ex_add2, ← ex_add2]
    congr 1
    simp only [ComplexThetaFormula.thetaPhase, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have : ∀ i, ((fun j => (K i j : ℂ) + (b.1 j : ℕ) / r) + x i) =
        (fun j => (K i j : ℂ)) + fun j => (((a i + hpq2 b).1 j : ℚ) : ℂ) := fun i => by
      funext j
      simp [x, hpq2]
      ring
    simp only [this]
    rw [← sub_eq_zero]
    generalize (∑ i : Fin (2 * r), (_ : n → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [dotProduct, Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 * r))))]
    simp only [hyPolar, hpq2, x, y, dotProduct, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.add_apply,
      Pi.zero_apply, zero_add, Prod.fst_add, Prod.snd_add]
    push_cast
    suffices e : ∀ A B C D E S T : n → ℂ, (∀ j, A j + B j - C j = S j - T j + D j - E j) →
      ∑ j, A j + (q + ∑ j, B j - ∑ j, C j) - (∑ j, S j - ∑ j, T j + (q + ∑ j, D j - ∑ j, E j)) = 0 from
      e _ _ _ _ _ _ _ fun j => by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
    intro A B C D E S T e
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => e j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
    linear_combination this
  let w : (Fin (2 * r) → n → ℤ) → n → Fin r := fun L j =>
    ⟨((-∑ i, L i j) % r).toNat, by
      have := Int.emod_lt_of_pos (-∑ i, L i j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-∑ i, L i j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  let J : (Fin (2 * r) → n → ℤ) → (n → Fin r) × (Fin (2 * r) → n → ℤ) := fun L =>
    (w L, fun i j => L i j + (-∑ i, L i j) / r)
  have hWeightIdentity : ∀ L j, ∑ i, (J L).2 i j + (J L).1 j = r * ((-∑ i, L i j) / r) := fun L j => by
    simp only [J, hw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linear_combination Int.emod_add_mul_ediv (-∑ i, L i j) r
  have inj : Function.Injective J := fun L L' e => funext₂ fun i j => by
    have a := hWeightIdentity L j
    rw [e, hWeightIdentity, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
    have := congrFun₂ (congrArg Prod.snd e) i j
    simp only [J] at this
    omega
  let F : (n → Fin r) × (Fin (2 * r) → n → ℤ) → ℂ := fun t => ∑ b : n → Fin r,
    ex (∑ j, 2 * ((∑ i, t.2 i j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i j => t.2 i j + (t.1 j : ℕ) / r
  have tot : HasSum F (r ^ Fintype.card n * ∏ i, thetaChar Ω (withTensor (a i - (r : ℚ)⁻¹ • ∑ j, a j))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, ComplexThetaFormula.sum_characters_eq_ite_dvd hr]
      rw [if_neg fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -∑ i, (t.2 i j - u j) = t.1 j + r * u j := fun j => by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i j => t.2 i j - u j, Prod.ext (funext fun j => Fin.ext (Nat.cast_injective (R := ℤ) ?_))
        (funext₂ fun i j => ?_)⟩
      · refine (hw (fun i j => t.2 i j - u j) j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · simp only [J]
        rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add, sub_add_cancel]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, ComplexThetaFormula.sum_characters_eq_ite_dvd hr]
      rw [if_pos fun j => ⟨_, hWeightIdentity L j⟩]
      congr 2
      funext i j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-∑ i, L i j) r)
      rw [← hw] at this
      simp only [J, c, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

theorem AbstractTheta.transfer5 {R k k' : Type} [CommRing R] [Field k] [Field k'] {f : R →+* k}
    (hf : Function.Injective f) (g : R →+* k') {r : ℕ} {e : ℚ → R} {θ : RatCharSpace n → R} {c : k}
    (hc : c ≠ 0) (h : AbstractTheta r (fun t => f (e t)) fun a => c * f (θ a)) :
    AbstractTheta r (fun t => g (e t)) fun a => g (θ a) := by
  refine ⟨fun s t => ?_, ?_, fun a => ?_, fun a l hl => ?_, h.exists_torsion_shift_prod_norm_le.imp fun d hd a => ?_⟩
  · rw [← map_mul]
    exact congrArg g (hf ((h.add s t).trans (map_mul f _ _).symm))
  · rw [show e 1 = -1 from hf (h.one.trans (by simp)), map_neg, map_one]
  · exact congrArg g (hf (mul_left_cancel₀ hc (h.even a)))
  · rw [← map_mul]
    exact congrArg g (hf (mul_left_cancel₀ hc ((h.remaining_condition a l hl).trans (by rw [map_mul]; ring))))
  · have : (r : R) ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
        ∑ b, e (d b + hyPolar (hpq2 b) (∑ j, a j)) * ∏ i, θ (a i + hpq2 b) :=
      hf (mul_left_cancel₀ (pow_ne_zero (2 * r) hc) (by
        have := hd a
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
        simpa only [map_mul, map_pow, map_natCast, map_prod, map_sum] using this))
    simpa only [map_mul, map_pow, map_natCast, map_prod, map_sum] using congrArg g this

end Torsion5
