/- Reading edition
Shows that specialization respects polynomial evaluation and combines projective height
comparisons with discriminant and growth estimates for bounded pairs.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V.Vojta.Field ArithmeticCore.V.importedCharts
open Fintype (card)

namespace SpecialisedPolynomialHeightBound

theorem bounded_mono117 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded2 g p) :
    Bounded2 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptional_mono {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, bounded_mono117 h hb, hz⟩

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x :=
  exceptional_mono h hx

theorem quot_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, bounded_mono117 h ha, bounded_mono117 h hb, h0, he⟩

theorem pair_bounded_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : PairBounded2 g P T) : PairBounded2 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => alg_of_size_mono2 h (hP.2.2.1 b), fun j => bounded_mono117 h (hP.2.2.2 j)⟩

section Bounds
variable {G : ℕ → ℕ}

theorem add_two_le_growth (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

theorem growth_iterate_mono_index7 (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => (Nat.le_add_right x 2).trans (add_two_le_growth hG x)) c _

theorem growth_iterate_mono_arg2 (hG : Good G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem growth_le_step (hG : Good G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem add_mul_le_growth_iterate_succ2 (hG : Good G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set c := G^[i] b
  have hc : c * c + 2 * c ≤ G c := by
    have h2 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 c
    nlinarith
  exact ⟨by nlinarith, by nlinarith [Nat.mul_le_mul hx hy]⟩

end Bounds

section Points
variable {K F : Type} [Field K] [Field F]

theorem val_eq_phi_of_mem12 (z : RationalPoint2 K F) {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ :=
  by
  simp [RationalPoint2.val, h]

theorem mem_and_val_mul (z : RationalPoint2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_phi_of_mem12 z ha, val_eq_phi_of_mem12 z hb, val_eq_phi_of_mem12 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

theorem aeval_mem_and_val_aeval25 {ι : Type} (z : RationalPoint2 K F) (w : ι → K) (hw : ∀ l, w l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  set w' : ι → z.A := fun l => ⟨w l, hw l⟩
  have h1 : aeval w p = (aeval w' p : z.A) :=
    (MvPolynomial.comp_aeval_apply w' z.A.subtype.toIntAlgHom p).symm
  have h2 : z.φ (aeval w' p) = aeval (fun l => z.val (w l)) p := by
    rw [show z.φ (aeval w' p) = z.φ.toIntAlgHom (aeval w' p) from rfl, MvPolynomial.comp_aeval_apply w' z.φ.toIntAlgHom p]
    congr 2
    funext l
    exact (val_eq_phi_of_mem12 z (hw l)).symm
  refine ⟨h1 ▸ (aeval w' p).2, ?_⟩
  rw [h1, val_eq_phi_of_mem12 z (aeval w' p).2]
  exact h2

end Points

theorem log_height_le_of_cross_mul_eq {F ι : Type} [Field F] [AdmissibleAbsValues F] [Finite ι] {v w : ι → F}
    (hw : w ≠ 0) (hvw : ∀ i j, v i * w j = v j * w i) : logHeight v ≤ logHeight w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hi : w i₀ ≠ 0 := hi₀
  have hProportional : v = (v i₀ / w i₀) • w := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hvw i i₀, mul_div_assoc, div_self hi, mul_one]
  by_cases hc : v i₀ / w i₀ = 0
  · rw [hProportional, hc, zero_smul, logHeight_zero]
    exact logHeight_nonneg w
  · rw [hProportional, logHeight_smul_eq_logHeight w hc]

theorem log_abs_discr_nonneg36 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem normalized_height_le_of_sum_bound {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (hSumBound40 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have hdPos : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have hLogLeR : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have hRNonneg : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left hLogLeR (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) hRNonneg) (mul_nonneg hL hdPos.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ hdPos.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ hdPos]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem lift_growth_and_weighted_sum_bounds (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R gap2, m ≤ g → R ≤ G g → m * G (G g + gap2) + (m + 2) * R ≤ G' (g + gap2)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi => (growth_iterate_mono_index7 hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := growth_iterate_mono_index7 hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (add_mul_le_growth_iterate_succ2 hG h1 le_rfl).1
    exact (growth_le_step hG (growth_le_step hG h2)).trans (top 5 g (by norm_num))
  · intro m R gap2 hm hR
    set b := g + gap2
    have hg : g ≤ G^[0] b := Nat.le_add_right g gap2
    have hdn : gap2 ≤ G^[1] b := (Nat.le_add_left gap2 g).trans (growth_iterate_mono_index7 hG (Nat.zero_le 1) b)
    have hGOne : G g ≤ G^[1] b := growth_le_step hG hg
    have h2 : G g + gap2 ≤ G^[2] b := (add_mul_le_growth_iterate_succ2 hG hGOne hdn).1
    have h3 : G (G g + gap2) ≤ G^[3] b := growth_le_step hG h2
    have hmLeIter : m ≤ G^[3] b := (hm.trans hg).trans (growth_iterate_mono_index7 hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + gap2) ≤ G^[4] b := (add_mul_le_growth_iterate_succ2 hG hmLeIter h3).2
    have hmAddTwoLe : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (add_two_le_growth hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (add_mul_le_growth_iterate_succ2 hG hmAddTwoLe (hR.trans hGOne)).2.trans (growth_iterate_mono_index7 hG (by norm_num) b)
    exact (add_mul_le_growth_iterate_succ2 hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

end Bounds

theorem specialised_height_bound_of_eq_zero {G' : ℕ → ℕ} (heightFacts2 : TruncatedCountProperties) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : Specialises2 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have hEvalZero : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [hEvalZero, logHeight_zero, zero_div]
  have := (heightFacts2 P F y).2.1
  have := logHeight_nonneg y
  have := log_abs_discr_nonneg36 F
  positivity

end SpecialisedPolynomialHeightBound

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
