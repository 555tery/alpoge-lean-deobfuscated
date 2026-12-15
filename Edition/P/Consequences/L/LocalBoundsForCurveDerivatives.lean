/- Reading edition
Develops local absolute value estimates and point evaluation identities to bound basis
coordinates and their derivative combinations using a selected generator.
-/

module
public import P.Consequences.L.LocalAuxiliaryFunctionBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.LocalDerivativeBounds
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds Finset

section Bounds
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

theorem locally_bounded_mono {N N' : ℕ} {x : F} {B B' : ℝ} (h : IsLocallyBounded w N x B) (hN : N ≤ N')
    (hB : B ≤ B') (h0 : 0 ≤ B) : IsLocallyBounded w N' x B' :=
  ⟨h.1.trans (mul_le_mul (by exact_mod_cast hN) hB h0 (Nat.cast_nonneg _)),
    fun hw => (h.2 hw).trans hB⟩

theorem locally_bounded_one_of_le {x : F} {B : ℝ} (h : w x ≤ B) : IsLocallyBounded w 1 x B :=
  ⟨by simpa using h, fun _ => h⟩

theorem locally_bounded_of_le_one {N : ℕ} {x : F} {B : ℝ} (h : w x ≤ 1) (hN : 1 ≤ N) (hB : 1 ≤ B) :
    IsLocallyBounded w N x B :=
  locally_bounded_mono w (locally_bounded_one_of_le w h) hN hB zero_le_one

theorem locally_bounded_mul {N N' : ℕ} {x y : F} {B B' : ℝ} (hx : IsLocallyBounded w N x B)
    (hy : IsLocallyBounded w N' y B') : IsLocallyBounded w (N * N') (x * y) (B * B') := by
  refine ⟨?_, fun hw => ?_⟩
  · rw [map_mul]
    calc w x * w y ≤ (N * B) * (N' * B') :=
          mul_le_mul hx.1 hy.1 (w.nonneg _) ((w.nonneg _).trans hx.1)
      _ = ((N * N' : ℕ) : ℝ) * (B * B') := by push_cast; ring
  · rw [map_mul]
    exact mul_le_mul (hx.2 hw) (hy.2 hw) (w.nonneg _) ((w.nonneg _).trans (hx.2 hw))

theorem locally_bounded_finset_sum {ι : Type} (s : Finset ι) {N : ℕ} (x : ι → F) {B : ℝ} (h0 : 0 ≤ B)
    (h : ∀ i ∈ s, IsLocallyBounded w N (x i) B) : IsLocallyBounded w (s.card * N) (∑ i ∈ s, x i) B := by
  refine ⟨?_, fun hw => ?_⟩
  · calc w (∑ i ∈ s, x i) ≤ ∑ i ∈ s, w (x i) := AbsoluteValue.sum_le w s x
      _ ≤ ∑ _i ∈ s, (N * B : ℝ) := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = ((s.card * N : ℕ) : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  · classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hw _ _).trans (sup_le ((h a (mem_insert_self a s)).2 hw)
        (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem locally_bounded_cancel_left {N : ℕ} {x ρ : F} {B B' : ℝ} (hρ : ρ ≠ 0) (h : IsLocallyBounded w N (ρ * x) B')
    (hB : B' = w ρ * B) : IsLocallyBounded w N x B := by
  have hp : 0 < w ρ := w.pos hρ
  subst hB
  obtain ⟨h1, h2⟩ := h
  rw [map_mul] at h1 h2
  refine ⟨?_, fun hw => ?_⟩
  · rw [mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 hp
  · exact le_of_mul_le_mul_left (h2 hw) hp

theorem locally_bounded_poly_eval (p : F[X]) {n : ℕ} {z : F} {ν : ℝ} (hn : p.natDegree ≤ n)
    (hp : ∀ j, w (p.coeff j) ≤ ν) (hz : w z ≤ 1) (hν : 0 ≤ ν) : IsLocallyBounded w (n + 1) (p.eval z) ν := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have := locally_bounded_finset_sum w (Finset.range (n + 1)) (fun i => p.coeff i * z ^ i) hν fun i _ =>
    locally_bounded_one_of_le w (by
      rw [map_mul, map_pow]
      calc w (p.coeff i) * w z ^ i ≤ ν * 1 :=
            mul_le_mul (hp i) (pow_le_one₀ (w.nonneg _) hz) (by positivity) hν
        _ = ν := mul_one ν)
  simpa using this

theorem locally_bounded_of_div_factor {N N₂ : ℕ} {x d u : F} {B B₂ : ℝ} (h : IsLocallyBounded w N x (B * w d))
    (hu : IsLocallyBounded w N₂ u B₂) (hu0 : u ≠ 0) (hB : 0 ≤ B) :
    IsLocallyBounded w (N * N₂) x (B * B₂ * w (d / u)) := by
  have hd : w d = w (d / u) * w u := by rw [← map_mul, div_mul_cancel₀ d hu0]
  rw [hd] at h
  refine ⟨?_, fun hw => ?_⟩
  · calc w x ≤ N * (B * (w (d / u) * w u)) := h.1
      _ ≤ N * (B * (w (d / u) * (N₂ * B₂))) := by gcongr; exact hu.1
      _ = ((N * N₂ : ℕ) : ℝ) * (B * B₂ * w (d / u)) := by push_cast; ring
  · calc w x ≤ B * (w (d / u) * w u) := h.2 hw
      _ ≤ B * (w (d / u) * B₂) := by gcongr; exact hu.2 hw
      _ = B * B₂ * w (d / u) := by ring

theorem abs_add_one_eq_one_of_lt_one {x : F} (hw : IsNonarchimedean w) (hx : w x < 1) : w (x + 1) = 1 := by
  apply le_antisymm
  · exact (hw x 1).trans (sup_le hx.le (by simp))
  · by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have h1 : w ((x + 1) + -x) ≤ w (x + 1) ⊔ w (-x) := hw _ _
    rw [map_neg_eq_map, add_neg_cancel_comm, map_one] at h1
    exact absurd h1 (not_le.2 (sup_lt_iff.2 ⟨hlt, hx⟩))

theorem locally_bounded_eval_double_sum {m n G₃ : ℕ} {ι : Type} [Fintype ι] {z : F} {ν M : ℝ}
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → F) (v : ι → F) (hz : w z ≤ 1) (hν : 1 ≤ ν)
    (hc : ∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν)
    (he : ∀ l, IsLocallyBounded w G₃ (e l) (ν ^ G₃)) (hWitness : ∀ i, w (v i) ≤ M) (hM : 0 ≤ M) :
    IsLocallyBounded w ((m + 1) * (Fintype.card ι * ((n + 1) * G₃ * 1))) (∑ l, ∑ i, (c l i).eval z * e l * v i)
      (ν * ν ^ G₃ * M) := by
  have hSignBound : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ ν * ν ^ G₃ * M := by positivity
  have := locally_bounded_finset_sum w univ _ hB fun l _ => locally_bounded_finset_sum w univ _ hB fun i _ =>
    locally_bounded_mul w (locally_bounded_mul w (locally_bounded_poly_eval w (c l i) (hc l i).1 (hc l i).2 hz hSignBound) (he l))
      (locally_bounded_one_of_le w (hWitness i))
  simpa using this
end Bounds

section Values
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def HasPointEvaluation (O : points2 F K) : Prop := ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = residueValue O f) ∧
  (∀ c : F, residueValue O (algebraMap F K c) = c) ∧ ∀ f, residueValue O f ≠ 0 → f⁻¹ ∈ O.1

variable {O : points2 F K}

theorem point_eval_add (hO : HasPointEvaluation O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    residueValue O (f + g) = residueValue O f + residueValue O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem point_eval_mul (hO : HasPointEvaluation O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    residueValue O (f * g) = residueValue O f * residueValue O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem point_eval_algebra_map (hO : HasPointEvaluation O) (c : F) : residueValue O (algebraMap F K c) = c := by
  obtain ⟨-, -, h, -⟩ := hO
  exact h c

theorem value_zero (hO : HasPointEvaluation O) : residueValue O 0 = 0 := by
  simpa using point_eval_algebra_map hO 0

theorem value_one (hO : HasPointEvaluation O) : residueValue O 1 = 1 := by
  simpa using point_eval_algebra_map hO 1

theorem value_pow (hO : HasPointEvaluation O) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    residueValue O (f ^ n) = residueValue O f ^ n := by
  induction n with
  | zero => simpa using value_one hO
  | succ n ih => rw [pow_succ, point_eval_mul hO (pow_mem hf n) hf, ih, pow_succ]

theorem sum_mem_and_point_eval (hO : HasPointEvaluation O) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ residueValue O (∑ i ∈ s, f i) = ∑ i ∈ s, residueValue O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using value_zero hO
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (mem_insert_of_mem hi)
    have hfa2 := hf a (mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem hfa2 ih'.1, by rw [point_eval_add hO hfa2 ih'.1, ih'.2]⟩

theorem inv_mem_and_value_inv (hO : HasPointEvaluation O) {f : K} (hf : f ∈ O.1) (h : residueValue O f ≠ 0) :
    f⁻¹ ∈ O.1 ∧ residueValue O f⁻¹ = (residueValue O f)⁻¹ := by
  have hi : f⁻¹ ∈ O.1 := by
    obtain ⟨-, -, -, h'⟩ := hO
    exact h' f h
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact h (value_zero hO)
  refine ⟨hi, ?_⟩
  have := point_eval_mul hO hf hi
  rw [mul_inv_cancel₀ hfNe, value_one hO] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem point_eval_div (hO : HasPointEvaluation O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1)
    (h : residueValue O g ≠ 0) : residueValue O (f / g) = residueValue O f / residueValue O g := by
  obtain ⟨hi, hWitness⟩ := inv_mem_and_value_inv hO hg h
  rw [div_eq_mul_inv, point_eval_mul hO hf hi, hWitness, div_eq_mul_inv]

theorem aeval_mem_and_point_eval (hO : HasPointEvaluation O) {x : K} (hx : x ∈ O.1) (p : F[X]) :
    aeval x p ∈ O.1 ∧ residueValue O (aeval x p) = p.eval (residueValue O x) := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using And.intro (O.2.1 a) (point_eval_algebra_map hO a)
  · rw [map_add, eval_add]
    exact ⟨add_mem hp.1 hq.1, by rw [point_eval_add hO hp.1 hq.1, hp.2, hq.2]⟩
  · have e : aeval x (C a * X ^ (n + 1)) = aeval x (C a * X ^ n) * x := by
      simp [pow_succ, mul_assoc]
    have e' : (C a * X ^ (n + 1)).eval (residueValue O x) =
        (C a * X ^ n).eval (residueValue O x) * residueValue O x := by
      simp [pow_succ, mul_assoc]
    rw [e, e']
    exact ⟨mul_mem h.1 hx, by rw [point_eval_mul hO h.1 hx, h.2]⟩

theorem value_aeval_double_sum (hO : HasPointEvaluation O) {ι : Type} [Fintype ι] {m : ℕ} {x : K} (hx : x ∈ O.1)
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → K) (v : ι → K) (he : ∀ l, e l ∈ O.1)
    (hWitness : ∀ i, v i ∈ O.1) :
    residueValue O (∑ l, ∑ i, aeval x (c l i) * e l * v i) =
      ∑ l, ∑ i, (c l i).eval (residueValue O x) * residueValue O (e l) * residueValue O (v i) := by
  have hPointwise : ∀ l i, aeval x (c l i) * e l * v i ∈ O.1 ∧
      residueValue O (aeval x (c l i) * e l * v i) =
        (c l i).eval (residueValue O x) * residueValue O (e l) * residueValue O (v i) := by
    intro l i
    have h1 := aeval_mem_and_point_eval hO hx (c l i)
    refine ⟨mul_mem (mul_mem h1.1 (he l)) (hWitness i), ?_⟩
    rw [point_eval_mul hO (mul_mem h1.1 (he l)) (hWitness i), point_eval_mul hO h1.1 (he l), h1.2]
  have hAction4 : ∀ l, (∑ i, aeval x (c l i) * e l * v i) ∈ O.1 ∧
      residueValue O (∑ i, aeval x (c l i) * e l * v i) =
        ∑ i, (c l i).eval (residueValue O x) * residueValue O (e l) * residueValue O (v i) := by
    intro l
    obtain ⟨h1, h2⟩ := sum_mem_and_point_eval hO univ _ fun i _ => (hPointwise l i).1
    exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun i _ => (hPointwise l i).2⟩
  obtain ⟨-, h2⟩ := sum_mem_and_point_eval hO univ _ fun l _ => (hAction4 l).1
  rw [h2]
  exact Finset.sum_congr rfl fun l _ => (hAction4 l).2
end Values

section scaledCongruence
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem ht_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem ht_le_of_zero_or_one {x : F} {H : ℝ} (hx : x = 0 ∨ x = 1) (hH : 0 ≤ H) :
    ht x ≤ H := by
  rcases hx with rfl | rfl <;> simpa [ht, Height.logHeight₁_zero, Height.logHeight₁_one] using hH

theorem degree_compatible_mono {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBAux, hCeilBound3, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBAux.trans hg,
    fun i j => (hCeilBound3 i j).trans hH, fun j => (hBc j).trans hH, he⟩

theorem degree_compatible_parameter {t y : K} {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 0 ≤ H) : DegreeCompatible F t y g H t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hg]
  · apply ht_le_of_zero_or_one _ hH
    rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · apply ht_le_of_zero_or_one _ hH
    rw [coeff_one]
    split_ifs <;> simp

theorem degree_compatible_inv_pow {t y : K} {g : ℕ} {H : ℝ} (hPos12 : t ≠ 0) {n : ℕ} (hn : n ≤ g)
    (hH : 0 ≤ H) : DegreeCompatible F t y g H (t ^ n)⁻¹ := by
  refine ⟨1, X ^ n, pow_ne_zero _ X_ne_zero, ⟨by simp, fun i => ?_⟩, by simpa using hn,
    fun i j => ?_, fun j => ?_, by simp [hPos12]⟩
  · rw [coeff_one]
    split_ifs <;> simp
  · apply ht_le_of_zero_or_one _ hH
    rw [coeff_one]
    split_ifs
    · rw [coeff_one]
      split_ifs <;> simp
    · simp
  · apply ht_le_of_zero_or_one _ hH
    rw [coeff_X_pow]
    split_ifs <;> simp
end scaledCongruence

section Point
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem exists_generator_derivative_bounds (𝓑 : IntegralBasisData F K) {O : points2 F K} (hO : HasPointEvaluation O)
    (w : AbsoluteValue F ℝ) {ν : ℝ} (hν : 1 ≤ ν) {n G₃ : ℕ} {x r : K} (hx : x ∈ O.1)
    (hxw : w (residueValue O x) ≤ 1) (hr : r ∈ O.1) (hr0 : residueValue O r ≠ 0) (e : Fin (𝓑.m + 1) → K)
    (he : ∀ l, e l ∈ O.1 ∧ IsLocallyBounded w G₃ (residueValue O (e l)) (ν ^ G₃)) (gen v : Option (Fin (𝓑.m + 1)) → K)
    (hgen : ∀ i, gen i ∈ O.1 ∧ 𝓑.D (gen i) ∈ O.1 ∧ IsLocallyBounded w G₃ (residueValue O (gen i)) (ν ^ G₃))
    (hWitness : ∀ i, v i ∈ O.1 ∧ w (residueValue O (v i)) = w (residueValue O r) * w (residueValue O (𝓑.D (gen i))))
    (hpos : ∃ i, residueValue O (𝓑.D (gen i)) ≠ 0) (hNonzero : ∀ i, 𝓑.D (gen i) ≠ 0 → residueValue O (gen i) ≠ 0)
    (hsMem : ∀ a, 𝓑.s a ∈ O.1) (hWIntegral2 : ∀ a b, 𝓑.wronskian2 a b ∈ O.1)
    (hs : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r * 𝓑.s a = ∑ l, ∑ i, aeval x (c l i) * e l * v i)
    (hW : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r ^ 3 * 𝓑.wronskian2 a b = ∑ l, ∑ i, aeval x (c l i) * e l * tripleProduct v i) :
    ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, IsLocallyBounded w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1)) * G₃) (residueValue O (𝓑.s a))
        (ν ^ (1 + G₃ + G₃) * w (residueValue O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (residueValue O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (residueValue O (𝓑.s a)) ≤ w (residueValue O (𝓑.D u)) ∧
          w (residueValue O (𝓑.wronskian2 a b)) ≤ w (residueValue O (𝓑.D u)) ^ 3) := by
  classical
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image univ (fun i => w (residueValue O (𝓑.D (gen i)))) univ_nonempty
  obtain ⟨i₁, hi₁⟩ := hpos
  have hM : 0 < w (residueValue O (𝓑.D (gen i₀))) := lt_of_lt_of_le (w.pos hi₁) (hmax i₁ (mem_univ _))
  have hD0 : 𝓑.D (gen i₀) ≠ 0 := by
    intro h
    rw [h, value_zero hO, map_zero] at hM
    exact lt_irrefl _ hM
  have hg0 := hNonzero i₀ hD0
  have hrw : 0 < w (residueValue O r) := w.pos hr0
  have hvAux5 : ∀ i, w (residueValue O (v i)) ≤ w (residueValue O r) * w (residueValue O (𝓑.D (gen i₀))) := fun i => by
    rw [(hWitness i).2]
    exact mul_le_mul_of_nonneg_left (hmax i (mem_univ _)) hrw.le
  have hSignBound : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have hEvalEq6 : ∀ a, IsLocallyBounded w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1))) (residueValue O (𝓑.s a))
      (ν * ν ^ G₃ * w (residueValue O (𝓑.D (gen i₀)))) := by
    intro a
    obtain ⟨c, hc, heq⟩ := hs a
    have h2 := locally_bounded_eval_double_sum w c (fun l => residueValue O (e l)) (fun i => residueValue O (v i)) hxw hν hc
      (fun l => (he l).2) hvAux5 (by positivity)
    rw [← value_aeval_double_sum hO hx c e v (fun l => (he l).1) (fun i => (hWitness i).1), ← heq,
      point_eval_mul hO hr (hsMem a), Fintype.card_option, Fintype.card_fin] at h2
    exact locally_bounded_cancel_left w hr0 h2 (by ring)
  refine ⟨i₀, hD0, fun a => ?_, fun h1 hw => ?_⟩
  · have := locally_bounded_of_div_factor w (hEvalEq6 a) (hgen i₀).2.2 hg0 (by positivity)
    rw [← point_eval_div hO (hgen i₀).2.1 (hgen i₀).1 hg0] at this
    have hp : ν ^ (1 + G₃ + G₃) = ν * ν ^ G₃ * ν ^ G₃ := by ring
    rw [hp]
    exact this
  · subst h1
    have hMain : w (residueValue O (gen i₀)) ≤ 1 := by simpa using (hgen i₀).2.2.2 hw
    have hValLe2 : ∀ a, w (residueValue O (𝓑.s a)) ≤ w (residueValue O (𝓑.D (gen i₀))) := fun a => by
      simpa using (hEvalEq6 a).2 hw
    have hwr : ∀ a b, w (residueValue O (𝓑.wronskian2 a b)) ≤ w (residueValue O (𝓑.D (gen i₀))) ^ 3 := by
      intro a b
      obtain ⟨c, hc, heq⟩ := hW a b
      have hX : 0 ≤ w (residueValue O r) * w (residueValue O (𝓑.D (gen i₀))) := by positivity
      have hStepError : ∀ i, tripleProduct v i ∈ O.1 ∧
          w (residueValue O (tripleProduct v i)) ≤ (w (residueValue O r) * w (residueValue O (𝓑.D (gen i₀)))) ^ 3 := by
        intro i
        have hPair2 := mul_mem (hWitness i.1).1 (hWitness i.2.1).1
        refine ⟨mul_mem hPair2 (hWitness i.2.2).1, ?_⟩
        simp only [tripleProduct]
        rw [point_eval_mul hO hPair2 (hWitness i.2.2).1, point_eval_mul hO (hWitness i.1).1 (hWitness i.2.1).1, map_mul,
          map_mul, pow_three, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (hvAux5 _) (hvAux5 _) (w.nonneg _) hX) (hvAux5 _) (w.nonneg _)
          (mul_nonneg hX hX)
      have h2 := locally_bounded_eval_double_sum w c (fun l => residueValue O (e l))
        (fun i => residueValue O (tripleProduct v i)) hxw le_rfl hc (fun l => (he l).2)
        (fun i => (hStepError i).2) (by positivity)
      rw [← value_aeval_double_sum hO hx c e _ (fun l => (he l).1) (fun i => (hStepError i).1), ← heq,
        point_eval_mul hO (pow_mem hr 3) (hWIntegral2 a b), value_pow hO hr] at h2
      exact (locally_bounded_cancel_left w (pow_ne_zero 3 hr0) h2 (B := w (residueValue O (𝓑.D (gen i₀))) ^ 3)
        (by rw [map_pow]; ring)).2 hw
    rcases eq_or_lt_of_le hMain with h | h
    · exact ⟨gen i₀, .inl rfl, h, rfl, fun a b => ⟨hValLe2 a, hwr a b⟩⟩
    · have hD1 : 𝓑.D (gen i₀ + 1) = 𝓑.D (gen i₀) := by
        rw [map_add, Derivation.map_one_eq_zero, add_zero]
      refine ⟨gen i₀ + 1, .inr rfl, ?_, hD1, fun a b => ?_⟩
      · rw [point_eval_add hO (hgen i₀).1 (one_mem _), value_one hO]
        exact abs_add_one_eq_one_of_lt_one w hw h
      · rw [hD1]
        exact ⟨hValLe2 a, hwr a b⟩
end Point

end ArithmeticResults.Curves2.LocalDerivativeBounds
