/- Reading edition
Develops recurrence, linearity, and telescoping identities for an iterated derivation
operator and its projection in characteristic p, proving ideal containment properties for
multiples of base and lifted elements.
-/

import P.Arithmetic.F.FrobeniusLiftProjectorAssembly

noncomputable section

namespace ArithmeticCore.D

namespace ProjectorPropertiesStatement

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (delta5 : Derivation K B B)

theorem derivation_mul (a b : B) : delta5 (a * b) = a * delta5 b + b * delta5 a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem iterDeriv_one (g u : B) : blockProjectionMatrix delta5 g u 1 = delta5 u := rfl

theorem iterDeriv_add_two (g u : B) (j : ℕ) :
    blockProjectionMatrix delta5 g u (j + 2) =
      g * delta5 (blockProjectionMatrix delta5 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (delta5 g * blockProjectionMatrix delta5 g u (j + 1)) := rfl

theorem iterDeriv_succ_succ (g u : B) (j : ℕ) :
    blockProjectionMatrix delta5 g u (j + 1 + 1) =
      g * delta5 (blockProjectionMatrix delta5 g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (delta5 g * blockProjectionMatrix delta5 g u (j + 1)) := rfl

theorem iterDeriv_const_mul {c : B} (hc : delta5 c = 0) (g u : B) (j : ℕ) :
    blockProjectionMatrix delta5 g (c * u) j = c * blockProjectionMatrix delta5 g u j := by
  have key : ∀ j, blockProjectionMatrix delta5 g (c * u) j = c * blockProjectionMatrix delta5 g u j ∧
      blockProjectionMatrix delta5 g (c * u) (j + 1) = c * blockProjectionMatrix delta5 g u (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, iterDeriv_one, iterDeriv_one, derivation_mul, hc, mul_zero, add_zero]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [iterDeriv_succ_succ, iterDeriv_succ_succ, ih.2, derivation_mul, hc]
      ring
  exact (key j).1

theorem iterDeriv_add (g u v : B) (j : ℕ) : blockProjectionMatrix delta5 g (u + v) j = blockProjectionMatrix delta5 g u j + blockProjectionMatrix delta5 g v j := by
  have key : ∀ j, blockProjectionMatrix delta5 g (u + v) j = blockProjectionMatrix delta5 g u j + blockProjectionMatrix delta5 g v j ∧
      blockProjectionMatrix delta5 g (u + v) (j + 1) = blockProjectionMatrix delta5 g u (j + 1) + blockProjectionMatrix delta5 g v (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, iterDeriv_one, iterDeriv_one, iterDeriv_one, map_add]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [iterDeriv_succ_succ delta5 g (u + v), iterDeriv_succ_succ delta5 g u, iterDeriv_succ_succ delta5 g v, ih.2, map_add]
      ring
  exact (key j).1

theorem proj_const_mul (p : ℕ) (g w0 : B) {c : B} (hc : delta5 c = 0) (u : B) :
    proj p delta5 g w0 (c * u) = c * proj p delta5 g w0 u := by
  simp only [proj, iterDeriv_const_mul delta5 hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem proj_add (p : ℕ) (g w0 u v : B) :
    proj p delta5 g w0 (u + v) = proj p delta5 g w0 u + proj p delta5 g w0 v := by
  simp only [proj, iterDeriv_add, mul_add, Finset.sum_add_distrib]
  ring

theorem proj_sub_pow_mul_mem_span (p : ℕ) (g w0 u : B) :
    proj p delta5 g w0 u - g ^ (2 * p) * u ∈ Ideal.span {w0} := by
  rw [proj, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj1).mul_right _).mul_right _).mul_right _

theorem derivation_mem_span_pow {w0 x : B} (n : ℕ) (hx : x ∈ Ideal.span {w0 ^ n}) :
    delta5 x ∈ Ideal.span {w0 ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [derivation_mul, Derivation.leibniz_pow]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · rw [smul_eq_mul, nsmul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨(n : B) * delta5 w0, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow w0 (Nat.sub_le n 1))

theorem iterDeriv_one_mul_base (g w0 E : B) (hw0 : delta5 w0 = g) :
    blockProjectionMatrix delta5 g (w0 * E) 1 = w0 * blockProjectionMatrix delta5 g E 1 + g * E := by
  rw [iterDeriv_one, iterDeriv_one, derivation_mul, hw0]
  ring

theorem iterDeriv_add_two_mul_base (g w0 E : B) (hw0 : delta5 w0 = g) (i : ℕ) :
    blockProjectionMatrix delta5 g (w0 * E) (i + 2) =
      w0 * blockProjectionMatrix delta5 g E (i + 2) + ((i + 2 : ℕ) : B) * (g * g) * blockProjectionMatrix delta5 g E (i + 1) := by
  induction i with
  | zero =>
    rw [iterDeriv_add_two delta5 g (w0 * E) 0, iterDeriv_add_two delta5 g E 0]
    simp only [zero_add, iterDeriv_one_mul_base delta5 g w0 E hw0, iterDeriv_one, map_add, derivation_mul, hw0]
    push_cast
    ring
  | succ i ih =>
    have hY := iterDeriv_add_two delta5 g E i
    rw [iterDeriv_add_two delta5 g (w0 * E) (i + 1), iterDeriv_add_two delta5 g E (i + 1), show i + 1 + 1 = i + 2 from rfl, ih]
    simp only [map_add, derivation_mul, hw0, Derivation.map_natCast]
    push_cast at hY ⊢
    linear_combination (-((i : B) + 2) * (g * g)) * hY

theorem iterDeriv_mul_lift_sub_mem_span (p : ℕ) (g w0 hWLowerBound E : B) (hw1 : delta5 hWLowerBound = -(w0 ^ (p - 1) * g)) (j : ℕ) :
    blockProjectionMatrix delta5 g (hWLowerBound * E) j - hWLowerBound * blockProjectionMatrix delta5 g E j ∈ Ideal.span {w0 ^ (p - j)} := by
  have key : ∀ j, (blockProjectionMatrix delta5 g (hWLowerBound * E) j - hWLowerBound * blockProjectionMatrix delta5 g E j ∈ Ideal.span {w0 ^ (p - j)}) ∧
      (blockProjectionMatrix delta5 g (hWLowerBound * E) (j + 1) - hWLowerBound * blockProjectionMatrix delta5 g E (j + 1) ∈ Ideal.span {w0 ^ (p - (j + 1))}) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · show hWLowerBound * E - hWLowerBound * E ∈ _
        rw [sub_self]
        exact Ideal.zero_mem _
      · rw [zero_add, iterDeriv_one, iterDeriv_one, derivation_mul, hw1, add_sub_cancel_left]
        exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hD := derivation_mem_span_pow delta5 _ ih.2
      rw [Nat.sub_sub] at hD
      have heq : blockProjectionMatrix delta5 g (hWLowerBound * E) (j + 1 + 1) - hWLowerBound * blockProjectionMatrix delta5 g E (j + 1 + 1) =
          g * delta5 (blockProjectionMatrix delta5 g (hWLowerBound * E) (j + 1) - hWLowerBound * blockProjectionMatrix delta5 g E (j + 1)) +
            g * (blockProjectionMatrix delta5 g E (j + 1) * delta5 hWLowerBound) -
            ((2 * j + 1 : ℕ) : B) * delta5 g * (blockProjectionMatrix delta5 g (hWLowerBound * E) (j + 1) - hWLowerBound * blockProjectionMatrix delta5 g E (j + 1)) := by
        rw [iterDeriv_succ_succ delta5 g (hWLowerBound * E) j, iterDeriv_succ_succ delta5 g E j, map_sub, derivation_mul delta5 hWLowerBound]
        ring
      rw [heq]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)))
        (Ideal.mul_mem_left _ _
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow w0 (by omega)) ih.2))
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow w0 (by omega))))
  exact (key j).1

theorem proj_partial_sum_mul_base (p : ℕ) [CharP K p] (g w0 v E : B) (hw0 : delta5 w0 = g)
    (hWitness : v = -w0) (n : ℕ) (hn : n + 2 ≤ p) :
    g ^ (2 * p) * (w0 * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        v ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * blockProjectionMatrix delta5 g (w0 * E) j =
      v ^ (n + 1) * w0 * algebraMap K B (((n + 1).factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * (n + 1)) *
        blockProjectionMatrix delta5 g E (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, iterDeriv_one_mul_base delta5 g w0 E hw0]
    have hA : algebraMap K B (((Nat.factorial 1 : ℕ) : K)⁻¹) = 1 := by simp
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    linear_combination (w0 * E) * hg + (v * g ^ (2 * p + 1 - 2 * 1) * g * E) * hA +
      (g ^ (2 * p + 1 - 2 * 1) * g * E) * hWitness
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      ih (by omega), show n + 1 + 1 = n + 2 from rfl, iterDeriv_add_two_mul_base delta5 g w0 E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hfac : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul]
      congr 1
      rw [hfac, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg1 : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) := by
      rw [← sq, ← pow_add]
      congr 1
      omega
    linear_combination (v ^ (n + 2) * g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) * blockProjectionMatrix delta5 g E (n + 1)) * ha -
      (v ^ (n + 1) * v * algebraMap K B (((n + 1).factorial : K)⁻¹) * blockProjectionMatrix delta5 g E (n + 1)) * hg1 +
      (v ^ (n + 1) * algebraMap K B (((n + 1).factorial : K)⁻¹) * blockProjectionMatrix delta5 g E (n + 1) *
        g ^ (2 * p + 1 - 2 * (n + 1))) * hWitness

theorem proj_mul_base_mem_span_pow (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g w0 E : B) (hw0 : delta5 w0 = g) :
    proj p delta5 g w0 (w0 * E) ∈ Ideal.span {w0 ^ p} := by
  have h2 := hp.out.two_le
  have key := proj_partial_sum_mul_base delta5 p g w0 (-w0) E hw0 rfl (p - 2) (by omega)
  rw [show p - 2 + 2 = p by omega] at key
  rw [proj, key, neg_pow]
  refine Ideal.mem_span_singleton.mpr ⟨(-1) ^ (p - 2 + 1) * algebraMap K B (((p - 2 + 1).factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * (p - 2 + 1)) * blockProjectionMatrix delta5 g E (p - 2 + 1), ?_⟩
  have hw : w0 ^ p = w0 ^ (p - 2 + 1) * w0 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hw]
  ring

theorem proj_mul_lift_mem_span (p : ℕ) (g w0 hWLowerBound E : B) (hw1 : delta5 hWLowerBound = -(w0 ^ (p - 1) * g)) :
    proj p delta5 g w0 (hWLowerBound * E) ∈ Ideal.span {w0 ^ p, hWLowerBound} := by
  have h1 : hWLowerBound ∈ Ideal.span ({w0 ^ p, hWLowerBound} : Set B) := Ideal.subset_span (by simp)
  have h0 : w0 ^ p ∈ Ideal.span ({w0 ^ p, hWLowerBound} : Set B) := Ideal.subset_span (by simp)
  rw [proj]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj => ?_)
  · rw [mul_comm hWLowerBound E, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  · have hjLeP : j ≤ p := (Finset.mem_Ico.mp hj).2.le
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (iterDeriv_mul_lift_sub_mem_span delta5 p g w0 hWLowerBound E hw1 j)
    have hX : blockProjectionMatrix delta5 g (hWLowerBound * E) j = blockProjectionMatrix delta5 g E j * hWLowerBound + z * w0 ^ (p - j) := by
      rw [hz]
      ring
    have hPowSplit : w0 ^ p = w0 ^ j * w0 ^ (p - j) := by rw [← pow_add, Nat.add_sub_cancel' hjLeP]
    rw [hX, neg_pow]
    have hsplit : (-1) ^ j * w0 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
        (blockProjectionMatrix delta5 g E j * hWLowerBound + z * w0 ^ (p - j)) =
        ((-1) ^ j * w0 ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * blockProjectionMatrix delta5 g E j) * hWLowerBound +
        ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * z) * w0 ^ p := by
      rw [hPowSplit]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h0)

end ProjectorPropertiesStatement

theorem iteratedDerivPow : ProjectorPropertiesStatement := by
  unfold ProjectorPropertiesStatement
  intro p _ K _ _ B _ _ _ delta5 g w0 hWLowerBound _ hw0 hw1
  refine ⟨fun c u hc => ProjectorPropertiesStatement.proj_const_mul delta5 p g w0 hc u, fun u v => ProjectorPropertiesStatement.proj_add delta5 p g w0 u v,
    fun u => ProjectorPropertiesStatement.proj_sub_pow_mul_mem_span delta5 p g w0 u, fun E => ⟨?_, ProjectorPropertiesStatement.proj_mul_lift_mem_span delta5 p g w0 hWLowerBound E hw1⟩⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (ProjectorPropertiesStatement.proj_mul_base_mem_span_pow delta5 p g w0 E hw0)

end ArithmeticCore.D
