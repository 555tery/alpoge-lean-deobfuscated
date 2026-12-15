/- Reading edition
Shows that a residue functional on the reciprocal of a nonempty product of supported
linear factors gives one for a singleton and zero otherwise.
-/

module
public import P.Arithmetic.F.FilteredChartTreeStatements

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

private lemma sub_algebra_map_ne_zero_of_transcendental {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}
    (hx : Transcendental k x) (b : k) : x - algebraMap k K b ≠ 0 :=
  fun h => hx (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap b)

private lemma residue_inv_product_of_length {k K : Type} [Field k] [Field K] [Algebra k K]
    {R : K →ₗ[k] k} {x : K} {B : Set k} (hR : IsResidueFunctional k R x B) (n : ℕ) :
    ∀ L : List k, L.length = n → L ≠ [] → (∀ b ∈ L, b ∈ B) →
      R (L.map fun b => x - algebraMap k K b).prod⁻¹ = if L.length = 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hL hB
  obtain ⟨b, M, rfl⟩ := List.exists_cons_of_ne_nil hL
  have hb : b ∈ B := hB b List.mem_cons_self
  by_cases hM : ∀ c ∈ M, c = b
  · have hrep : b :: M = List.replicate (M.length + 1) b :=
      List.eq_replicate_iff.2 ⟨rfl, by simpa using hM⟩
    rw [hrep, List.map_replicate, List.prod_replicate, List.length_replicate]
    by_cases hMBound : M = []
    · subst hMBound
      simpa using hR.one b hb
    · have h2 : 2 ≤ M.length + 1 := by
        have := List.length_pos_of_ne_nil hMBound
        omega
      rw [hR.high b hb _ h2]
      simp [hMBound]
  · push Not at hM
    obtain ⟨b', hFirstProperty, hNonzero⟩ := hM
    set f : k → K := fun c => x - algebraMap k K c
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hFirstProperty
    set M' := s ++ t
    have hRewrite2 : List.Perm (b :: s ++ b' :: t) (b :: b' :: M') := List.perm_middle.cons b
    have hlen : (b :: s ++ b' :: t).length = M'.length + 2 := by simp [M']; omega
    have hB' : ∀ c ∈ M', c ∈ B := fun c hc => hB c (by simp [M'] at hc ⊢; tauto)
    have hbPrimeB : b' ∈ B := hB b' (by simp)
    have hVal2 (c : k) (hc : c ∈ B) : R (f c * (M'.map f).prod)⁻¹ =
        if M'.length + 1 = 1 then 1 else 0 := by
      have := ih (M'.length + 1) (by simp [M'] at hn ⊢; omega) (c :: M') rfl (List.cons_ne_nil _ _)
        (by simpa [hc] using hB')
      simpa using this
    have hP : (M'.map f).prod ≠ 0 := List.prod_ne_zero (by
      simp only [List.mem_map, not_exists, not_and]
      exact fun c _ => sub_algebra_map_ne_zero_of_transcendental hR.transcendental c)
    have hfb : f b ≠ 0 := sub_algebra_map_ne_zero_of_transcendental hR.transcendental b
    have hLinearApproach2 : f b' ≠ 0 := sub_algebra_map_ne_zero_of_transcendental hR.transcendental b'
    have hsplit : (f b * (f b' * (M'.map f).prod))⁻¹ =
        (b - b')⁻¹ • ((f b * (M'.map f).prod)⁻¹ - (f b' * (M'.map f).prod)⁻¹) := by
      have hd : algebraMap k K (b - b') ≠ 0 := by
        rw [map_ne_zero]
        exact sub_ne_zero.2 hNonzero.symm
      rw [Algebra.smul_def, map_inv₀]
      field_simp
      simp only [f, map_sub]
      ring
    rw [← List.cons_append, (hRewrite2.map f).prod_eq, List.map_cons, List.map_cons,
      List.prod_cons, List.prod_cons, hsplit, map_smul, map_sub, hVal2 b hb, hVal2 b' hbPrimeB,
      sub_self, smul_zero, hlen]
    simp

theorem residue_inv_linear_factor_product : residueInverseLinearProduct :=
  fun _ _ _ _ _ _ _ _ hR L hL hB => residue_inv_product_of_length hR L.length L rfl hL hB

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
