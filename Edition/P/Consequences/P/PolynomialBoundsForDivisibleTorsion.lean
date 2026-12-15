/- Reading edition
Bounds degrees of polynomial representations of scalar multiplication and uses a field
degree estimate to bound torsion cardinalities in divisible subgroups.
-/

module
public import P.Consequences.T.TorsionCountViaDegreeBounds
public import P.Consequences.P.PolynomialRepresentabilityCalculus

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.TorsionReductionAnnihilatorStatement
open MvPolynomial nonzeroAnnihilatorOfDegreeBound

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  {c : ProjectiveGroupCoords law V}

theorem polynomial_map_sub {α β : V → V} {D : ℕ} (hα : polyRepresentable c α D)
    (hβ : polyRepresentable c β D) : polyRepresentable c (fun v => α v - β v) ((lawDegree law + 2) * D) := by
  simpa using hα.sub2 hβ

theorem polynomial_map_zero_of_map {P : V → V} {d : ℕ} (hP : polyRepresentable c P d) :
    polyRepresentable c (fun _ => 0) ((lawDegree law + 2) * d) := by
  simpa using polynomial_map_sub hP hP

theorem polynomial_map_nsmul_of_lt_pow_two {P : V → V} {d : ℕ} (hP : polyRepresentable c P d) :
    ∀ t m : ℕ, m < 2 ^ t → polyRepresentable c (fun v => m • P v) ((lawDegree law + 2) ^ (4 * t + 1) * d) := by
  set E := lawDegree law + 2
  have hEBound : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using polynomial_map_zero_of_map hP
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have hdBound : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have hEA : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right hEBound (show 1 ≤ 4 * t + 1 by omega))
    have hAE : A ≤ E * A := Nat.le_mul_of_pos_left A hEBound
    have hPowBound8 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have hDataZ := (polynomial_map_zero_of_map hP).mono hEA
    have hneg : polyRepresentable c (fun v => -(k • P v)) (E * A) := by simpa using polynomial_map_sub hDataZ hK
    have heven : polyRepresentable c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := polynomial_map_sub (hK.mono hAE) hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have hTwentyFour : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hEBound (by norm_num))
    rcases hm' with rfl | rfl
    · rw [hPowBound8]; exact heven.mono hTwentyFour
    · have hNegBound2 : polyRepresentable c (fun v => -P v) (E * A) := by
        simpa using polynomial_map_sub hDataZ (hP.mono hdBound)
      have h := polynomial_map_sub heven (hNegBound2.mono (Nat.le_mul_of_pos_left _ hEBound))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, hPowBound8]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hEBound (by norm_num))

theorem polynomial_map_nsmul_id {m : ℕ} (hm : m ≠ 0) :
    polyRepresentable c (fun v : V => m • v) ((lawDegree law + 2) ^ 5 * m ^ (4 * (lawDegree law + 2))) := by
  set E := lawDegree law + 2
  have h := polynomial_map_nsmul_of_lt_pow_two (polyRepresentable_id c) (Nat.log 2 m + 1) m
    (Nat.lt_pow_succ_log_self (by norm_num) m)
  refine h.mono ?_
  have hE : E ^ 4 ≤ 2 ^ (4 * E) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 4
  have hlog : (E ^ 4) ^ Nat.log 2 m ≤ m ^ (4 * E) := by
    calc (E ^ 4) ^ Nat.log 2 m ≤ (2 ^ (4 * E)) ^ Nat.log 2 m := Nat.pow_le_pow_left hE _
      _ = (2 ^ Nat.log 2 m) ^ (4 * E) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ m ^ (4 * E) := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hm) _
  calc E ^ (4 * (Nat.log 2 m + 1) + 1) * 1 = E ^ 5 * (E ^ 4) ^ Nat.log 2 m := by
        rw [show 4 * (Nat.log 2 m + 1) + 1 = 5 + 4 * Nat.log 2 m by ring, pow_add, pow_mul, mul_one]
    _ ≤ E ^ 5 * m ^ (4 * E) := Nat.mul_le_mul_left _ hlog

theorem finite_ncard_le_of_finset_card_le {X : Type} {s : Set X} {B : ℕ}
    (h : ∀ Θ : Finset X, (Θ : Set X) ⊆ s → Θ.card ≤ B) : s.Finite ∧ s.ncard ≤ B := by
  have hfin : s.Finite := by
    by_contra hinf
    obtain ⟨t, htSpec, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have := h t htSpec
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hfin]
  exact h _ (by simp)

theorem divisible_subgroup_torsion_card_bound (c : ProjectiveGroupCoords law V) (hIndexWeightEq :
    rationalSubfieldDegreeBound) (W : AddSubgroup V)
    (hW : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite ∧
      {w : W | m • w = 0}.ncard ≤ C * m ^ (4 * (lawDegree law + 2) * (r + 1)) := by
  obtain ⟨C₁, hC₁⟩ := exists_kernel_translation_card_bound c hIndexWeightEq (W : Set V)
  set E := lawDegree law + 2
  refine ⟨C₁ * (E ^ 5) ^ (r + 1), fun m hm => finite_ncard_le_of_finset_card_le fun Θ hΘ => ?_⟩
  let α : V →+ V := AddMonoidHom.mk' (fun v => m • v) fun a b => smul_add m a b
  have hα : polyRepresentable c α (E ^ 5 * m ^ (4 * E)) := polynomial_map_nsmul_id hm
  have hD : 0 < E ^ 5 * m ^ (4 * E) := by positivity
  have hCompat : α '' (W : Set V) = W := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact W.nsmul_mem hw m
    · intro hWitness
      obtain ⟨w', hw', hmw⟩ := hW m hm v hWitness
      exact ⟨w', hw', hmw⟩
  have hdim : dim c (W : Set V) ≤ dim c (α '' (W : Set V)) := by rw [hCompat]
  have hcard := hC₁ _ α hD hα hdim (Θ.map (Function.Embedding.subtype _))
    (fun t ht => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ht
      refine ⟨w.2, ?_⟩
      have h0 : m • w = 0 := hΘ hw
      exact congrArg Subtype.val h0)
    (fun a ha t ht => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 ht
      exact W.add_mem ha w.2)
  rw [Finset.card_map] at hcard
  have hd : dim c (W : Set V) ≤ r + 1 := by
    classical
    exact Nat.findGreatest_le _
  refine hcard.trans ?_
  calc C₁ * (E ^ 5 * m ^ (4 * E)) ^ dim c (W : Set V) ≤ C₁ * (E ^ 5 * m ^ (4 * E)) ^ (r + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hd)
    _ = C₁ * (E ^ 5) ^ (r + 1) * m ^ (4 * E * (r + 1)) := by rw [mul_pow, ← pow_mul]; ring

end ArithmeticResults.LogCotangent2.TorsionReductionAnnihilatorStatement
