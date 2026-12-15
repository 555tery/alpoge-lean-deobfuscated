/- Reading edition
Uses stabilization of maximal nonexceptional subtuple sizes to select coordinates that
remain nonexceptional at a larger scale and give bounded relations for every original
coordinate.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants
import P.Vojta.B.BoundedIntegerPolynomialClosure

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial ArithmeticCore.V.Vojta

private theorem add_le_iterate {G : ℕ → ℕ} (hG : ArithmeticCore.V.Vojta.Good G) (k b : ℕ) : b + k ≤ G^[k] b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[k] b + 2 ≤ (G^[k] b + 2) ^ (G^[k] b + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G^[k] b)
    omega

private theorem iterate_le_iterate12 {G : ℕ → ℕ} (hG : ArithmeticCore.V.Vojta.Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact le_trans (Nat.le_add_right _ _) (add_le_iterate hG c _)

private theorem exceptional_mono5 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, (polynomial_bound_properties2 σ σ e e' H H).1 h hb, hz⟩

private theorem not_exceptional_empty_tuple (e : ℕ) {F : Type} [Field F] [CharZero F] (t : Fin 0 → F) :
    ¬ Exceptional2 e t := by
  rintro ⟨H, hH, -, hz⟩
  rw [H.eq_C_of_isEmpty, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_eq_zero] at hz
  exact hH (by rw [H.eq_C_of_isEmpty, hz, C_0])

private theorem exists_adjacent_eq_of_antitone {r : ℕ → ℕ} {N : ℕ} (hr : ∀ i, r (i + 1) ≤ r i) (h0 : r 0 ≤ N) :
    ∃ i ≤ N, r (i + 1) = r i := by
  by_contra hc
  push Not at hc
  have key : ∀ i ≤ N + 1, r i + i ≤ r 0 := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      intro hk
      have := hc k (by omega)
      have := hr k
      have := ih (by omega)
      omega
  have := key (N + 1) le_rfl
  omega

private theorem hundred_mul_add_le_iterate_99 {G : ℕ → ℕ} (hG : ArithmeticCore.V.Vojta.Good G) (g : ℕ) : 100 * (g + 100) ≤ G^[99] g := by
  have hx : g + 98 ≤ G^[98] g := add_le_iterate hG 98 g
  rw [Function.iterate_succ_apply']
  set x := G^[98] g
  have h1 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (x + 2) ^ (x + 2) ≤ G x := hG.2 x
  nlinarith

private theorem algOfSize_of_mem_range {s n N : ℕ} (hs : 2 ≤ s) {F : Type} [Field F] (y : Fin N → F) (T : Fin n → Fin N)
    (p : Fin N) (j : Fin n) (hj : T j = p) : AlgOfSize2 s (y ∘ T) (y p) := by
  refine ⟨X none - X (some j), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]
    intro h
    exact Option.some_ne_none j (X_injective h).symm
  · have hA := polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 s (X none) (-X (some j))
    have hB := polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 s (X (some j)) 0
    have h2 : Bounded2 (1 + 1) (X none + -X (some j) : MvPolynomial (Option (Fin n)) ℤ) :=
      hA.2.2.2.2.2.1 (hA.2.2.1 none) (hB.2.2.2.2.1 (hB.2.2.1 (some j)))
    rw [← sub_eq_add_neg] at h2
    exact (polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 2 s _ 0).1 hs h2
  · simp [hj]

private theorem alg_of_size_of_exceptional_cons {s n N : ℕ} {F : Type} [Field F] (y : Fin N → F)
    (T : Fin n → Fin N) (p : Fin N) (h : Exceptional2 s (y ∘ Fin.cons p T)) : AlgOfSize2 s (y ∘ T) (y p) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (Fin.cons none some : Fin (n + 1) → Option (Fin n)) :=
    Fin.cons_injective_iff.2 ⟨by simp, Option.some_injective _⟩
  refine ⟨rename (Fin.cons none some) H, ?_, ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero]))
  · exact (polynomial_bound_properties2 (Fin (n + 1)) (Option (Fin n)) s s H H).2.2.2.2.2.2.2.2.2.1 hb (Fin.cons none some)
  · have hcomp : (fun o : Option (Fin n) => o.elim (y p) (y ∘ T)) ∘ Fin.cons none some = y ∘ Fin.cons p T := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp
    rw [aeval_rename, hcomp]
    exact hz

theorem independent_specialization_at_jump : IndependentSpecializationAtJump := by
  classical
  intro G hG g N F _ _ y hN
  let e : ℕ → ℕ := fun i => G^[99 * i + 1] g
  let Free : ℕ → ℕ → Prop := fun l n => ∃ T : Fin n → Fin N, Function.Injective T ∧ ¬ Exceptional2 l (y ∘ T)
  let r : ℕ → ℕ := fun i => Nat.findGreatest (Free (e i)) N
  have hZeroCondition : ∀ l, Free l 0 := fun l => ⟨Fin.elim0, fun a => a.elim0, not_exceptional_empty_tuple l _⟩
  have he : ∀ i, G^[99] (e i) = e (i + 1) := by
    intro i
    simp only [e, ← Function.iterate_add_apply]
    congr 1
    ring
  have hmono : ∀ i, r (i + 1) ≤ r i := by
    intro i
    refine Nat.findGreatest_mono_left (fun n ⟨T, hT, hx⟩ => ⟨T, hT, fun hex => hx ?_⟩) N
    exact exceptional_mono5 (by rw [← he]; exact le_trans (Nat.le_add_right _ _) (add_le_iterate hG 99 _)) hex
  obtain ⟨i, upperScaleNN, hi⟩ := exists_adjacent_eq_of_antitone hmono (Nat.findGreatest_le N)
  obtain ⟨T, hT, hx⟩ := Nat.findGreatest_spec (P := Free (e (i + 1))) (Nat.zero_le N) (hZeroCondition _)
  have hSqrtLe4 : 2 ≤ e i := by
    have h1 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 g
    have h3 := iterate_le_iterate12 hG (i := 1) (j := 99 * i + 1) (by omega) g
    simp only [Function.iterate_one] at h3
    simp only [e]
    omega
  refine ⟨e i, r (i + 1), T, le_trans (Nat.le_add_right _ _) (add_le_iterate hG _ _), Nat.findGreatest_le N,
      ?_, by rw [he]; exact hx, fun p => ?_⟩
  · rw [he]
    refine iterate_le_iterate12 hG ?_ g
    have := hundred_mul_add_le_iterate_99 hG g
    omega
  · by_cases hp : p ∈ Set.range T
    · obtain ⟨j, hj⟩ := hp
      exact algOfSize_of_mem_range hSqrtLe4 y T p j hj
    · have hinj : Function.Injective (Fin.cons p T : Fin (r (i + 1) + 1) → Fin N) :=
        Fin.cons_injective_iff.2 ⟨hp, hT⟩
      have hle : r (i + 1) + 1 ≤ N := Fin.le_of_injective _ hinj
      have hlt : r i < r (i + 1) + 1 := by omega
      have hnot : ¬ Free (e i) (r (i + 1) + 1) := Nat.findGreatest_is_greatest hlt hle
      refine alg_of_size_of_exceptional_cons y T p ?_
      by_contra hex
      exact hnot ⟨Fin.cons p T, hinj, hex⟩

end ArithmeticCore.MilnorWood2.Cone
