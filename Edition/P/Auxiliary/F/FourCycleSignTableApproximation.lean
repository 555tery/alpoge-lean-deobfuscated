/- Reading edition
Defines four-cycle sign contractions, bounds their magnitude, and shows how padding index
sets and enlarging the input alphabet affect approximation costs.
-/

module

public import P.Auxiliary.S.SignTensorApproximationHardness
public import P.Auxiliary.B.BoundedTensorExpansionsModuloOne

@[expose] public section

open Finset

namespace AuxiliaryTheory.FourPointObstruction.FourCycleApproximation

variable {X Y R A B A' B' : Type}

def fourCycleIndicator [DecidableEq X] (x : Fin 4 → X) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def cycleContraction [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) : ℤ :=
  ∑ hV01, ∑ i₂₃, ∑ cellThree, ∑ cellTwo, (T 0 (x 0) hV01 cellThree : ℤ) * (T 1 (x 1) hV01 cellTwo : ℤ) *
    (T 2 (x 2) i₂₃ cellTwo : ℤ) * (T 3 (x 3) i₂₃ cellThree : ℤ)

theorem eval_eq_table_div_pow {N : ℕ} (t : SignTable N) (x : Fin 4 → Fin (2 ^ N)) :
    t.value2 x = cycleContraction t.table x / 2 ^ t.h := by
  simp [SignTable.value2, cycleContraction]

theorem abs_cycle_contraction_le [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) :
    |cycleContraction T x| ≤ (Fintype.card A * Fintype.card B : ℕ) ^ 2 := by
  have one : ∀ a b c d : SignType, |(a : ℤ) * b * c * d| ≤ 1 := by decide
  have step : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ) (c : ℤ), (∀ i, |f i| ≤ c) → |∑ i, f i| ≤ Fintype.card ι * c :=
    fun f c h => (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_card_nsmul univ _ c fun i _ => h i)
  refine (step _ _ fun _ => step _ _ fun _ => step _ _ fun _ => step _ _ fun _ => one ..).trans_eq ?_
  push_cast
  ring

private theorem sum_eq_sum_of_zero_off_range [Fintype A] [Fintype A'] {e : A → A'} (he : Function.Injective e) (f : A' → ℤ)
    (h : ∀ a', a' ∉ Set.range e → f a' = 0) : ∑ a', f a' = ∑ a, f (e a) :=
  (Fintype.sum_of_injective e he _ _ h fun _ => rfl).symm

private theorem cycle_contraction_extend_right [Fintype A] [Fintype B] [Fintype B'] (T : Fin 4 → X → A → B → SignType)
    {e : B → B'} (he : Function.Injective e) :
    cycleContraction (fun v x i => Function.extend e (T v x i) 0) = cycleContraction T := by
  have h0 : ∀ (g : B → SignType) (k : B'), k ∉ Set.range e → Function.extend e g 0 k = 0 :=
    fun g k hk => Function.extend_apply' _ _ _ hk
  funext x
  refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
  rw [sum_eq_sum_of_zero_off_range he _ fun k hk => by simp [h0 _ k hk]]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_sum_of_zero_off_range he _ fun k hk => by simp [h0 _ k hk]]
  simp only [he.extend_apply]

private theorem cycle_contraction_extend_left [Fintype A] [Fintype A'] [Fintype B] (T : Fin 4 → X → A → B → SignType)
    {e : A → A'} (he : Function.Injective e) :
    cycleContraction (fun v x => Function.extend e (T v x) 0) = cycleContraction T := by
  have h0 : ∀ (g : A → B → SignType) (i : A'), i ∉ Set.range e → Function.extend e g 0 i = 0 :=
    fun g i hi => Function.extend_apply' _ _ _ hi
  funext x
  unfold cycleContraction
  rw [sum_eq_sum_of_zero_off_range he _ fun i hi => by simp [h0 _ i hi]]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_sum_of_zero_off_range he _ fun i hi => by simp [h0 _ i hi]]
  simp only [he.extend_apply]

def IsCycleContraction (N : ℕ) (f : (Fin 4 → X) → ℤ) : Prop :=
  ∃ p ≤ N, ∃ T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType, f = cycleContraction T

theorem is_cycle_contraction_of_card_le [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) {p q N : ℕ} (hN : p + q ≤ N)
    (hA : Fintype.card A ≤ 2 ^ p) (hB : Fintype.card B ≤ 2 ^ q) : IsCycleContraction N (cycleContraction T) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Fin (2 ^ p)) (by simpa using hA)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := B) (β := Fin (2 ^ (N - p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact ⟨p, by omega, _, ((cycle_contraction_extend_left _ e.injective).trans (cycle_contraction_extend_right T e'.injective)).symm⟩

theorem IsCycleContraction.mono {N N' : ℕ} {f : (Fin 4 → X) → ℤ} (h : IsCycleContraction N f) (hN : N ≤ N') :
    IsCycleContraction N' f := by
  obtain ⟨p, hp, T, rfl⟩ := h
  exact is_cycle_contraction_of_card_le T (p := p) (q := N - p) (by omega) (by simp) (by simp)

theorem IsCycleContraction.sub2 {N : ℕ} {f : (Fin 4 → X) → ℤ} (h : IsCycleContraction N f) (a : Fin 4 → Y → SignType) (g : Y → X) :
    IsCycleContraction N fun y => (∏ v, (a v (y v) : ℤ)) * f fun v => g (y v) := by
  obtain ⟨p, hp, T, rfl⟩ := h
  refine ⟨p, hp, fun v y i k => a v y * T v (g y) i k, funext fun y => ?_⟩
  simp only [cycleContraction, mul_sum, SignType.coe_mul, Fin.prod_univ_four]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

def HasCycleApproximation (X : Type) [DecidableEq X] (N : ℕ) (J θ acc : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin 4 → X) → ℤ) (h : ι → ℕ) (Z : (Fin 4 → X) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, IsCycleContraction N (f i)) ∧
    ∀ x, |θ * fourCycleIndicator x - ∑ i, (f i x : ℝ) / 2 ^ h i - Z x| ≤ acc

variable {N n : ℕ} {J θ acc : ℝ}

theorem HasCycleApproximation.to_sign_table_approximation (h : HasCycleApproximation (Fin (2 ^ n)) N J θ acc) (hN : N ≤ n) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J ∧ approxBySignTables n J' θ acc := by
  obtain ⟨ι, _, f, e, Z, hIndexJ, hf, h⟩ := h
  choose p hp T hT using fun i => (hf i).mono hN
  let t : ι → SignTable n := fun i => ⟨p i, hp i, e i, T i⟩
  refine ⟨_, hIndexJ, fun j => t ((Fintype.equivFin ι).symm j), Z, fun x => ?_⟩
  rw [(Fintype.equivFin ι).symm.sum_comp fun i => (t i).value2 x]
  simpa only [eval_eq_table_div_pow, t, ← hT, diagonalIndicator2, fourCycleIndicator] using h x

private theorem sum_pair_indicators_eq_diagonal [Fintype R] [DecidableEq R] (x : Fin 4 → R) :
    ∑ a : R × R, ∏ v, (((if x v = ![a.1, a.2, a.1, a.2] v then 1 else 0 : SignType) : ℤ)) = fourCycleIndicator x := by
  rw [Fintype.sum_eq_single (x 0, x 1)]
  · by_cases h0 : x 0 = x 2 <;> by_cases h1 : x 1 = x 3 <;> simp [fourCycleIndicator, Fin.prod_univ_four, h0, h1, eq_comm]
  · rintro ⟨a, b⟩ hab
    by_cases h0 : x 0 = a <;> by_cases h1 : x 1 = b <;> simp_all [Fin.prod_univ_four]

theorem HasCycleApproximation.of_equiv_prod [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R] (h :
    HasCycleApproximation X N J θ acc)
    (e : Y ≃ X × R) : HasCycleApproximation Y N (J * Fintype.card R ^ 2) θ acc := by
  obtain ⟨ι, _, f, d, Z, hIndexJ, hf, h⟩ := h
  refine ⟨ι × R × R, inferInstance, _, fun i => d i.1,
    fun y => fourCycleIndicator (fun v => (e (y v)).2) * Z fun v => (e (y v)).1, ?_,
    fun i => (hf i.1).sub2 (fun v y => if (e y).2 = ![i.2.1, i.2.2, i.2.1, i.2.2] v then 1 else 0) fun y => (e y).1,
    fun y => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, ← sq]
    push_cast
    gcongr
  · have hc : fourCycleIndicator y = fourCycleIndicator (fun v => (e (y v)).2) * fourCycleIndicator fun v => (e (y v)).1 := by
      simp only [fourCycleIndicator, ← e.injective.eq_iff (a := y _), Prod.ext_iff, ite_zero_mul_ite_zero, mul_one]
      exact if_congr (by tauto) rfl rfl
    have hs := sum_pair_indicators_eq_diagonal fun v => (e (y v)).2
    have hle : |(fourCycleIndicator (fun v => (e (y v)).2) : ℝ)| ≤ 1 := by
      unfold fourCycleIndicator
      split_ifs <;> simp
    have := mul_le_mul hle (h fun v => (e (y v)).1) (abs_nonneg _) zero_le_one
    rw [one_mul, ← abs_mul] at this
    convert this using 2
    rw [Fintype.sum_prod_type, hc, mul_sub, mul_sub, mul_sum]
    simp only [Int.cast_mul, mul_div_assoc, ← sum_mul, ← Int.cast_sum, hs]
    ring

end AuxiliaryTheory.FourPointObstruction.FourCycleApproximation
