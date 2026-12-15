/- Reading edition
Constructs a periodic mod 24 weight on ℤ³ for n ∈ {1,7,13,19} whose square detects norm
conditions, and shows it is an eigenvector of twisted finite Fourier transforms via CRT
splitting.
-/

module
public import P.Consequences.T.ThetaSeriesAndCyclotomicHeightEstimates

@[expose] public section

namespace ArithmeticResults

open Complex Finset Matrix Real

namespace ThetaWeightExists

def sign3 (a : ZMod 3) : ℤ := ![0, 1, -1] a

def char3Weight (u : Fin 3 → ZMod 3) : ℤ :=
  if u 0 + u 1 + u 2 = 0 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 2 then sign3 (u 0 - u 1) else 0

def char8A (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, -1, 0, 1] a

def char8B (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, 1, 0, -1] a

def char8C (c : ZMod 8) : ℤ := ![1, 0, 1, 0, -1, 0, -1, 0] c

def sqMod16 (a : ZMod 8) : ZMod 16 := ![0, 1, 4, 9, 0, 9, 4, 1] a

def char8Triple (a b c : ZMod 8) : ℤ :=
  char8A a * if c = 0 ∨ c = 4 then char8C c else char8B a * char8B b * char8C c

def char8Weight (n : ℕ) (w : Fin 3 → ZMod 8) : ℤ :=
  if 4 * (w 0 + w 1 + w 2) = 0 ∧
      sqMod16 (w 0) + sqMod16 (w 1) + sqMod16 (w 2) = 2 * (n : ZMod 16) then
    if 4 * w 2 = 0 then char8Triple (w 0) (w 1) (w 2)
    else if 4 * w 0 = 0 then char8Triple (w 1) (w 2) (w 0) else char8Triple (w 2) (w 0) (w 1)
  else 0

def weight24 (n : ℕ) (v : Fin 3 → ℤ) : ℤ :=
  char3Weight (fun i => (v i : ZMod 3)) * char8Weight n (fun i => (v i : ZMod 8))

def thetaCharacterTable (c : Fin 6) (a : ZMod 8) : ℤ :=
  ![![0, 1, 0, -1, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1, 0, -1], ![0, 1, 0, -1, 0, 1, 0, -1],
    ![0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, -1, 0]] c a

def charTablePerm : Fin 6 → Fin 6 := ![0, 1, 5, 4, 3, 2]

def thetaWeightResidues : Fin 6 → ZMod 8 := ![1, 1, 2, 0, 1, 1]

def permIndex (n : ℕ) (j : Fin 6) (i : Fin 3) : Fin 6 :=
  if n = 1 ∨ n = 13 then ![![4, 0, 3], ![4, 3, 0], ![3, 4, 0], ![0, 4, 3], ![0, 3, 4], ![3, 0, 4]] j i
  else ![![5, 1, 2], ![5, 2, 1], ![2, 5, 1], ![1, 5, 2], ![1, 2, 5], ![2, 1, 5]] j i

def permSign (n : ℕ) (j : Fin 6) : ℤ := if (n = 7 ∨ n = 13) ∧ j.val % 2 = 1 then -1 else 1

def globalSign (n : ℕ) : ℤ := if n = 1 ∨ n = 19 then 1 else -1

theorem vec3_eta {α : Type*} (w : Fin 3 → α) : ![w 0, w 1, w 2] = w := by
  ext i; fin_cases i <;> rfl

theorem char3Weight_sq (a b c : ZMod 3) :
    char3Weight ![a, b, c] ^ 2 = if a + b + c = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 2 then 1 else 0 := by
  revert a b c; decide +kernel

theorem char8Weight_sq {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    char8Weight n ![a, b, c] ^ 2 = if 4 * (a + b + c) = 0 ∧
      sqMod16 a + sqMod16 b + sqMod16 c = 2 * (n : ZMod 16) then 1 else 0 := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem sqMod16_val (r : ZMod 16) : sqMod16 (r.val : ZMod 8) = r ^ 2 := by
  revert r; decide +kernel

theorem sqMod16_intCast (z : ℤ) : sqMod16 (z : ZMod 8) = ((z ^ 2 : ℤ) : ZMod 16) := by
  have h : (((z : ZMod 16).cast : ZMod 8)) = (z : ZMod 8) := ZMod.cast_intCast (by norm_num) z
  rw [ZMod.cast_eq_val] at h
  rw [← h, sqMod16_val]; push_cast; rfl

theorem char8Weight_decomp {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    2 * char8Weight n ![a, b, c] = ∑ j, permSign n j * ∏ i, thetaCharacterTable (permIndex n j i) (![a, b, c] i) := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem char8Weight_perm_decomp {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    ∑ j, permSign n j * ∏ i, thetaCharacterTable (charTablePerm (permIndex n j i)) (![a, b, c] i) =
      2 * globalSign n * char8Weight n ![a, b, c] := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem char8_fiber_shift (c : Fin 6) (s x : ZMod 8) (hs : s ^ 2 = 1) (k : ZMod 8) :
    (∑ a ∈ univ.filter (fun a => s * x * a = k + 4), thetaCharacterTable c a) -
        thetaCharacterTable (charTablePerm c) x * ∑ a ∈ univ.filter (fun a => s * thetaWeightResidues c * a =
            k + 4), thetaCharacterTable c a =
      (∑ a ∈ univ.filter (fun a => s * x * a = k), thetaCharacterTable c a) -
        thetaCharacterTable (charTablePerm c) x * ∑ a ∈ univ.filter (fun a => s * thetaWeightResidues c * a =
            k), thetaCharacterTable c a := by
  revert c s x k; decide +kernel

theorem char3_fiber_const (t a b c : ZMod 3) (ht : t ≠ 0) (k : ZMod 3) :
    (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = k),
        char3Weight ![u.1, u.2.1, u.2.2]) - char3Weight ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = k),
          char3Weight ![u.1, u.2.1, u.2.2] =
      (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = 0),
        char3Weight ![u.1, u.2.1, u.2.2]) - char3Weight ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = 0),
          char3Weight ![u.1, u.2.1, u.2.2] := by
  revert t a b c k; decide +kernel

theorem fin24_crt_injective : ∀ a b : Fin 24, ((a : ℕ) : ZMod 3) = ((b : ℕ) : ZMod 3) →
    ((a : ℕ) : ZMod 8) = ((b : ℕ) : ZMod 8) → a = b := by
  decide +kernel

theorem weight24_periodic (n : ℕ) (v w : Fin 3 → ℤ) : weight24 n (v + 24 • w) = weight24 n v := by
  have h3 : (24 : ZMod 3) = 0 := by decide
  have hMulLe33 : (24 : ZMod 8) = 0 := by decide
  simp [weight24, h3, hMulLe33]

theorem weight24_sq {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (v : Fin 3 → ℤ) :
    weight24 n v ^ 2 = if (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] then 1 else 0 := by
  have e3 : char3Weight (fun i => (v i : ZMod 3)) ^ 2 = _ := char3Weight_sq (v 0) (v 1) (v 2)
  have hProduct4 : char8Weight n (fun i => (v i : ZMod 8)) ^ 2 = _ := char8Weight_sq hn (v 0) (v 1) (v 2)
  have one_le_I_two := ZMod.intCast_eq_intCast_iff' (v 0 + v 1 + v 2) 0 3
  have alpha_add_three_le_two_pow_I_two := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) 2 3
  have one_le_second_constant := ZMod.intCast_eq_intCast_iff' (4 * (v 0 + v 1 + v 2)) 0 8
  have scaled_second_constant_le_aux := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) (2 * n) 16
  push_cast at one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant scaled_second_constant_le_aux
  rw [weight24, mul_pow, e3, hProduct4, sqMod16_intCast, sqMod16_intCast, sqMod16_intCast]
  push_cast
  simp only [one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux]
  have hq : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hq, Fin.sum_univ_three]
  unfold Int.ModEq
  generalize v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = q
  generalize v 0 + v 1 + v 2 = s
  rcases hn with rfl | rfl | rfl | rfl <;> split_ifs <;> omega

theorem sum_char_group_by_value {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m] (f : ι → ℤ) (e : ι → ZMod m) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) =
      ∑ k, ((∑ i ∈ univ.filter (fun i => e i = k), f i : ℤ) : ℂ) * ZMod.stdAddChar k := by
  rw [← Finset.sum_fiberwise univ e]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem sum_char8_period4_zero (d : ZMod 8 → ℤ) (hd : ∀ k, d (k + 4) = d k) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h4 : (ZMod.stdAddChar (4 : ZMod 8) : ℂ) = -1 := by
    rw [ZMod.stdAddChar_apply, show (4 : ZMod 8) = ((4 : ℤ) : ZMod 8) by norm_num, ZMod.toCircle_intCast,
      show 2 * (π : ℂ) * I * ((4 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) = π * I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have h := Fintype.sum_equiv (Equiv.addRight (4 : ZMod 8))
    (fun k => (d (k + 4) : ℂ) * ZMod.stdAddChar (k + 4)) (fun k => (d k : ℂ) * ZMod.stdAddChar k)
    (fun _ => by simp only [Equiv.coe_addRight])
  simp only [hd, AddChar.map_add_eq_mul, h4, mul_neg, mul_one, sum_neg_distrib] at h
  linear_combination -h / 2

theorem sum_char3_const_zero (d : ZMod 3 → ℤ) (hd : ∀ k, d k = d 0) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 one_ne_zero)
  simp only [AddChar.mulShift_apply, one_mul] at h
  rw [sum_congr rfl fun k _ => by rw [hd k], ← mul_sum, h, mul_zero]

theorem char8_sum_eq_of_fiber {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 8) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k + 4), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k + 4), f' i =
      (∑ i ∈ univ.filter (fun i => e i = k), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, sum_char_group_by_value f e, sum_char_group_by_value f' e', mul_sum, ← sum_sub_distrib]
  convert sum_char8_period4_zero (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem char3_sum_eq_of_fiber {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 3) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i =
      (∑ i ∈ univ.filter (fun i => e i = 0), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = 0), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, sum_char_group_by_value f e, sum_char_group_by_value f' e', mul_sum, ← sum_sub_distrib]
  convert sum_char3_const_zero (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem sum_fin3_eq_sum_triple {α M : Type*} [Fintype α] [AddCommMonoid M] (F : (Fin 3 → α) → M) :
    ∑ u, F u = ∑ p : α × α × α, F ![p.1, p.2.1, p.2.2] :=
  Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2), fun p => ![p.1, p.2.1, p.2.2], fun u => vec3_eta u,
    fun _ => rfl⟩ _ _ fun u => congrArg F (vec3_eta u).symm

noncomputable def gauss3 (t : ZMod 3) : ℂ :=
  ∑ u : Fin 3 → ZMod 3, (char3Weight u : ℂ) * ZMod.stdAddChar (t * (![2, 1, 0] ⬝ᵥ u))

theorem char3_fourier (t : ZMod 3) (ht : t ≠ 0) (x : Fin 3 → ZMod 3) :
    ∑ u : Fin 3 → ZMod 3, (char3Weight u : ℂ) * ZMod.stdAddChar (t * (x ⬝ᵥ u)) =
      char3Weight x * gauss3 t := by
  have key := char3_sum_eq_of_fiber (fun u : ZMod 3 × ZMod 3 × ZMod 3 => char3Weight ![u.1, u.2.1, u.2.2])
    (fun u => char3Weight ![u.1, u.2.1, u.2.2]) (fun u => t * (x 0 * u.1 + x 1 * u.2.1 + x 2 * u.2.2))
    (fun u => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2)) (char3Weight ![x 0, x 1, x 2])
    (char3_fiber_const t (x 0) (x 1) (x 2) ht)
  rw [vec3_eta] at key
  rw [gauss3, sum_fin3_eq_sum_triple, sum_fin3_eq_sum_triple]
  convert key using 4 <;> simp [dotProduct, Fin.sum_univ_three]

noncomputable def gauss8 (c : Fin 6) (s : ZMod 8) : ℂ :=
  ∑ a, (thetaCharacterTable c a : ℂ) * ZMod.stdAddChar (s * thetaWeightResidues c * a)

theorem char8_fourier (c : Fin 6) (s : ZMod 8) (hs : s ^ 2 = 1) (x : ZMod 8) :
    ∑ a, (thetaCharacterTable c a : ℂ) * ZMod.stdAddChar (s * x * a) = thetaCharacterTable (charTablePerm c) x * gauss8 c s :=
  char8_sum_eq_of_fiber (thetaCharacterTable c) (thetaCharacterTable c) (fun a => s * x * a) (fun a => s * thetaWeightResidues c * a)
    (thetaCharacterTable (charTablePerm c) x) (char8_fiber_shift c s x hs)

theorem fourier_prod_split (s : ZMod 8) (x : Fin 3 → ZMod 8) (f : Fin 3 → ZMod 8 → ℤ) :
    ∑ w : Fin 3 → ZMod 8, (∏ i, (f i (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      ∏ i, ∑ a, (f i a : ℂ) * ZMod.stdAddChar (s * x i * a) := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun w _ => ?_
  simp only [dotProduct, Fin.sum_univ_three, Fin.prod_univ_three, mul_add, mul_assoc,
    AddChar.map_add_eq_mul]
  ring

theorem gauss8_prod_indep {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (j : Fin 6) :
    ∏ i, gauss8 (permIndex n j i) s = ∏ i, gauss8 (permIndex n 0 i) s := by
  rcases hn with rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [permIndex, Fin.prod_univ_three, mul_comm, mul_left_comm, mul_assoc]

theorem char8Weight_fourier {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (hs : s ^ 2 = 1)
    (x : Fin 3 → ZMod 8) :
    ∑ w : Fin 3 → ZMod 8, (char8Weight n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      char8Weight n x * (globalSign n * ∏ i, gauss8 (permIndex n 0 i) s) := by
  have hB : ∀ w : Fin 3 → ZMod 8, (char8Weight n w : ℂ) =
      ∑ j, (permSign n j : ℂ) / 2 * ∏ i, (thetaCharacterTable (permIndex n j i) (w i) : ℂ) := by
    intro w
    have h := char8Weight_decomp hn (w 0) (w 1) (w 2)
    rw [vec3_eta] at h
    have h' := congrArg (fun z : ℤ => (z : ℂ)) h
    push_cast at h'
    have e : ∑ j, (permSign n j : ℂ) / 2 * ∏ i, (thetaCharacterTable (permIndex n j i) (w i) : ℂ) =
        (∑ j, (permSign n j : ℂ) * ∏ i, (thetaCharacterTable (permIndex n j i) (w i) : ℂ)) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by ring
    rw [e, ← h']
    ring
  have step : ∀ j, ∑ w : Fin 3 → ZMod 8, (∏ i, (thetaCharacterTable (permIndex n j i) (w i) : ℂ)) *
      ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
        (∏ i, (thetaCharacterTable (charTablePerm (permIndex n j i)) (x i) : ℂ)) * ∏ i, gauss8 (permIndex n 0 i) s := by
    intro j
    rw [fourier_prod_split]
    simp only [char8_fourier _ s hs]
    rw [prod_mul_distrib, gauss8_prod_indep hn]
  have h := char8Weight_perm_decomp hn (x 0) (x 1) (x 2)
  rw [vec3_eta] at h
  have h' := congrArg (fun z : ℤ => (z : ℂ)) h
  push_cast at h'
  calc ∑ w : Fin 3 → ZMod 8, (char8Weight n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w))
      = ∑ w : Fin 3 → ZMod 8, ∑ j, (permSign n j : ℂ) / 2 *
          ((∏ i, (thetaCharacterTable (permIndex n j i) (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w))) := by
        refine sum_congr rfl fun w _ => ?_
        rw [hB w, sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, (permSign n j : ℂ) / 2 * ((∏ i, (thetaCharacterTable (charTablePerm (permIndex n j i)) (x i) : ℂ)) *
          ∏ i, gauss8 (permIndex n 0 i) s) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← mul_sum, step]
    _ = (∑ j, (permSign n j : ℂ) * ∏ i, (thetaCharacterTable (charTablePerm (permIndex n j i)) (x i) : ℂ)) *
          (∏ i, gauss8 (permIndex n 0 i) s) / 2 := by
        rw [sum_mul, sum_div]
        exact sum_congr rfl fun j _ => by ring
    _ = char8Weight n x * (globalSign n * ∏ i, gauss8 (permIndex n 0 i) s) := by
        rw [h']
        ring

theorem exp_crt_split (t D : ℤ) :
    Complex.exp (-2 * π * I * t * D / 24) =
      ZMod.stdAddChar ((t * D : ℤ) : ZMod 3) * ZMod.stdAddChar ((-3 * t * D : ℤ) : ZMod 8) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ZMod.toCircle_intCast,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

def crtSplit (y : Fin 3 → Fin 24) : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) :=
  (fun i => ((y i : ℕ) : ZMod 3), fun i => ((y i : ℕ) : ZMod 8))

theorem crtSplit_bijective : Function.Bijective crtSplit := by
  refine (Fintype.bijective_iff_injective_and_card crtSplit).2 ⟨fun y y' h => funext fun i => ?_, ?_⟩
  · exact fin24_crt_injective (y i) (y' i) (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i)
  · simp [ZMod.card]

theorem weight24_fourier_eigen {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (t : ℤ) (ht : IsCoprime t 6) :
    ∃ c : ℂ, ∀ x : Fin 3 → ℤ, ∑ y : Fin 3 → Fin 24, (weight24 n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) = c * weight24 n x := by
  have h3 : (t : ZMod 3) ≠ 0 := fun h => by
    have := ht.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd t 3).1 h) (by norm_num)
    norm_num [Int.isUnit_iff] at this
  have hMulLe33 : ((-3 * t : ℤ) : ZMod 8) ^ 2 = 1 := by
    have h2 : ¬ (2 : ℤ) ∣ t := fun h => by
      have := ht.isUnit_of_dvd' h (by norm_num)
      norm_num [Int.isUnit_iff] at this
    have hr : (-3 * t) % 8 = 1 ∨ (-3 * t) % 8 = 3 ∨ (-3 * t) % 8 = 5 ∨ (-3 * t) % 8 = 7 := by omega
    have e := ZMod.intCast_mod (-3 * t) 8
    rw [Nat.cast_ofNat] at e
    rw [← e]
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  refine ⟨gauss3 t * (globalSign n * ∏ i, gauss8 (permIndex n 0 i) ((-3 * t : ℤ) : ZMod 8)),
    fun x => ?_⟩
  have hsplit : ∀ y : Fin 3 → Fin 24, (weight24 n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) =
        ((char3Weight (crtSplit y).1 : ℂ) *
          ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ (crtSplit y).1))) *
        ((char8Weight n (crtSplit y).2 : ℂ) *
          ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ (crtSplit y).2))) := by
    intro y
    rw [exp_crt_split]
    simp only [weight24, crtSplit, dotProduct, Int.cast_natCast]
    push_cast
    ring
  have hsum := crtSplit_bijective.sum_comp (fun p : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) =>
    ((char3Weight p.1 : ℂ) * ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ p.1))) *
    ((char8Weight n p.2 : ℂ) *
      ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ p.2))))
  rw [sum_congr rfl fun y _ => hsplit y, hsum, Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, char3_fourier _ h3, char8Weight_fourier hn _ hMulLe33]
  simp only [weight24]
  push_cast
  ring

end ThetaWeightExists

open ThetaWeightExists in
theorem theta_weight_exists : ThetaWeightExists := fun _ hn =>
  ⟨weight24 _, weight24_sq hn, weight24_periodic _, weight24_fourier_eigen hn⟩

end ArithmeticResults
