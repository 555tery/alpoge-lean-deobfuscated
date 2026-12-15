/- Reading edition
Proves the p-power expansion over a separating element exists and is unique, using a
derivation sending x to one. Deduces additivity, p-semilinearity, the value one at
x^{p−1}, and a coefficient formula for polynomials.
-/

module
public import P.AdditionalResults.C.CartierCoefficientExtraction

@[expose] public section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace FunctionFields

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

private def hasPBasisExpansion (x h : F) : Prop :=
  ∃ c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)

omit [IsAlgClosed k] [hasGraphSizeBound k F] [CharP F p] in
private theorem single_pow_mul_eq_sum (g : F) (j : Fin p) :
    g ^ p * x ^ (j : ℕ) = ∑ i : Fin p, (Pi.single j g : Fin p → F) i ^ p * x ^ (i : ℕ) := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb, zero_pow (Fact.out : p.Prime).ne_zero]
  · simp

omit [IsAlgClosed k] [hasGraphSizeBound k F] [CharP F p] in
private theorem hasPBasisExpansion_zero : hasPBasisExpansion p x (0 : F) :=
  ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem hasPBasisExpansion_add {h h' : F} (hh : hasPBasisExpansion p x h)
    (hh' : hasPBasisExpansion p x h') : hasPBasisExpansion p x (h + h') := by
  obtain ⟨c, rfl⟩ := hh
  obtain ⟨c', rfl⟩ := hh'
  exact ⟨c + c', by simp [add_pow_char, add_mul, Finset.sum_add_distrib]⟩

omit [IsAlgClosed k] [hasGraphSizeBound k F] [Fact p.Prime] [CharP F p] in
private theorem hasPBasisExpansion_pow_mul (f : F) {h : F} (hh : hasPBasisExpansion p x h) :
    hasPBasisExpansion p x (f ^ p * h) := by
  obtain ⟨c, rfl⟩ := hh
  exact ⟨fun i => f * c i, by simp [Finset.mul_sum, mul_pow, mul_assoc]⟩

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem hasPBasisExpansion_sum {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ i ∈ s, hasPBasisExpansion p x (g i)) : hasPBasisExpansion p x (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPBasisExpansion_zero p (x := x)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasPBasisExpansion_add p (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

omit [IsAlgClosed k] [hasGraphSizeBound k F] [CharP F p] in
private theorem hasPBasisExpansion_pow_mul_pow (g : F) (n : ℕ) :
    hasPBasisExpansion p x (g ^ p * x ^ n) := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨Pi.single ⟨n % p, Nat.mod_lt n hp⟩ (g * x ^ (n / p)), ?_⟩
  rw [← single_pow_mul_eq_sum]
  conv_lhs => rw [← Nat.div_add_mod n p]
  simp only [mul_pow, pow_add, ← pow_mul, mul_comm (n / p) p, mul_assoc]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem hasPBasisExpansion_var_pow_mul (m : ℕ) {h : F} (hh : hasPBasisExpansion p x h) :
    hasPBasisExpansion p x (x ^ m * h) := by
  obtain ⟨c, rfl⟩ := hh
  rw [Finset.mul_sum]
  refine hasPBasisExpansion_sum p _ _ fun i _ => ?_
  rw [mul_left_comm, ← pow_add]
  exact hasPBasisExpansion_pow_mul_pow p (c i) _

omit [hasGraphSizeBound k F] in
private theorem hasPBasisExpansion_aeval_mul (R : Polynomial k) {h : F}
    (hh : hasPBasisExpansion p x h) : hasPBasisExpansion p x (Polynomial.aeval x R * h) := by
  induction R using Polynomial.induction_on' with
  | add R S hR hS => rw [map_add, add_mul]; exact hasPBasisExpansion_add p hR hS
  | monomial n a =>
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos
    rw [Polynomial.aeval_monomial, map_pow, mul_assoc]
    exact hasPBasisExpansion_pow_mul p _ (hasPBasisExpansion_var_pow_mul p n hh)

omit [hasGraphSizeBound k F] in
private theorem hasPBasisExpansion_of_separating (hx : IsSeparatingElement k x) (h : F) :
    hasPBasisExpansion p x h := by
  have := hx.2
  have htop := Field.span_map_pow_expChar_pow_eq_top_of_isSeparable (F := k⟮x⟯) (E := F) p 1
    (v := id) (by rw [Set.range_id, Submodule.span_univ])
  have hmem : h ∈ Submodule.span k⟮x⟯ (Set.range fun y : F => id y ^ p ^ 1) := by
    rw [htop]; trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨f, rfl⟩ := hy
    simpa using hasPBasisExpansion_pow_mul_pow p (x := x) f 0
  | zero => exact hasPBasisExpansion_zero p
  | add y z _ _ hy hz => exact hasPBasisExpansion_add p hy hz
  | smul a y _ hy =>
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (a : F)).1 a.2
    have ha : (a : F) =
        ((Polynomial.aeval x s)⁻¹) ^ p * Polynomial.aeval x (r * s ^ (p - 1)) := by
      rw [hrs, map_mul, map_pow]
      by_cases hs : Polynomial.aeval x s = 0
      · simp [hs, zero_pow (Fact.out : p.Prime).ne_zero]
      · have hp := (Fact.out : p.Prime).pos
        have e : Polynomial.aeval x s ^ p =
            Polynomial.aeval x s ^ (p - 1) * Polynomial.aeval x s := by
          rw [← pow_succ, Nat.sub_add_cancel hp]
        rw [inv_pow, e]
        field_simp
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, ha, mul_assoc]
    exact hasPBasisExpansion_pow_mul p _ (hasPBasisExpansion_aeval_mul p _ hy)

omit [IsAlgClosed k] [hasGraphSizeBound k F] [Fact p.Prime] in
private theorem coeff_eq_zero_of_sum_pow_eq_zero (D : Derivation k F F) (hD : D x = 1) :
    ∀ n, n ≤ p → ∀ a : ℕ → F, (∀ i, D (a i) = 0) →
      ∑ i ∈ Finset.range n, a i * x ^ i = 0 → ∀ i < n, a i = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro hn a ha hs
    have hDerivMonomial : ∀ i, D (a i * x ^ i) = (i : F) * a i * x ^ (i - 1) := by
      intro i
      rw [Derivation.leibniz, Derivation.leibniz_pow, ha, hD]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_one]
      ring
    have hd := congrArg D hs
    rw [map_sum, map_zero] at hd
    simp only [hDerivMonomial] at hd
    rw [Finset.sum_range_succ'] at hd
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel] at hd
    have hb := ih (by omega) (fun i => ((i + 1 : ℕ) : F) * a (i + 1))
      (fun i => by simp [Derivation.leibniz, ha]) (by simpa using hd)
    have hsucc : ∀ i < n, a (i + 1) = 0 := by
      intro i hi
      have hSuccCastNeZero : ((i + 1 : ℕ) : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F p]
        exact fun hdvd => absurd (Nat.le_of_dvd (Nat.succ_pos i) hdvd) (by omega)
      exact (mul_eq_zero.1 (hb i hi)).resolve_left hSuccCastNeZero
    have h0 : a 0 = 0 := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun i hi =>
        by rw [hsucc i (Finset.mem_range.1 hi), zero_mul]] at hs
      simpa using hs
    intro i hi
    rcases i with _ | i
    · exact h0
    · exact hsucc i (by omega)

theorem existsUnique_pBasis_expansion (hx : IsSeparatingElement k x) (h : F) :
    ∃! c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ) := by
  obtain ⟨c, hc⟩ := hasPBasisExpansion_of_separating p hx h
  refine ⟨c, hc, fun c' hc' => ?_⟩
  set D := derivativeWrt k x
  have hD : D x = 1 := derivative_self hx
  have hp := (Fact.out : p.Prime)
  let a : ℕ → F := fun i => if hi : i < p then (c' ⟨i, hi⟩ - c ⟨i, hi⟩) ^ p else 0
  have hsum : ∑ i ∈ Finset.range p, a i * x ^ i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => a i * x ^ i) p]
    have := hc'.symm.trans hc
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at this
    simpa [a, sub_pow_char, sub_mul] using this
  have hD0 : ∀ i, D (a i) = 0 := by
    intro i
    simp only [a]
    split_ifs
    · rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    · exact D.map_zero
  funext i
  have := coeff_eq_zero_of_sum_pow_eq_zero p D hD p le_rfl a hD0 hsum i i.2
  simp only [a, i.2, ↓reduceDIte] at this
  exact (sub_eq_zero.1 (pow_eq_zero_iff hp.ne_zero |>.1 this))

private theorem pBasisCoordinates_eq_of_expansion (hx : IsSeparatingElement k x) {h : F} {c : Fin p → F}
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) : pBasisCoordinates p x h = c := by
  have hu := existsUnique_pBasis_expansion p hx h
  simp only [pBasisCoordinates, hu, ↓reduceDIte]
  exact hu.unique hu.exists.choose_spec hc

private def topIndex : Fin p := ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩

private theorem cartier_eq_top_coordinate (hx : IsSeparatingElement k x) {h : F} {c : Fin p → F}
    (hc : h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ)) : cartierOperator p x h = c (topIndex p) := by
  rw [cartierOperator, pBasisCoordinates_eq_of_expansion p hx hc]; rfl

theorem cartier_add (hx : IsSeparatingElement k x) (h h' : F) :
    cartierOperator p x (h + h') = cartierOperator p x h + cartierOperator p x h' := by
  obtain ⟨c, hc⟩ := hasPBasisExpansion_of_separating p hx h
  obtain ⟨c', hc'⟩ := hasPBasisExpansion_of_separating p hx h'
  rw [cartier_eq_top_coordinate p hx hc, cartier_eq_top_coordinate p hx hc', cartier_eq_top_coordinate p hx (c := c + c')]
  · rfl
  · rw [hc, hc']; simp [add_pow_char, add_mul, Finset.sum_add_distrib]

theorem cartier_pow_mul (hx : IsSeparatingElement k x) (f h : F) :
    cartierOperator p x (f ^ p * h) = f * cartierOperator p x h := by
  obtain ⟨c, hc⟩ := hasPBasisExpansion_of_separating p hx h
  rw [cartier_eq_top_coordinate p hx hc, cartier_eq_top_coordinate p hx (c := fun i => f * c i)]
  rw [hc]; simp [Finset.mul_sum, mul_pow, mul_assoc]

private theorem cartier_pow_mul_pow (hx : IsSeparatingElement k x) (g : F) (j : Fin p) :
    cartierOperator p x (g ^ p * x ^ (j : ℕ)) = (Pi.single j g : Fin p → F) (topIndex p) :=
  cartier_eq_top_coordinate p hx (single_pow_mul_eq_sum p g j)

theorem cartier_pow_pred_eq_one (hx : IsSeparatingElement k x) : cartierOperator p x (x ^ (p - 1)) = 1 := by
  have := cartier_pow_mul_pow p hx 1 (topIndex p)
  simpa [topIndex] using this

private theorem exists_cartier_aeval_eq (hx : IsSeparatingElement k x) (q : Polynomial k) :
    ∃ r : Polynomial k, (∀ i, r.coeff i ^ p = q.coeff (p * i + p - 1)) ∧
      cartierOperator p x (Polynomial.aeval x q) = Polynomial.aeval x r := by
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  have hp := (Fact.out : p.Prime)
  induction q using Polynomial.induction_on' with
  | add q q' hq hq' =>
    obtain ⟨r, hr, hrProp⟩ := hq
    obtain ⟨r', hr', hrProp2⟩ := hq'
    refine ⟨r + r', fun i => ?_, ?_⟩
    · simp [add_pow_char, hr, hr']
    · rw [map_add, cartier_add p hx, hrProp, hrProp2, map_add]
  | monomial m a =>
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
    have hm := Nat.div_add_mod m p
    have hModLt := Nat.mod_lt m hp.pos
    have hAevalMonomial : Polynomial.aeval x (Polynomial.monomial m (b ^ p)) =
        (algebraMap k F b * x ^ (m / p)) ^ p * x ^ ((⟨m % p, hModLt⟩ : Fin p) : ℕ) := by
      rw [Polynomial.aeval_monomial, map_pow, mul_pow, ← pow_mul, mul_assoc, ← pow_add,
        mul_comm (m / p) p, hm]
    rw [hAevalMonomial, cartier_pow_mul_pow p hx]
    by_cases hj : m % p = p - 1
    · refine ⟨Polynomial.monomial (m / p) b, fun i => ?_, ?_⟩
      · simp only [Polynomial.coeff_monomial]
        by_cases hi : m / p = i
        · subst hi
          have e : (m = p * (m / p) + p - 1) = True := eq_true (by omega)
          simp only [↓reduceIte, e]
        · rw [ite_eq_right_iff.2 (fun h => absurd h hi), ite_eq_right_iff.2, zero_pow hp.ne_zero]
          intro h
          exfalso
          apply hi
          have h2 : p * i + (p - 1) = p * (m / p) + (p - 1) := by omega
          exact (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel h2)).symm
      · rw [Polynomial.aeval_monomial]
        have : (⟨m % p, hModLt⟩ : Fin p) = topIndex p := Fin.ext hj
        rw [this, Pi.single_eq_same]
    · refine ⟨0, fun i => ?_, ?_⟩
      · rw [Polynomial.coeff_zero, zero_pow hp.ne_zero, Polynomial.coeff_monomial, eq_comm,
          ite_eq_right_iff]
        intro h
        exfalso
        apply hj
        have h2 : m = p - 1 + p * i := by omega
        rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · have : (⟨m % p, hModLt⟩ : Fin p) ≠ topIndex p := fun h => hj (Fin.ext_iff.1 h)
        rw [Pi.single_eq_of_ne' this, map_zero]

theorem cartier_aeval_eq_of_coeff (hx : IsSeparatingElement k x) (q r : Polynomial k)
    (hr : ∀ i, r.coeff i ^ p = q.coeff (p * i + p - 1)) :
    cartierOperator p x (Polynomial.aeval x q) = Polynomial.aeval x r := by
  have : CharP k p := (algebraMap k F).charP (algebraMap k F).injective p
  obtain ⟨r', hr', hc⟩ := exists_cartier_aeval_eq p hx q
  rw [hc]
  congr 1
  ext i
  have := (hr' i).trans (hr i).symm
  rw [← sub_eq_zero, ← sub_pow_char, pow_eq_zero_iff (Fact.out : p.Prime).ne_zero,
    sub_eq_zero] at this
  exact this

end FunctionFields
