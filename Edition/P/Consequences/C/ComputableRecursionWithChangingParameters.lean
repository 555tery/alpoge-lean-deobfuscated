/- Reading edition
Constructs a computable recursion that transforms its parameter at each descent and
applies it to discriminant heights and a six-argument bound depending on a computable
function.
-/

module

public import P.Consequences.E.EffectivePolynomialSieveStatements

@[expose] public section

namespace ArithmeticResults.PolynomialSieveBounds

open Finset

variable {α : Type}

private def descendingParameter (m : ℕ → α → α) (n : ℕ) (x : α) : ℕ → α
  | 0 => x
  | k + 1 => m (n - 1 - k) (descendingParameter m n x k)

private def reconstructValue (g : α → ℕ) (m : ℕ → α → α) (step : ℕ → α → ℕ → ℕ) (n : ℕ) (x : α) :
    ℕ → ℕ
  | 0 => g (descendingParameter m n x n)
  | j + 1 => step j (descendingParameter m n x (n - 1 - j)) (reconstructValue g m step n x j)

private theorem descending_parameter_step (m : ℕ → α → α) {n j : ℕ} (x : α) (hj : j + 1 ≤ n) :
    descendingParameter m n x (n - j) = m j (descendingParameter m n x (n - 1 - j)) := by
  obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - 1 - j, by omega⟩
  rw [hk, descendingParameter, show n - 1 - k = j by omega, show n - 1 - j = k by omega]

private theorem reconstruct_value_eq {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) (n : ℕ) (x : α) :
    ∀ j, j ≤ n → reconstructValue g m step n x j = f j (descendingParameter m n x (n - j))
  | 0, _ => by rw [reconstructValue, h0, Nat.sub_zero]
  | j + 1, hj => by
    rw [reconstructValue, reconstruct_value_eq h0 hs n x j (by omega), descending_parameter_step m x hj, hs,
      show n - (j + 1) = n - 1 - j by omega]

variable [Primcodable α]

private theorem primrec_nat_pow4 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_nat_add2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow4.to_comp.comp hf hg

private theorem computable_nat_sub {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

private theorem computable_nat_succ {f : α → ℕ} (hf : Computable f) : Computable fun a => f a + 1 :=
  computable_nat_add2 hf (Computable.const 1)

private theorem computable_sum_range6 {t : α → ℕ → ℕ} (ht : Computable fun p : α × ℕ => t p.1 p.2)
    {r : α → ℕ} (hr : Computable r) : Computable fun a => ∑ i ∈ range (r a), t a i := by
  refine (Computable.nat_rec (f := r) (g := fun _ => 0) (h := fun a q => q.2 + t a q.1) hr
    (Computable.const 0) (computable_nat_add2 (Computable.snd.comp Computable.snd)
      (ht.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂).of_eq ?_
  intro a
  dsimp only
  induction r a with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ← ih]

private theorem computable_descending_parameter {m : ℕ → α → α}
    (hm : Computable fun p : ℕ × α => m p.1 p.2) :
    Computable fun q : (ℕ × α) × ℕ => descendingParameter m q.1.1 q.1.2 q.2 := by
  have hFirstProduct : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have hSecondProduct : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × α => r.2 := Computable.snd
  have hd := computable_nat_sub (computable_nat_sub (Computable.fst.comp (Computable.fst.comp r1))
    (Computable.const 1)) (Computable.fst.comp r2)
  have hnext := hm.comp (hd.pair (Computable.snd.comp r2))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2) (g := fun q => q.1.2)
    (h := fun q p => m (q.1.1 - 1 - p.1) p.2) hSecondProduct (Computable.snd.comp hFirstProduct) hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (m (n - 1 - k)) ih

private theorem computable_reconstruct_value {g : α → ℕ} {m : ℕ → α → α} {step : ℕ → α → ℕ → ℕ}
    (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (hStep17 : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) :
    Computable fun q : (ℕ × α) × ℕ => reconstructValue g m step q.1.1 q.1.2 q.2 := by
  have hA := computable_descending_parameter hm
  have hFirstProduct : Computable fun q : (ℕ × α) × ℕ => q.1 := Computable.fst
  have hSecondProduct : Computable fun q : (ℕ × α) × ℕ => q.2 := Computable.snd
  have r1 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.1 := Computable.fst
  have r2 : Computable fun r : ((ℕ × α) × ℕ) × ℕ × ℕ => r.2 := Computable.snd
  have hFirst13 := Computable.fst.comp r1
  have hSecond11 := Computable.fst.comp r2
  have hbase := hg.comp (hA.comp (hFirstProduct.pair (Computable.fst.comp hFirstProduct)))
  have hd := computable_nat_sub (computable_nat_sub (Computable.fst.comp hFirst13) (Computable.const 1)) hSecond11
  have hnext := hStep17.comp (hSecond11.pair ((hA.comp (hFirst13.pair hd)).pair (Computable.snd.comp r2)))
  refine (Computable.nat_rec (f := fun q : (ℕ × α) × ℕ => q.2)
    (g := fun q => g (descendingParameter m q.1.1 q.1.2 q.1.1))
    (h := fun q p => step p.1 (descendingParameter m q.1.1 q.1.2 (q.1.1 - 1 - p.1)) p.2) hSecondProduct
    hbase hnext.to₂).of_eq ?_
  rintro ⟨⟨n, x⟩, k⟩
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (step k (descendingParameter m n x (n - 1 - k))) ih

private theorem computable_rec_changing_parameter {f : ℕ → α → ℕ} {g : α → ℕ} {m : ℕ → α → α}
    {step : ℕ → α → ℕ → ℕ} (hg : Computable g) (hm : Computable fun p : ℕ × α => m p.1 p.2)
    (hStep17 : Computable fun p : ℕ × α × ℕ => step p.1 p.2.1 p.2.2) (h0 : ∀ y, f 0 y = g y)
    (hs : ∀ l y, f (l + 1) y = step l y (f l (m l y))) :
    Computable fun p : ℕ × α => f p.1 p.2 := by
  have auxiliaryBlockCompatibility : Computable fun p : ℕ × α => p := Computable.id
  have hfst : Computable fun p : ℕ × α => p.1 := Computable.fst
  refine ((computable_reconstruct_value hg hm hStep17).comp (auxiliaryBlockCompatibility.pair hfst)).of_eq fun p => ?_
  change reconstructValue g m step p.1 p.2 p.1 = f p.1 p.2
  rw [reconstruct_value_eq h0 hs p.1 p.2 p.1 le_rfl, Nat.sub_self, descendingParameter]

private theorem computable_polynomial_height_factor {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => factorHeightBound (n x) (e x) (H x) :=
  computable_nat_mul2 (computable_nat_pow2 (Computable.const 2) (computable_nat_pow2 (computable_nat_succ he) hn))
    (computable_nat_mul2 (computable_nat_pow2 (computable_nat_succ he) hn) hH)

private theorem computable_twice_sq_add_self {e : α → ℕ} (he : Computable e) :
    Computable fun x => pairEliminationDegree (e x) :=
  computable_nat_add2 (computable_nat_mul2 (computable_nat_mul2 (Computable.const 2) he) he) he

private theorem computable_disc_height_factor {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => pairEliminationHeight (n x) (e x) (H x) :=
  computable_nat_pow2
    (computable_nat_mul2
     (computable_nat_mul2
      (computable_nat_mul2 (computable_nat_succ (computable_nat_mul2 (Computable.const 2) he))
       (computable_nat_pow2
        (computable_nat_succ (computable_nat_mul2 (computable_nat_mul2 (Computable.const 2) he) he)) hn))
      (computable_nat_succ he)) hH) (computable_nat_succ (computable_nat_mul2 (Computable.const 2) he))

private theorem computable_twice_sq_add_twice_self {e : α → ℕ} (he : Computable e) :
    Computable fun x => discDegree (e x) :=
  computable_nat_add2 (computable_twice_sq_add_self he) he

private theorem computable_disc_height {n e H : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) : Computable fun x => scaledCoefficientBound2 (n x) (e x) (H x) :=
  computable_nat_mul2 (computable_nat_mul2 (computable_nat_pow2 (computable_nat_succ he) hn) hH)
    (computable_disc_height_factor hn he hH)

private theorem computable_degree_scale {s e : α → ℕ} (hs : Computable s) (he : Computable e) :
    Computable fun x => familyEliminationDegree (s x) (e x) :=
  computable_nat_mul2 hs (computable_twice_sq_add_self he)

private theorem computable_scaled_height_bound {s n e H : α → ℕ} (hs : Computable s) (hn : Computable n)
    (he : Computable e) (hH : Computable H) :
    Computable fun x => familyEliminationHeight (s x) (n x) (e x) (H x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      familyEliminationHeight p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have hStepAux5 : Computable fun p : ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := hStepAux5.comp mt
    have rho_inv_mul_rho := g1.comp mt
    have hBound2_2 := g2.comp mt
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have s1 := hStepAux5.comp st
    have s2 := g1.comp st
    have hSumEstimate3 := g2.comp st
    have hFrame6 : Computable fun p : ℕ × (ℕ × ℕ × ℕ) × ℕ => p.2.2 := Computable.snd.comp Computable.snd
    refine computable_rec_changing_parameter
      (f := fun s (x : ℕ × ℕ × ℕ) => familyEliminationHeight s x.1 x.2.1 x.2.2)
      (g := fun x => x.2.2)
      (m := fun _ x => (x.1, x.2.1, factorHeightBound (x.1 + 1) x.2.1 x.2.2))
      (step := fun _ x v => (pairEliminationDegree x.2.1 + 1) ^ x.1 *
        pairEliminationHeight x.1 x.2.1 (factorHeightBound (x.1 + 1) x.2.1 x.2.2) * v + x.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair m1
              (Computable.pair rho_inv_mul_rho (computable_polynomial_height_factor (computable_nat_succ m1) rho_inv_mul_rho hBound2_2))
    · exact computable_nat_add2
              (computable_nat_mul2
               (computable_nat_mul2 (computable_nat_pow2 (computable_nat_succ (computable_twice_sq_add_self s2)) s1)
                (computable_disc_height_factor s1 s2
                 (computable_polynomial_height_factor (computable_nat_succ s1) s2 hSumEstimate3))) hFrame6) hSumEstimate3
  exact base.comp (hs.pair (hn.pair (he.pair hH)))

private theorem computable_dimension_degree_bound {n e : α → ℕ} (hn : Computable n) (he : Computable e) :
    Computable fun x => zeroCountConstant (n x) (e x) :=
  computable_nat_mul2 (computable_nat_pow2 (Computable.const 2) hn) (computable_nat_succ he)

private theorem computable_degree_height_cutoff {n E HasTranslationFactorizations e a : α → ℕ} (hn : Computable n)
    (hE : Computable E) (hEntropyBound2 : Computable HasTranslationFactorizations) (he : Computable e) (ha : Computable a) :
    Computable fun x => fiberSieveConstant (n x) (E x) (HasTranslationFactorizations x) (e x) (a x) :=
  computable_nat_add2
    (computable_nat_add2
     (computable_nat_add2 hEntropyBound2
      (computable_nat_mul2 (computable_nat_mul2 (Computable.const 2) he) (computable_dimension_degree_bound hn hE)))
     (computable_dimension_degree_bound hn hE))
    (computable_nat_mul2 (computable_nat_mul2 (Computable.const 2) he)
     (computable_nat_succ (computable_nat_mul2 (computable_nat_succ ha) (computable_nat_succ hE))))

private theorem computable_degree_height_tail {n E HasTranslationFactorizations a z : α → ℕ} (hn : Computable n)
    (hE : Computable E) (hEntropyBound2 : Computable HasTranslationFactorizations) (ha : Computable a) (hz : Computable z) :
    Computable fun x => fiberSieveThreshold (n x) (E x) (HasTranslationFactorizations x) (a x) (z x) :=
  computable_nat_succ
    (computable_nat_add2 (computable_nat_pow2 hz (computable_nat_succ ha))
     (computable_nat_mul2 (computable_nat_mul2 (computable_nat_pow2 (computable_nat_succ hE) hn) hEntropyBound2)
      (computable_nat_pow2 (Computable.const 2) hE)))

private theorem computable_scaled_cutoff {n s e H a : α → ℕ} (hn : Computable n) (hs : Computable s)
    (he : Computable e) (hH : Computable H) (ha : Computable a) :
    Computable fun x => commonPrimeSieveConstant (n x) (s x) (e x) (H x) (a x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      commonPrimeSieveConstant p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have hStepAux5 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hComp10 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := hStepAux5.comp mt
    have rho_inv_mul_rho := g1.comp mt
    have hBound2_2 := g2.comp mt
    have hMul2 := hComp10.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := hStepAux5.comp st
    have s2 := g1.comp st
    have hSumEstimate3 := g2.comp st
    have hFrame6 := hComp10.comp st
    have hFrame7 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_rec_changing_parameter
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => commonPrimeSieveConstant n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.2.1)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2))
      (step := fun n x v => v +
        x.1 * fiberSieveConstant n (familyEliminationDegree x.1 x.2.1) (familyEliminationHeight x.1 n x.2.1 x.2.2.1) x.2.1
          x.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g2
    · exact Computable.pair (computable_nat_mul2 m1 (computable_nat_succ rho_inv_mul_rho))
              (Computable.pair rho_inv_mul_rho (Computable.pair hBound2_2 hMul2))
    · exact computable_nat_add2 hFrame7
              (computable_nat_mul2 s1
               (computable_degree_height_cutoff s0 (computable_degree_scale s1 s2)
                (computable_scaled_height_bound s1 s0 s2 hSumEstimate3) s2 hFrame6))
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair ha))))

private theorem computable_scaled_tail {n s e H a z : α → ℕ} (hn : Computable n)
    (hs : Computable s) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hz : Computable z) :
    Computable fun x => commonPrimeSieveThreshold (n x) (s x) (e x) (H x) (a x) (z x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      commonPrimeSieveThreshold p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    have hStepAux5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hComp10 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hComp11 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := hStepAux5.comp mt
    have rho_inv_mul_rho := g1.comp mt
    have hBound2_2 := g2.comp mt
    have hMul2 := hComp10.comp mt
    have hStep := hComp11.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := hStepAux5.comp st
    have s2 := g1.comp st
    have hSumEstimate3 := g2.comp st
    have hFrame6 := hComp10.comp st
    have hFrame7 := hComp11.comp st
    have hFrame8 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_rec_changing_parameter
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ × ℕ) =>
        commonPrimeSieveThreshold n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (g := fun _ => 0)
      (m := fun _ x => (x.1 * (x.2.1 + 1), x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
      (step := fun n x v => v +
        fiberSieveThreshold n (familyEliminationDegree x.1 x.2.1) (familyEliminationHeight x.1 n x.2.1 x.2.2.1)
          x.2.2.2.1 x.2.2.2.2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair (computable_nat_mul2 m1 (computable_nat_succ rho_inv_mul_rho))
              (Computable.pair rho_inv_mul_rho (Computable.pair hBound2_2 (Computable.pair hMul2 hStep)))
    · exact computable_nat_add2 hFrame8
              (computable_degree_height_tail s0 (computable_degree_scale s1 s2)
               (computable_scaled_height_bound s1 s0 s2 hSumEstimate3) hFrame6 hFrame7)
  exact base.comp (hn.pair (hs.pair (he.pair (hH.pair (ha.pair hz)))))

private theorem computable_rank_size_factor {r A a : α → ℕ} (hr : Computable r) (hA : Computable A)
    (ha : Computable a) : Computable fun x => largeSquareShiftCountBound (r x) (A x) (a x) :=
  computable_nat_mul2 hr
    (computable_nat_mul2 (computable_nat_mul2 (computable_nat_mul2 (Computable.const 2) hr) (computable_nat_succ ha))
     (computable_nat_succ
      (computable_nat_add2
       (computable_nat_mul2 (Computable.const 3)
        (computable_nat_add2 (computable_nat_add2 (computable_nat_succ hr) hA)
         (computable_nat_add2 (computable_nat_succ (Computable.const 1)) (Computable.const 2))))
       (computable_nat_mul2
        (computable_nat_mul2 (Computable.const 2) (computable_nat_pow2 hr (Computable.const 2)))
        (computable_nat_add2 (Computable.const 2) hA)))))

private theorem computable_rank_scale {r b : α → ℕ} (hr : Computable r) (hb : Computable b) :
    Computable fun x => goodPrimeCutoff (r x) (b x) :=
  computable_nat_mul2 (computable_nat_mul2 (Computable.const 18) (computable_nat_succ hr)) (computable_nat_succ hb)

private theorem computable_rank_size_bound {r A a b : α → ℕ} (hr : Computable r)
    (hA : Computable A) (ha : Computable a) (hb : Computable b) :
    Computable fun x => largeSquareBlockLength (r x) (A x) (a x) (b x) :=
  computable_nat_succ
    (computable_nat_mul2 (computable_nat_mul2 (Computable.const 6) (computable_rank_size_factor hr hA ha))
     (computable_nat_succ hb))

private theorem computable_scale_constant {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {s J : α → ℕ}
    (hs : Computable s) (hIndexJ : Computable J) : Computable fun x => shiftIndexConstant C (s x) (J x) :=
  computable_nat_add2 (hC.comp (hIndexJ.pair ((computable_nat_pow2 hIndexJ hIndexJ).pair (hs.pair (Computable.const 0)))))
    (computable_nat_mul2 hIndexJ hIndexJ)

private theorem computable_rank_constant {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r a J : α → ℕ}
    (hr : Computable r) (ha : Computable a) (hIndexJ : Computable J) :
    Computable fun x => largeSquareShiftThreshold C (r x) (a x) (J x) := by
  have hi : Computable fun p : α × ℕ => p.2 := Computable.snd
  have hJ' : Computable fun p : α × ℕ => J p.1 := hIndexJ.comp Computable.fst
  have hsum : Computable fun x => ∑ i ∈ range (r x + 1), shiftIndexConstant C i (J x) :=
    computable_sum_range6 (t := fun x i => shiftIndexConstant C i (J x))
      (computable_scale_constant hC hi hJ') (computable_nat_succ hr)
  exact computable_nat_add2
          (computable_nat_pow2 (Computable.const 3)
           (computable_nat_add2
            (computable_nat_add2 (Computable.const 4)
             (computable_nat_mul2 (computable_nat_mul2 (Computable.const 2) hIndexJ) hIndexJ)) hsum))
          (computable_nat_pow2 (computable_nat_succ hIndexJ)
           (computable_nat_mul2 (Computable.const 2) (computable_nat_succ ha)))

private theorem computable_rank_tail_bound {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {r A a b z : α → ℕ}
    (hr : Computable r) (hA : Computable A) (ha : Computable a) (hb : Computable b)
    (hz : Computable z) :
    Computable fun x => goodPrimeSquareThreshold C (r x) (A x) (a x) (b x) (z x) :=
  computable_nat_add2
    (computable_nat_add2
     (computable_nat_add2
      (computable_rank_constant hC hr ha (computable_rank_size_bound hr hA ha hb))
      (computable_nat_pow2 hz (computable_nat_mul2 (Computable.const 2) (computable_nat_succ ha))))
     (computable_nat_pow2
      (computable_nat_mul2 (computable_nat_mul2 (Computable.const 6) (computable_nat_succ hb))
       (computable_nat_add2 (computable_rank_size_factor hr hA ha)
        (computable_nat_mul2 hr (computable_rank_size_bound hr hA ha hb)))) (computable_nat_succ ha)))
    (computable_rank_size_bound hr hA ha hb)

private theorem computable_polynomial_parameter_bound {n e H a b : α → ℕ} (hn : Computable n) (he : Computable e)
    (hH : Computable H) (ha : Computable a) (hb : Computable b) :
    Computable fun x => largeSquarePrimeCutoff (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      largeSquarePrimeCutoff p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have hStepAux5 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hComp10 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := hStepAux5.comp mt
    have rho_inv_mul_rho := g1.comp mt
    have hBound2_2 := g2.comp mt
    have hMul2 := hComp10.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := hStepAux5.comp st
    have s2 := g1.comp st
    have hSumEstimate3 := g2.comp st
    have hFrame6 := hComp10.comp st
    have hFrame7 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_rec_changing_parameter
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => largeSquarePrimeCutoff n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun x => x.2.1)
      (m := fun n x => (x.1, factorHeightBound (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        4 * (x.2.2.2 + 1) * commonPrimeSieveConstant (n + 1) 2 x.1 (factorHeightBound (n + 1) x.1 x.2.1) x.2.2.1 +
        4 * (x.2.2.2 + 1) * commonPrimeSieveConstant (n + 1) 2 (discDegree x.1)
          (scaledCoefficientBound2 n x.1 (factorHeightBound (n + 1) x.1 x.2.1)) x.2.2.1 +
        goodPrimeCutoff x.1 (4 * x.2.2.2 + 3))
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact g1
    · exact Computable.pair m1
              (Computable.pair (computable_polynomial_height_factor (computable_nat_succ m0) m1 rho_inv_mul_rho)
               (Computable.pair hBound2_2
                (computable_nat_add2 (computable_nat_mul2 (Computable.const 4) hMul2) (Computable.const 3))))
    · exact computable_nat_add2
              (computable_nat_add2
               (computable_nat_add2 hFrame7
                (computable_nat_mul2 (computable_nat_mul2 (Computable.const 4) (computable_nat_succ hFrame6))
                 (computable_scaled_cutoff (computable_nat_succ s0) (Computable.const 2) s1
                  (computable_polynomial_height_factor (computable_nat_succ s0) s1 s2) hSumEstimate3)))
               (computable_nat_mul2 (computable_nat_mul2 (Computable.const 4) (computable_nat_succ hFrame6))
                (computable_scaled_cutoff (computable_nat_succ s0) (Computable.const 2)
                 (computable_twice_sq_add_twice_self s1)
                 (computable_disc_height s0 s1 (computable_polynomial_height_factor (computable_nat_succ s0) s1 s2))
                 hSumEstimate3)))
              (computable_rank_scale s1
               (computable_nat_add2 (computable_nat_mul2 (Computable.const 4) hFrame6) (Computable.const 3)))
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

private theorem computable_polynomial_recursive_bound {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) {n e H a b : α → ℕ}
    (hn : Computable n) (he : Computable e) (hH : Computable H) (ha : Computable a)
    (hb : Computable b) : Computable fun x => largeSquareBoxThreshold C (n x) (e x) (H x) (a x) (b x) := by
  have base : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ =>
      largeSquareBoxThreshold C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
    have hStepAux5 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have g1 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
    have g2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hComp10 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have m0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
    have mt : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2 := Computable.snd
    have m1 := hStepAux5.comp mt
    have rho_inv_mul_rho := g1.comp mt
    have hBound2_2 := g2.comp mt
    have hMul2 := hComp10.comp mt
    have s0 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.1 := Computable.fst
    have st : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.1 :=
      Computable.fst.comp Computable.snd
    have s1 := hStepAux5.comp st
    have s2 := g1.comp st
    have hSumEstimate3 := g2.comp st
    have hFrame6 := hComp10.comp st
    have hFrame7 : Computable fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2.2 :=
      Computable.snd.comp Computable.snd
    refine computable_rec_changing_parameter
      (f := fun n (x : ℕ × ℕ × ℕ × ℕ) => largeSquareBoxThreshold C n x.1 x.2.1 x.2.2.1 x.2.2.2)
      (g := fun _ => 0)
      (m := fun n x => (x.1, factorHeightBound (n + 1) x.1 x.2.1, x.2.2.1, 4 * x.2.2.2 + 3))
      (step := fun n x v => v +
        commonPrimeSieveThreshold (n + 1) 2 x.1 (factorHeightBound (n + 1) x.1 x.2.1) x.2.2.1
          (largeSquarePrimeCutoff (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        commonPrimeSieveThreshold (n + 1) 2 (discDegree x.1)
          (scaledCoefficientBound2 n x.1 (factorHeightBound (n + 1) x.1 x.2.1)) x.2.2.1
          (largeSquarePrimeCutoff (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        goodPrimeSquareThreshold C x.1 (x.1 + 1) x.2.2.1 (4 * x.2.2.2 + 3)
          (largeSquarePrimeCutoff (n + 1) x.1 x.2.1 x.2.2.1 x.2.2.2) +
        (x.1 + 1) ^ (n + 1) * factorHeightBound (n + 1) x.1 x.2.1 + 2)
      ?_ ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)
    · exact Computable.const 0
    · exact Computable.pair m1
              (Computable.pair (computable_polynomial_height_factor (computable_nat_succ m0) m1 rho_inv_mul_rho)
               (Computable.pair hBound2_2
                (computable_nat_add2 (computable_nat_mul2 (Computable.const 4) hMul2) (Computable.const 3))))
    · exact computable_nat_add2
              (computable_nat_add2
               (computable_nat_add2
                (computable_nat_add2
                 (computable_nat_add2 hFrame7
                  (computable_scaled_tail (computable_nat_succ s0) (Computable.const 2) s1
                   (computable_polynomial_height_factor (computable_nat_succ s0) s1 s2) hSumEstimate3
                   (computable_polynomial_parameter_bound (computable_nat_succ s0) s1 s2 hSumEstimate3 hFrame6)))
                 (computable_scaled_tail (computable_nat_succ s0) (Computable.const 2)
                  (computable_twice_sq_add_twice_self s1)
                  (computable_disc_height s0 s1 (computable_polynomial_height_factor (computable_nat_succ s0) s1 s2))
                  hSumEstimate3 (computable_polynomial_parameter_bound (computable_nat_succ s0) s1 s2 hSumEstimate3 hFrame6)))
                (computable_rank_tail_bound hC s1 (computable_nat_succ s1) hSumEstimate3
                 (computable_nat_add2 (computable_nat_mul2 (Computable.const 4) hFrame6) (Computable.const 3))
                 (computable_polynomial_parameter_bound (computable_nat_succ s0) s1 s2 hSumEstimate3 hFrame6)))
               (computable_nat_mul2 (computable_nat_pow2 (computable_nat_succ s1) (computable_nat_succ s0))
                (computable_polynomial_height_factor (computable_nat_succ s0) s1 s2))) (Computable.const 2)
  exact base.comp (hn.pair (he.pair (hH.pair (ha.pair hb))))

theorem computable_six_arg_bound : PowerFreeBoxThresholdComputable := by
  intro C hC
  have q0 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hFirstProduct : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hSecondProduct : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hDeltaLe4 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have fourCoordinateTensor : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.1 :=
    Computable.fst.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hWidthLe : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2 :=
    Computable.snd.comp
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  exact computable_nat_add2
          (computable_polynomial_recursive_bound hC q0 hFirstProduct hSecondProduct fourCoordinateTensor
           (computable_nat_add2 (computable_nat_mul2 (Computable.const 3) hWidthLe) (Computable.const 2)))
          (computable_nat_pow2
           (computable_nat_succ
            (computable_nat_mul2
             (computable_nat_mul2 (computable_nat_mul2 (Computable.const 6) q0) (computable_nat_succ hWidthLe))
             (computable_nat_pow2 (Computable.const 4)
              (computable_nat_mul2 hDeltaLe4
               (computable_polynomial_parameter_bound q0 hFirstProduct hSecondProduct fourCoordinateTensor
                (computable_nat_add2 (computable_nat_mul2 (Computable.const 3) hWidthLe) (Computable.const 2)))))))
           (computable_nat_succ fourCoordinateTensor))

end ArithmeticResults.PolynomialSieveBounds
