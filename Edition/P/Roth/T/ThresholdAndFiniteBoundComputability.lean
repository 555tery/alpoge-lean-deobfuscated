/- Reading edition
Combines computability of arithmetic operations, bounded suprema and auxiliary estimates
to prove computability of the threshold and finite bound from computable input functions.
-/

module
public import P.Roth.S.SimpleRecurrencePositivitySpecs

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

variable {α : Type*} [Primcodable α]

private theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem primrec_nat_factorial : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_nat_add2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow2 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  primrec_nat_pow.to_comp.comp hf hg

private theorem computable_nat_factorial6 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  primrec_nat_factorial.to_comp.comp hf

private theorem computable_finset_range_sup {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => (Finset.range (N a)).sup (F a) := by
  refine (Computable.nat_rec (h := fun a p => max (F a p.1) p.2) hN (.const 0)
    (Primrec.nat_max.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]

private theorem computable_comp_four_nat {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {f₁ f₂ f₃ f₄ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂)
    (h₃ : Computable f₃) (h₄ : Computable f₄) :
    Computable fun a => A (f₁ a) (f₂ a) (f₃ a) (f₄ a) :=
  hA.comp (h₁.pair (h₂.pair (h₃.pair h₄)))

private theorem computable_comp_two_nat {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2)
    {f₁ f₂ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂) :
    Computable fun a => C (f₁ a) (f₂ a) :=
  hC.comp (h₁.pair h₂)

private theorem computable_gap_bound {d h : α → ℕ} (hd : Computable d)
    (hh : Computable h) :
    Computable fun a => expHeightBound (d a) (h a) := by
  unfold expHeightBound
  exact computable_nat_mul2 (.const 2) (computable_nat_pow2 (.const 3)
    (computable_nat_mul2 hd (computable_nat_add2 (computable_nat_mul2 (.const 4) hh) (.const 1))))

private theorem computable_degree_constant {d : α → ℕ} (hd : Computable d) :
    Computable fun a => degreeConstant (d a) := by
  unfold degreeConstant
  exact computable_nat_mul2 (computable_nat_mul2 (.const 4) (computable_nat_pow2 hd (.const 2)))
    (computable_nat_pow2 (computable_nat_add2 (computable_nat_pow2 (.const 2)
      (computable_nat_add2 hd (.const 2))) (.const 1)) (computable_nat_add2 hd (.const 1)))

private theorem computable_box_size_bound {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => boxSizeBound (n a) (d a) (h a) := by
  have hL := computable_degree_constant hd
  unfold boxSizeBound
  exact computable_nat_add2 (computable_nat_pow2 (computable_nat_add2 (computable_nat_add2 (computable_nat_mul2
    (computable_nat_mul2 hn hh) hL) (computable_nat_mul2 (.const 2) hn)) (.const 2)) hn)
    (.const 1)

private theorem computable_factorial_pow_bound {n b : α → ℕ} (hn : Computable n)
    (hb : Computable b) :
    Computable fun a => factorialPowBound (n a) (b a) := by
  unfold factorialPowBound
  exact computable_nat_mul2 (computable_nat_factorial6 hn) (computable_nat_pow2 (computable_nat_add2 hb (.const 1)) hn)

private theorem computable_grid_scale {n k : α → ℕ} (hn : Computable n) (hk : Computable k) :
    Computable fun a => gridScale2 (n a) (k a) := by
  unfold gridScale2
  exact computable_nat_mul2 (computable_nat_mul2 (.const 16)
    (computable_nat_pow2 (computable_nat_add2 hn (.const 1)) (.const 2)))
    (computable_nat_pow2 hk (.const 4))

private theorem computable_pigeonhole_bound {n k κ : α → ℕ} (hn : Computable n)
    (hk : Computable k) (hκ : Computable κ) :
    Computable fun a => pigeonholeBound (n a) (k a) (κ a) := by
  have hR := computable_grid_scale hn hk
  unfold pigeonholeBound
  exact computable_nat_add2 (computable_nat_mul2 (computable_nat_mul2 (.const 4) hκ)
    (computable_nat_pow2 (computable_nat_add2 (computable_nat_mul2 (.const 2) hR) (.const 1)) hn))
    (.const 1)

private theorem computable_exponent_range {s D : α → ℕ} (hs : Computable s) (hD : Computable D) :
    Computable fun a => exponentRange (s a) (D a) := by
  unfold exponentRange
  exact computable_nat_add2 (computable_nat_mul2 (computable_nat_mul2 (.const 2) hs) hD) (.const 1)

private theorem computable_monomial_count_bound {s D : α → ℕ} (hs : Computable s)
    (hD : Computable D) :
    Computable fun a => monomialCountBound (s a) (D a) := by
  unfold monomialCountBound
  exact computable_nat_mul2 (computable_nat_add2 (computable_nat_mul2 hs (computable_nat_add2 (computable_nat_add2
    (computable_nat_mul2 (computable_nat_mul2 (.const 2) hs) hD) (computable_nat_mul2 (.const 2) hD))
    (.const 1))) (.const 1)) (computable_nat_add2 hs (.const 1))

private theorem computable_coeff_height_bound {s m D h : α → ℕ} (hs : Computable s) (hm : Computable m)
    (hD : Computable D) (hh : Computable h) :
    Computable fun a => coeffHeightBound (s a) (m a) (D a) (h a) := by
  have hT := computable_monomial_count_bound hs hD
  unfold coeffHeightBound
  exact computable_nat_mul2 hm (computable_nat_add2 (computable_nat_add2 (computable_nat_mul2
    (computable_nat_pow2 (computable_nat_add2 hm (.const 1)) hT)
    (computable_nat_add2 (computable_nat_mul2 hT (computable_nat_add2 (computable_nat_add2 hh hD) (.const 1)))
      (.const 1))) hh) (.const 1))

private theorem computable_determinant_height_bound {N T h : α → ℕ} (hN : Computable N) (hT : Computable T)
    (hh : Computable h) : Computable fun a => determinantHeightBound (N a) (T a) (h a) := by
  unfold determinantHeightBound
  exact computable_nat_mul2 (computable_nat_mul2 (computable_nat_factorial6 hN)
    (computable_nat_pow2 (computable_nat_add2 hT (.const 2)) hN))
    (computable_nat_add2 (computable_nat_mul2 hN hh) (.const 1))

private theorem computable_nonvanishing_depth {d s m D h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hh : Computable h) :
    Computable fun a => nonvanishingDepth (d a) (s a) (m a) (D a) (h a) := by
  have hB := computable_exponent_range hs hD
  have hN : Computable fun a => (2 * exponentRange (s a) (D a)) ^ s a :=
    computable_nat_pow2 (computable_nat_mul2 (.const 2) hB) hs
  have hDetAux4 := computable_determinant_height_bound hN (computable_monomial_count_bound hs hD)
    (computable_coeff_height_bound hs hm hD hh)
  unfold nonvanishingDepth
  exact computable_nat_mul2 (computable_nat_add2 hN (.const 1)) (computable_nat_pow2 (.const 3)
    (computable_nat_mul2 (computable_nat_mul2 (.const 2) hd) hDetAux4))

private theorem computable_torsion_bound {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound2 (d a) := by
  unfold torsionBound2
  exact computable_nat_pow2 (computable_nat_mul2 (.const 2) hd) (computable_nat_add2 hd (.const 1))

private theorem computable_height_param_aux {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun a => recurrenceHeightConst (k a) (H a) := by
  unfold recurrenceHeightConst
  exact computable_nat_mul2 (computable_nat_mul2 (.const 8) (computable_nat_pow2 hk (.const 3)))
    (computable_nat_add2 hH (.const 1))

private theorem computable_height_param {k H d : α → ℕ} (hk : Computable k) (hH : Computable H)
    (hd : Computable d) : Computable fun a => rootHeightBound (k a) (H a) (d a) := by
  have h₁ := computable_height_param_aux hk hH
  have h₂ := computable_torsion_bound hd
  unfold rootHeightBound
  exact computable_nat_mul2 hk (computable_nat_add2 (computable_nat_add2 h₁ (computable_nat_mul2 h₂ hH)) (.const 1))

private theorem computable_exponent_bound {n d h : α → ℕ} (hn : Computable n) (hd : Computable d)
    (hh : Computable h) : Computable fun a => dominantRootBound (n a) (d a) (h a) := by
  have hL := computable_torsion_bound hd
  have hν : Computable fun a => 2 * h a * torsionBound2 (d a) :=
    computable_nat_mul2 (computable_nat_mul2 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * torsionBound2 (d a) + 2 :=
    computable_nat_add2 (computable_nat_add2 (computable_nat_mul2 (.const 2) hh) hν) (.const 2)
  have hδ := computable_nonvanishing_depth hd hn (computable_nat_mul2 (.const 2) hn)
    (computable_factorial_pow_bound hn (computable_box_size_bound hn hd hν)) hc
  have hk : Computable fun a => 2 * n a * 3 ^ (d a * (2 * h a + 2 * h a * torsionBound2 (d a) + 2)) *
      nonvanishingDepth (d a) (n a) (2 * n a)
        (factorialPowBound (n a) (boxSizeBound (n a) (d a) (2 * h a * torsionBound2 (d a))))
        (2 * h a + 2 * h a * torsionBound2 (d a) + 2) + 1 :=
    computable_nat_add2 (computable_nat_mul2 (computable_nat_mul2 (computable_nat_mul2 (.const 2) hn)
      (computable_nat_pow2 (.const 3) (computable_nat_mul2 hd hc))) hδ) (.const 1)
  have hR := computable_grid_scale hn hk
  have hW := computable_pigeonhole_bound hn hk (computable_nat_pow2 (.const 3)
    (computable_nat_mul2 hd (computable_nat_add2 (computable_nat_mul2 (computable_nat_mul2 hn hR) hν)
      (.const 1))))
  unfold dominantRootBound
  exact computable_nat_mul2 (computable_nat_mul2 (.const 2) hL) (computable_nat_add2 hW (.const 2))

private theorem computable_step_sum {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {n d h D : α → ℕ} (hn : Computable n) (hd : Computable d) (hh : Computable h)
    (hD : Computable D) : Computable fun a => recursiveLayerBound A (n a) (d a) (h a) (D a) := by
  have hG := computable_gap_bound hd hh
  have hsup : Computable fun a => (Finset.range (n a + 1)).sup
      (fun n' => A n' 0 (d a) (2 * expHeightBound (d a) (h a) * n a * h a)) := by
    refine computable_finset_range_sup (computable_nat_add2 hn (.const 1)) ?_
    have hn' : Computable fun p : α × ℕ => n p.1 := hn.comp .fst
    have hd' : Computable fun p : α × ℕ => d p.1 := hd.comp .fst
    have hh' : Computable fun p : α × ℕ => h p.1 := hh.comp .fst
    have hG' : Computable fun p : α × ℕ => expHeightBound (d p.1) (h p.1) := hG.comp .fst
    exact computable_comp_four_nat hA .snd (.const 0) hd'
      (computable_nat_mul2 (computable_nat_mul2 (computable_nat_mul2 (.const 2) hG') hn') hh')
  unfold recursiveLayerBound
  exact computable_nat_add2 (computable_nat_add2 (computable_nat_mul2 hsup (computable_nat_add2 (computable_nat_add2
    (.const 1) (computable_nat_mul2 (computable_nat_mul2 (.const 2) hn) hh)) hD))
    (computable_nat_mul2 (computable_nat_mul2 (.const 2) hG)
      (computable_nat_add2 hn (computable_nat_mul2 (computable_nat_mul2 (.const 2) hd) hh))))
    (.const 1)

private theorem computable_step_sum_height_param
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun p : (α × ℕ) × ℕ => recursiveLayerBound A p.2 p.1.2
      (rootHeightBound (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) := by
  have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
    hk.comp (Computable.fst.comp .fst)
  have hHReal : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
    hH.comp (Computable.fst.comp .fst)
  have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
  exact computable_step_sum hA .snd hd (computable_height_param hk' hHReal hd)
    (computable_nat_mul2 (computable_comp_two_nat hC hk' hd)
      (computable_nat_add2 (.const 1) (computable_nat_mul2 hk' hHReal)))

private theorem computable_threshold_of
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => zeroIndexBound A C (k a) (H a) := by
  have levelUltrafilter : Computable fun p : α × ℕ => torsionBound2 p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => recursiveLayerBound A n p.2
        (rootHeightBound (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1))) + 1) :=
    computable_nat_mul2 (computable_torsion_bound .snd)
      (computable_nat_add2 (computable_finset_range_sup (computable_nat_add2 (hk.comp .fst)
        (.const 1)) (computable_step_sum_height_param hA hC hk hH)) (.const 1))
  unfold zeroIndexBound
  exact computable_finset_range_sup (computable_nat_add2 (computable_nat_factorial6 hk) (.const 1)) levelUltrafilter

private theorem computable_finite_of
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => totalZeroBound A C (k a) (H a) := by
  have hPointwise : Computable fun p : (α × ℕ) × ℕ => recursiveLayerBound A p.2 p.1.2
      (rootHeightBound (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) +
      dominantRootBound p.2 p.1.2 (rootHeightBound (k p.1.1) (H p.1.1) p.1.2) := by
    have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
      hk.comp (Computable.fst.comp .fst)
    have hHReal : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
      hH.comp (Computable.fst.comp .fst)
    have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
    exact computable_nat_add2 (computable_step_sum_height_param hA hC hk hH)
      (computable_exponent_bound .snd hd (computable_height_param hk' hHReal hd))
  have levelUltrafilter : Computable fun p : α × ℕ => torsionBound2 p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => recursiveLayerBound A n p.2
        (rootHeightBound (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1)) +
        dominantRootBound n p.2 (rootHeightBound (k p.1) (H p.1) p.2)) + 1) :=
    computable_nat_mul2 (computable_torsion_bound .snd)
      (computable_nat_add2 (computable_finset_range_sup (computable_nat_add2 (hk.comp .fst)
        (.const 1)) hPointwise) (.const 1))
  unfold totalZeroBound
  exact computable_finset_range_sup (computable_nat_add2 (computable_nat_factorial6 hk) (.const 1)) levelUltrafilter

theorem computable_threshold_and_finite : ThresholdAndFiniteComputableSpec := by
  intro A C hA hC
  have hA' := hA.of_eq fun q : ℕ × ℕ × ℕ × ℕ =>
    show A q = A (q.1, q.2.1, q.2.2.1, q.2.2.2) from rfl
  have hC' := hC.of_eq fun q : ℕ × ℕ => show C q = C (q.1, q.2) from rfl
  exact ⟨computable_threshold_of (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd,
    computable_finite_of (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd⟩

end ArithmeticCore.Roth2.Subspace2
