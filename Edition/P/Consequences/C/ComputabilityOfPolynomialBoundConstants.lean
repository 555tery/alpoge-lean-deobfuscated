/- Reading edition
Builds computable arithmetic and translated polynomial bounds to show that a computable
ternary function yields computable constants of five, three and two arguments.
-/

module

public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

namespace ArithmeticResults.PolynomialSieveBounds

variable {α : Type} [Primcodable α]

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

private theorem computable_nat_affine {f : α → ℕ} (hf : Computable f) (c e : ℕ) :
    Computable fun a => c * f a + e :=
  computable_nat_add2 (computable_nat_mul2 (Computable.const c) hf) (Computable.const e)

private theorem computable_degree_height_factor {d H : α → ℕ} (hd : Computable d) (hH : Computable H) :
    Computable fun a => univariateBezoutBound (d a) (H a) :=
  show Computable fun a => ((2 * d a + 1) * ((d a + 1) * H a)) ^ (2 * d a + 1) from
    computable_nat_pow2
      (computable_nat_mul2 (computable_nat_affine hd 2 1) (computable_nat_mul2 (computable_nat_affine hd 1 1) hH
        |>.of_eq fun a => by rw [one_mul]))
      (computable_nat_affine hd 2 1)

private theorem computable_degree_height_scale {d H b : α → ℕ} (hd : Computable d) (hH : Computable H)
    (hb : Computable b) : Computable fun a => univariatePrimeCutoff (d a) (H a) (b a) :=
  show Computable fun a => univariateBezoutBound (d a) (H a) + 18 * (d a + 1) * (b a + 1) from
    computable_nat_add2 (computable_degree_height_factor hd hH)
      (computable_nat_mul2 (computable_nat_mul2 (Computable.const 18)
        ((computable_nat_affine hd 1 1).of_eq fun a => by rw [one_mul]))
        ((computable_nat_affine hb 1 1).of_eq fun a => by rw [one_mul]))

private theorem computable_twice_height_add_three {H : α → ℕ} (hH : Computable H) :
    Computable fun a => translationStep (H a) :=
  show Computable fun a => 2 * H a + 3 from computable_nat_affine hH 2 3

private theorem computable_four_mul_succ {e : α → ℕ} (he : Computable e) :
    Computable fun a => shiftMultiplicityBound (e a) :=
  show Computable fun a => 4 * (e a + 1) from
    computable_nat_mul2 (Computable.const 4) ((computable_nat_affine he 1 1).of_eq fun a => by
      rw [one_mul])

private theorem computable_exponent_scale {e b : α → ℕ} (he : Computable e) (hb : Computable b) :
    Computable fun a => translationCount (e a) (b a) :=
  show Computable fun a => 12 * (shiftMultiplicityBound (e a) + 1) * (b a + 1) from
    computable_nat_mul2 (computable_nat_mul2 (Computable.const 12)
        ((computable_nat_affine (computable_four_mul_succ he) 1 1).of_eq fun a => by rw [one_mul]))
      ((computable_nat_affine hb 1 1).of_eq fun a => by rw [one_mul])

private theorem computable_translate_product_bound {d H J l : α → ℕ} (hd : Computable d)
    (hH : Computable H) (hIndexJ : Computable J) (hl : Computable l) :
    Computable fun a => translatedProductHeight (d a) (H a) (J a) (l a) :=
  show Computable fun a => ((d a + 1) * H a * (J a * l a + 1) ^ d a) ^ J a from
    computable_nat_pow2
      (computable_nat_mul2
        (computable_nat_mul2 ((computable_nat_affine hd 1 1).of_eq fun a => by rw [one_mul]) hH)
        (computable_nat_pow2 ((computable_nat_affine (computable_nat_mul2 hIndexJ hl) 1 1).of_eq fun a => by
          rw [one_mul]) hd))
      hIndexJ

private theorem computable_ternary_height_bound {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H J : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hIndexJ : Computable J) :
    Computable fun a => translatedProductRadicalConstant K (d a) (H a) (J a) := by
  have hS := computable_translate_product_bound hd hH hIndexJ (computable_twice_height_add_three hH)
  have hKS : Computable fun a =>
      K (J a * d a) (translatedProductHeight (d a) (H a) (J a) (translationStep (H a))) 0 :=
    hK.comp (Computable.pair (computable_nat_mul2 hIndexJ hd) (Computable.pair hS (Computable.const 0)))
  exact computable_nat_add2
    (computable_nat_mul2 (computable_nat_mul2 hS (computable_nat_pow2 (Computable.const 2)
      (computable_nat_mul2 hIndexJ hd))) hKS) hS

private theorem computable_degree_height_exp_scale {d H e b : α → ℕ} (hd : Computable d)
    (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => univariateIntervalScale (d a) (H a) (e a) (b a) :=
  show Computable fun a => 12 * (b a + 1) *
      (shiftMultiplicityBound (e a) * translationStep (H a) + d a * translationCount (e a) (b a)) +
        univariatePrimeCutoff (d a) (H a) (b a) from
    computable_nat_add2
      (computable_nat_mul2
        (computable_nat_mul2 (Computable.const 12)
          ((computable_nat_affine hb 1 1).of_eq fun a => by rw [one_mul]))
        (computable_nat_add2 (computable_nat_mul2 (computable_four_mul_succ he) (computable_twice_height_add_three hH))
          (computable_nat_mul2 hd (computable_exponent_scale he hb))))
      (computable_degree_height_scale hd hH hb)

private theorem computable_four_arg_const {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => univariateSquareTailThreshold K (d a) (H a) (e a) (b a) :=
  show Computable fun a => univariateIntervalScale (d a) (H a) (e a) (b a) ^ (e a + 1) +
      translationCount (e a) (b a) * translationStep (H a) +
      9 * translatedProductRadicalConstant K (d a) (H a) (translationCount (e a) (b a)) *
        univariatePrimeCutoff (d a) (H a) (b a) ^ (4 * e a + 5) + 1 from
    computable_nat_add2
      (computable_nat_add2
        (computable_nat_add2
          (computable_nat_pow2 (computable_degree_height_exp_scale hd hH he hb)
            ((computable_nat_affine he 1 1).of_eq fun a => by rw [one_mul]))
          (computable_nat_mul2 (computable_exponent_scale he hb) (computable_twice_height_add_three hH)))
        (computable_nat_mul2
          (computable_nat_mul2 (Computable.const 9)
            (computable_ternary_height_bound hK hd hH (computable_exponent_scale he hb)))
          (computable_nat_pow2 (computable_degree_height_scale hd hH hb) (computable_nat_affine he 4 5))))
      (Computable.const 1)

private theorem computable_five_arg_const {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H k e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hk : Computable k) (he : Computable e)
    (hb : Computable b) :
    Computable fun a => powerFreeIntervalThreshold K (d a) (H a) (k a) (e a) (b a) :=
  show Computable fun a => univariateSquareTailThreshold K (d a) (H a) (e a) (b a) +
      (3 * (b a + 1) * 4 ^ (k a * univariatePrimeCutoff (d a) (H a) (b a))) ^ (e a + 1) from
    computable_nat_add2 (computable_four_arg_const hK hd hH he hb)
      (computable_nat_pow2
        (computable_nat_mul2
          (computable_nat_mul2 (Computable.const 3)
            ((computable_nat_affine hb 1 1).of_eq fun a => by rw [one_mul]))
          (computable_nat_pow2 (Computable.const 4)
            (computable_nat_mul2 hk (computable_degree_height_scale hd hH hb))))
        ((computable_nat_affine he 1 1).of_eq fun a => by rw [one_mul]))

private theorem computable_degree_height_threshold {d H : α → ℕ} (hd : Computable d)
    (hH : Computable H) : Computable fun a => densityPrimeCutoff (d a) (H a) :=
  show Computable fun a => univariateBezoutBound (d a) (H a) + 2 * d a + 2 from
    computable_nat_add2 (computable_nat_add2 (computable_degree_height_factor hd hH)
      (computable_nat_mul2 (Computable.const 2) hd)) (Computable.const 2)

theorem computable_derived_constants3 : UnivariateThresholdComputability := by
  intro K hK
  refine ⟨?_, ?_, ?_⟩
  · exact computable_five_arg_const hK Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  · have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
    have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have hk : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    exact computable_five_arg_const hK hd hH hk (Computable.const 0)
      (computable_nat_mul2 (Computable.const 4) (computable_nat_pow2 (Computable.const 4)
        (computable_nat_mul2 hk (computable_degree_height_threshold hd hH))))
  · exact computable_five_arg_const hK (Computable.const 1) (Computable.const 1)
      (Computable.const 2) Computable.fst Computable.snd

end ArithmeticResults.PolynomialSieveBounds
