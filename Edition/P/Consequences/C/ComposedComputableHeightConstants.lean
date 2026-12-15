/- Reading edition
Composes reduction maps with abc-type constants to produce height inequalities for
separable polynomials, and proves the resulting explicit constant functions are
computable.
-/

module
public import P.Consequences.U.UniformPolynomialRadicalPredicates

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

private lemma heightIneq_mono_const {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε C C' : ℝ} (h : C ≤ C')
    (H : PolynomialHeightBound2 F f ε C) : PolynomialHeightBound2 F f ε C' :=
  fun x hx => (H x hx).trans (by linarith)

private lemma abcIneq_of_height_bound {F : Type} [Field F] [NumberField F] {δ K : ℝ} (hδ : 0 < δ)
    (H : ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * logarithmicRadical2 y + K) : AbcHeightAt F δ (K / (1 + δ)) := by
  intro y hy0 hy1
  have h1 : (1 + δ) ≠ 0 := by positivity
  rw [mul_add, mul_div_cancel₀ K h1]
  exact H y hy0 hy1

private lemma log_abs_discr_nonneg11 (F : Type) [Field F] [NumberField F] : 0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma inv_succ_pos (m : ℕ) : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity

def composedConstUniform (D C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := A d (D e H n) + C e H n

def composedConstSharp (D C : ℕ → ℕ → ℕ → ℕ) (C' : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := C' d (D e H n) + C e H n

def composedConstField (D C : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ) (e H n : ℕ) : ℕ := K (D e H n) + C e H n

theorem composed_bound_uniform {D C : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hM : NumberFieldPolynomialTransfer D C)
    (hA : ∀ d m : ℕ, FieldInequalityAt d (1 / ((m : ℝ) + 1)) (A d m)) : LinearDiscriminantPolynomialBound
        (composedConstUniform D C A) := by
  intro f hf H d n hH F _ _ hd
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hDeltaDef
  have hδ : 0 < δ := inv_succ_pos m
  set L := log |(discr F : ℝ)|
  have hL : 0 ≤ L := log_abs_discr_nonneg11 F
  have habc : AbcHeightAt F δ ((A d m : ℝ) * (1 + L) / (1 + δ)) := abcIneq_of_height_bound hδ (hA d m F hd)
  refine heightIneq_mono_const ?_ (hM f hf H n hH F _ habc)
  have h1 : (A d m : ℝ) * (1 + L) / (1 + δ) ≤ (A d m : ℝ) * (1 + L) :=
    div_le_self (by positivity) (by linarith)
  have h2 : (C f.natDegree H n : ℝ) ≤ (C f.natDegree H n : ℝ) * (1 + L) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  simp only [composedConstUniform, Nat.cast_add]
  nlinarith

theorem composed_bound_sharp {D C : ℕ → ℕ → ℕ → ℕ} {C' : ℕ → ℕ → ℕ} (hM : NumberFieldPolynomialTransfer D C)
    (hC : ∀ d m : ℕ, SharpInequalityAt2 d (1 / ((m : ℝ) + 1)) (C' d m)) : NormalizedDiscriminantPolyBound
        (composedConstSharp D C C') := by
  intro f hf H d n hH F _ _ hd
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hDeltaDef
  have hδ : 0 < δ := inv_succ_pos m
  set L := log |(discr F : ℝ)|
  have habc : AbcHeightAt F δ (L / d + (C' d m : ℝ) / (1 + δ)) := by
    intro y hy0 hy1
    have h1 : (1 + δ) ≠ 0 := by positivity
    have := hC d m F hd y hy0 hy1
    rw [← add_assoc, mul_add (1 + δ) _ ((C' d m : ℝ) / (1 + δ)), mul_div_cancel₀ _ h1]
    linarith
  refine heightIneq_mono_const ?_ (hM f hf H n hH F _ habc)
  have h1 : (C' d m : ℝ) / (1 + δ) ≤ (C' d m : ℝ) := div_le_self (by positivity) (by linarith)
  simp only [composedConstSharp, Nat.cast_add]
  linarith

theorem composed_bound_field {D C : ℕ → ℕ → ℕ → ℕ} (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ}
    (hM : NumberFieldPolynomialTransfer D C) (hK : NumberFieldHeightRadicalBound F K) :
        FixedFieldPolynomialHeightBound F (composedConstField D C K) := by
  intro f hf H n hH
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hDeltaDef
  have hδ : 0 < δ := inv_succ_pos m
  have habc : AbcHeightAt F δ ((K m : ℝ) / (1 + δ)) := abcIneq_of_height_bound hδ (hK m)
  refine heightIneq_mono_const ?_ (hM f hf H n hH F _ habc)
  have h1 : (K m : ℝ) / (1 + δ) ≤ (K m : ℝ) := div_le_self (by positivity) (by linarith)
  simp only [composedConstField, Nat.cast_add]
  linarith

private lemma computable_proj_triple :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ) := by
  have h3 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  exact Computable.fst.pair (h2.pair h3)

theorem composedConstUniform_computable {D C : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => composedConstUniform D C A p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hD' : Computable fun p : ℕ × ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => D q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hD computable_proj_triple
  have hC'' : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => C q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hC computable_proj_triple
  have hA' : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.2.2.1 (D p.1 p.2.1 p.2.2.2) :=
    hA.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) hD'
  exact (Primrec.nat_add.to_comp).comp hA' hC''

theorem composedConstSharp_computable {D C : ℕ → ℕ → ℕ → ℕ} {C' : ℕ → ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hC' : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => composedConstSharp D C C' p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hD' : Computable fun p : ℕ × ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => D q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hD computable_proj_triple
  have hC'' : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => C q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hC computable_proj_triple
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => C' p.2.2.1 (D p.1 p.2.1 p.2.2.2) :=
    hC'.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) hD'
  exact (Primrec.nat_add.to_comp).comp hS hC''

theorem composedConstField_computable {D C : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => composedConstField D C K p.1 p.2.1 p.2.2 := by
  exact (Primrec.nat_add.to_comp).comp (hK.comp hD) hC

end ArithmeticResults
