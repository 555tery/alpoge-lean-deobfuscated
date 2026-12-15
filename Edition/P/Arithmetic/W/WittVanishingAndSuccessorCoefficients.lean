/- Reading edition
Constructs a filtration by vanishing initial Witt coordinates and uses a filtered Taylor
estimate to derive the successor coefficient formula for polynomial evaluation.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirements
public import Q.AdditionalResults.S.ShiftedTeichmullerExpansions

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem witt_vanishing_of_le {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : WittAuxiliary.WittVanishing.Z m w) :
    WittAuxiliary.WittVanishing.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def wittVanishingSubgroup (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | WittAuxiliary.WittVanishing.Z n w}
  add_mem' hx hy := (WittAuxiliary.EquivariantBasisChanges.add_coeff_of_low_zero hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def wittVanishingFiltration [CharP S p] : WittAuxiliary.Filtration2 (WittVector p S) where
  F x := wittVanishingSubgroup (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := witt_vanishing_of_le (by omega) (WittAuxiliary.WittVanishing.Z.mul ha hb)

theorem witt_vanishing_filtration_monotone [CharP S p] : Monotone (wittVanishingFiltration p S).F :=
  fun _ _ hxy _ hw => witt_vanishing_of_le (by omega) hw

theorem add_coeff_of_right_vanishing {n : ℕ} (x y : WittVector p S) (hy : WittAuxiliary.WittVanishing.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have selectionMatrix : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : WittAuxiliary.WittVanishing.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [selectionMatrix, if_neg (not_not.2 hl)]
  have hs := WittAuxiliary.EquivariantBasisChanges.add_coeff_of_low_zero h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [selectionMatrix, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, selectionMatrix, selectionMatrix, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem sum_vanishing_and_coeff {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, WittAuxiliary.WittVanishing.Z n (f i)) :
    WittAuxiliary.WittVanishing.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := WittAuxiliary.EquivariantBasisChanges.add_coeff_of_low_zero (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem mul_coeff_of_right_vanishing [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : WittAuxiliary.WittVanishing.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem eval_translate_coeff_zero {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => WittAuxiliary.EquivariantBasisChanges.translateWitt j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => WittAuxiliary.EquivariantBasisChanges.translateWitt j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact WittAuxiliary.EquivariantBasisChanges.truncate_truncWitt j (a i)
  exact WittAuxiliary.truncate_eq_iff_coeff.1 h 0 (Nat.zero_le j)

theorem sub_translate_vanishing_and_coeff (a : WittVector p S) (j : ℕ) :
    WittAuxiliary.WittVanishing.Z (j + 1) (a - WittAuxiliary.EquivariantBasisChanges.translateWitt j a) ∧
        (a - WittAuxiliary.EquivariantBasisChanges.translateWitt j a).coeff (j + 1) = a.coeff (j + 1) := by
  have selectionMatrix : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have hSelect : WittAuxiliary.EquivariantBasisChanges.translateWitt j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [selectionMatrix]
    simp [WittAuxiliary.EquivariantBasisChanges.translateWitt]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - WittAuxiliary.EquivariantBasisChanges.translateWitt j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [hSelect]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [selectionMatrix, if_neg (by omega)]
  · rw [selectionMatrix, if_pos (by omega)]

end ArithmeticCore.UniformSelection.AuxVar

open MvPolynomial ArithmeticCore.UniformSelection.AuxVar in
theorem ArithmeticCore.UniformSelection.AuxVar.witt_coeff_formula_of_taylor_estimate : ∀ (p : ℕ) [Fact p.Prime],
    ArithmeticCore.UniformSelection.AuxVar.WittCoeffFormulaOfTaylorEstimate p := by
  intro p _
  unfold ArithmeticCore.UniformSelection.AuxVar.WittCoeffFormulaOfTaylorEstimate ArithmeticCore.UniformSelection.AuxVar.WittSuccessorCoeffFormula
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => WittAuxiliary.EquivariantBasisChanges.translateWitt j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have hZ : ∀ i, WittAuxiliary.WittVanishing.Z (j + 1) (h i) := fun i => (sub_translate_vanishing_and_coeff (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (wittVanishingFiltration p S) 0 (j + 1) P.totalDegree t h P witt_vanishing_filtration_monotone
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      witt_vanishing_of_le (by simp) (hZ i)⟩) le_rfl).2
  have hTAdd : t + h = a := by funext i; simp [hh]
  rw [hTAdd] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have hZR : WittAuxiliary.WittVanishing.Z (j + 2) R := witt_vanishing_of_le (by simp; omega) hT'
  have hTermsInZ : ∀ i ∈ (Finset.univ : Finset σ), WittAuxiliary.WittVanishing.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => witt_vanishing_of_le (by simp) (WittAuxiliary.WittVanishing.Z.mul (i := 0) (fun l hl =>
        absurd hl (Nat.not_lt_zero l)) (hZ i))
  have hsum := sum_vanishing_and_coeff Finset.univ _ (j + 1) hTermsInZ
  have hY := WittAuxiliary.EquivariantBasisChanges.add_coeff_of_low_zero hsum.1 (witt_vanishing_of_le (by omega) hZR)
  have hTaylorExpand : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [hTaylorExpand, add_coeff_of_right_vanishing _ _ hY.1, hY.2, hsum.2, hZR (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_coeff_of_right_vanishing _ _ (hZ i), ht, eval_translate_coeff_zero, (sub_translate_vanishing_and_coeff (a i) j).2]
