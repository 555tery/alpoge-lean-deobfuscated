/- Reading edition
Proves Hensel lifting for Witt vectors over a characteristic p ring. Iterated Teichmüller
corrections raise the order of vanishing, stay congruent, and converge to an exact root
congruent to the start.
-/

module
public import P.Vojta.M.ModelEliminationStatementChain

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.WittConstruction
namespace PolynomialRootLifting

open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement)

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem truncEq_iff {n : ℕ} {a b : WittVector p A} :
    WittCoeffAgreement n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this

theorem eval_congr_of_truncEq (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : WittCoeffAgreement m a b) :
    WittCoeffAgreement m (f.eval a) (f.eval b) := by
  rw [truncEq_iff] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

theorem iterate_verschiebung_add (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_add]

theorem coeff_zero_iterate_frobenius3 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

theorem exists_eval_shift_correction (g : Polynomial (WittVector p A)) (j : ℕ) (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, iterate_verschiebung_add, iterate_verschiebung_add, ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring

def exists_power_series_correction (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

theorem henselStep_spec [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j) {θ : WittVector p A}
    (h0 : WittCoeffAgreement j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    WittCoeffAgreement (j + 1) (g.eval (exists_power_series_correction g j θ)) 0 ∧ WittCoeffAgreement j (exists_power_series_correction g j θ) θ := by
  have hCoeffZero : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := exists_eval_shift_correction g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) hCoeffZero
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [exists_power_series_correction, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, coeff_zero_iterate_frobenius3, coeff_zero_iterate_frobenius3,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : WittCoeffAgreement j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [truncEq_iff] at hz ⊢
    rw [exists_power_series_correction, map_add, hz, map_zero, add_zero]

def ultrafilterProd (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => exists_power_series_correction g (n + k) (ultrafilterProd g n θ k)

theorem hensel_iterate_spec [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n) {θ : WittVector p A}
    (h0 : WittCoeffAgreement n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    WittCoeffAgreement (n + k) (g.eval (ultrafilterProd g n θ k)) 0 ∧ WittCoeffAgreement n (ultrafilterProd g n θ k) θ ∧
      ((Polynomial.derivative g).eval (ultrafilterProd g n θ k)).coeff 0 = ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := henselStep_spec g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact eval_congr_of_truncEq (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos

theorem hensel_iterate_congruent [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n) {θ : WittVector p A}
    (h0 : WittCoeffAgreement n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (hkLeLam : k ≤ l) : WittCoeffAgreement (n + k) (ultrafilterProd g n θ l) (ultrafilterProd g n θ k) := by
  induction l, hkLeLam using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l hkLeLam ih =>
    have s := (henselStep_spec g (j := n + l) (by omega) (hensel_iterate_spec g hn h0 hu l).1
      ((hensel_iterate_spec g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem polynomial_root_lifting : ArithmeticCore.V.WittConstruction.PolynomialRootLifting := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (ultrafilterProd g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, WittCoeffAgreement (m + 1) (WittVector.mk p fun i => (ultrafilterProd g n θ (i + 1)).coeff i) (ultrafilterProd g n θ (m + 1)) :=
      fun m i hi => ((hensel_iterate_congruent g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [eval_congr_of_truncEq g (hθ i) i (Nat.lt_succ_self i), (hensel_iterate_spec g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (hensel_iterate_spec g hn h0 hu (i + 1)).2.1 i hi

end PolynomialRootLifting
end ArithmeticCore.V.WittConstruction
