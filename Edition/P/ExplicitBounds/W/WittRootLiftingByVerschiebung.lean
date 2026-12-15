/- Reading edition
Lifts an approximate Witt root with invertible zeroth derivative coordinate to an exact
root by successive Verschiebung corrections that preserve earlier coordinates.
-/

import P.ExplicitBounds.W.WittPerturbationWeightFiltration

noncomputable section

namespace ArithBounds.WittPerturbations
open WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

private theorem eval_preserves_witt_congruence (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A}
    (h : Construction6.coeffsAgreeBelow m a b) : Construction6.coeffsAgreeBelow m (f.eval a) (f.eval b) := by
  rw [agree_iff_truncate_eq] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

private theorem add_verschiebung_iterate_congr {j : ℕ} (θ t : WittVector p A) :
    Construction6.coeffsAgreeBelow j (θ + verschiebung^[j] t) θ := by
  have hz : Construction6.coeffsAgreeBelow j (verschiebung^[j] t) 0 := fun i hi => by
    rw [iterate_verschiebung_coeff_eq_zero _ hi, zero_coeff]
  rw [agree_iff_truncate_eq] at hz ⊢
  rw [map_add, hz, map_zero, add_zero]

private theorem eval_add_verschiebung_coeff [CharP A p] (g : Polynomial (WittVector p A))
    {j : ℕ} (hj : 0 < j) {θ : WittVector p A} (h0 : Construction6.coeffsAgreeBelow j (g.eval θ) 0) (t :
        WittVector p A) :
    (g.eval (θ + verschiebung^[j] t)).coeff j =
      (g.eval θ).coeff j + t.coeff 0 * ((Polynomial.derivative g).eval θ).coeff 0 ^ p ^ j := by
  obtain ⟨k, hk⟩ := g.binomExpansion θ (verschiebung^[j] t)
  have hs := eq_iterate_verschiebung (x := g.eval θ) fun i hi => (h0 i hi).trans (zero_coeff _ _ _)
  have he : g.eval (θ + verschiebung^[j] t) = verschiebung^[j] ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) := by
    rw [hk, iterate_map_add, iterate_map_add, ← iterate_verschiebung_mul_left,
      ← iterate_verschiebung_mul_left, ← hs]
    ring
  have hc := iterate_verschiebung_coeff (p := p) ((g.eval θ).shift j +
      t * frobenius^[j] ((Polynomial.derivative g).eval θ) +
      t * frobenius^[j] (verschiebung^[j] t * k)) j 0
  rw [zero_add] at hc
  rw [he, hc]
  simp only [add_coeff_zero, mul_coeff_zero, iterate_frobenius_coeff, shift_coeff, add_zero,
    iterate_verschiebung_coeff_eq_zero _ hj, zero_mul, mul_zero,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

private def wittRootCorrection (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) :
    WittVector p A :=
  θ + verschiebung^[j] (teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

private theorem witt_root_correction_spec [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A} (h0 : Construction6.coeffsAgreeBelow j (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    Construction6.coeffsAgreeBelow (j + 1) (g.eval (wittRootCorrection g j θ)) 0 ∧
        Construction6.coeffsAgreeBelow j (wittRootCorrection g j θ)
        θ := by
  refine ⟨fun i hi => ?_, add_verschiebung_iterate_congr _ _⟩
  rcases Nat.lt_or_ge i j with hij | hij
  · exact eval_preserves_witt_congruence g (add_verschiebung_iterate_congr _ _) i hij |>.trans (h0 i hij)
  · obtain rfl : i = j := by omega
    rw [wittRootCorrection, eval_add_verschiebung_coeff      g hj h0, teichmuller_coeff_zero, mul_assoc,
      ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow, zero_coeff]
    ring

private def wittRootIterate (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) :
    ℕ → WittVector p A
  | 0 => θ
  | k + 1 => wittRootCorrection g (n + k) (wittRootIterate g n θ k)

private theorem witt_root_iterate_spec [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A} (h0 : Construction6.coeffsAgreeBelow n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    Construction6.coeffsAgreeBelow (n + k) (g.eval (wittRootIterate g n θ k)) 0 ∧ Construction6.coeffsAgreeBelow n (wittRootIterate g n
        θ k) θ ∧
      ((Polynomial.derivative g).eval (wittRootIterate g n θ k)).coeff 0 =
        ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := witt_root_correction_spec g (by omega) ih1 (ih3 ▸ hu)
    refine ⟨s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact eval_preserves_witt_congruence _ (fun i hi => s2 i (by omega)) 0 one_pos

private theorem witt_root_iterates_congr [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ}
    (hn : 0 < n) {θ : WittVector p A} (h0 : Construction6.coeffsAgreeBelow n (g.eval θ) 0)
    (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ} (hkLeL : k ≤ l) :
    Construction6.coeffsAgreeBelow (n + k) (wittRootIterate g n θ l) (wittRootIterate g n θ k) := by
  induction l, hkLeL using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l hkLeL ih =>
    obtain ⟨h1, -, h3⟩ := witt_root_iterate_spec g hn h0 hu l
    have s := (witt_root_correction_spec g (by omega) h1 (h3 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem witt_root_lifting : WittRootLifting2 := by
  intro p _ A _ _ n g θ hn h0 hu
  set θ' : WittVector p A := WittVector.mk p fun i => (wittRootIterate g n θ (i + 1)).coeff i
  have hSuccessorProperty (m : ℕ) : Construction6.coeffsAgreeBelow (m + 1) θ' (wittRootIterate g n θ (m + 1)) := fun i hi =>
    (witt_root_iterates_congr g hn h0 hu (k := i + 1) (by omega) i (by omega)).symm
  refine ⟨θ', WittVector.ext fun i => ?_, fun i hi => ?_⟩
  · rw [eval_preserves_witt_congruence g (hSuccessorProperty i) i i.lt_succ_self,
      (witt_root_iterate_spec g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (witt_root_iterate_spec g hn h0 hu (i + 1)).2.1 i hi

end ArithBounds.WittPerturbations
