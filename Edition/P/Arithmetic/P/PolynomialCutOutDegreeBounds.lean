/- Reading edition
Studies sets of projective points cut out by polynomials of bounded degree, bounding
degrees for images, preimages, and subgroup translates under polynomial maps given by
homogeneous coordinates.
-/

import P.Arithmetic.H.HomogeneousCutOutDegrees

namespace ArithmeticCore.CutOutDegree
open MvPolynomial

variable {L ι G : Type} [Field L]

structure IsCoordinates2 (Has : G → (ι → L) → Prop) : Prop where
  ne_zero : ∀ {P x}, Has P x → x ≠ 0
  smul : ∀ {P x} {t : L}, Has P x → t ≠ 0 → Has P (t • x)
  compatible3 : ∀ {P x y}, Has P x → Has P y → ∃ t : L, y = t • x
  ext : ∀ {P Q x}, Has P x → Has Q x → P = Q
  cover : ∀ P, ∃ x, Has P x

def mapsByPolynomials {κ : Type} (Has : G → (ι → L) → Prop) (V : Set G) (φ : G → G) (u : κ → ι → MvPolynomial ι L) : Prop :=
  ∀ Q ∈ V, ∀ y, Has Q y → (∃ j l, eval y (u j l) ≠ 0) ∧ ∀ j l, eval y (u j l) ≠ 0 → Has (φ Q) fun l => eval y (u j l)

def cutOutInDegree (Has : G → (ι → L) → Prop) (e : ℕ) (S : Set G) : Prop :=
  ∀ a, a ≠ 0 → (¬ ∃ b ∈ S, Has b a) →
    ∃ p : MvPolynomial ι L, p.totalDegree ≤ e ∧ eval a p ≠ 0 ∧ ∀ z, (∃ b ∈ S, Has b z) → eval z p = 0

variable {Has : G → (ι → L) → Prop} {κ κ' : Type} {V : Set G} {σ : κ → MvPolynomial ι L} {g : ℕ}

theorem cutOutInDegree.forms2 [Infinite L] (c : IsCoordinates2 Has) {e e' : ℕ} {S : Set G} (h : cutOutInDegree Has e S)
    (le : e ≤ e') : ∃ (μ : Type) (τ : μ → MvPolynomial ι L), (∀ i, ∃ d, (τ i).IsHomogeneous d) ∧
      (∀ i, (τ i).totalDegree ≤ e') ∧ ∀ y, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, Has b y) :=
  exists_homogeneous_equations_of_cone (Z := {y | ∃ b ∈ S, Has b y}) (fun _ ⟨b, hb, hz⟩ _ ht => ⟨b, hb, c.smul hz ht⟩) fun a ha out =>
    (h a ha out).imp fun _ hp => ⟨hp.1.trans le, hp.2⟩

theorem cutOutInDegree.preimage_cut_out [Infinite L] (c : IsCoordinates2 Has) (deg : ∀ i, (σ i).totalDegree ≤ g)
    (cut : ∀ y, y ≠ 0 → ((∀ i, eval y (σ i) = 0) ↔ ∃ Q ∈ V, Has Q y)) {φ : G → G} {u : κ' → ι → MvPolynomial ι L}
    (hu : ∀ j l, (u j l).totalDegree ≤ g) (given : mapsByPolynomials Has V φ u) {e : ℕ} (pos : 0 < e) {S : Set G}
    (h : cutOutInDegree Has e S) (ne : S.Nonempty) : cutOutInDegree Has (e * g) {Q | Q ∈ V ∧ φ Q ∈ S} := by
  intro a ha out
  by_cases on : ∀ i, eval a (σ i) = 0
  · obtain ⟨Q, hQ, has_transfer⟩ := (cut a ha).1 on
    obtain ⟨⟨j, l, hl⟩, all⟩ := given Q hQ a has_transfer
    have hWitness := all j l hl
    obtain ⟨p, dp, hNormLeR, zero⟩ := h _ (c.ne_zero hWitness) fun ⟨b, hb, hb'⟩ => out ⟨Q, ⟨hQ, c.ext hb' hWitness ▸ hb⟩, has_transfer⟩
    refine ⟨aeval (u j) p, (total_degree_aeval_le_mul3 p _ (hu j)).trans (Nat.mul_le_mul_right _ dp), ?_, ?_⟩
    · rw [eval_aeval6]
      exact hNormLeR
    rintro z ⟨R, ⟨hR, mem⟩, hz⟩
    rw [eval_aeval6]
    change eval _ p = 0
    by_cases some : ∃ l, eval z (u j l) ≠ 0
    · obtain ⟨l, hl⟩ := some
      exact zero _ ⟨_, mem, (given R hR z hz).2 j l hl⟩
    · obtain ⟨b, hb⟩ := ne
      obtain ⟨x, hx⟩ := c.cover b
      have := homogeneousComponent_eval_eq_zero (fun t ht => zero _ ⟨b, hb, c.smul hx ht⟩) 0
      rw [homogeneousComponent_zero, eval_C] at this
      rw [show (fun l => eval z (u j l)) = 0 from funext fun l => not_not.1 (not_exists.1 some l), eval_zero]
      exact this
  · obtain ⟨i, hi⟩ := not_forall.1 on
    exact ⟨σ i, (deg i).trans (Nat.le_mul_of_pos_left _ pos), hi, fun z ⟨R, hR, hz⟩ =>
      (cut z (c.ne_zero hz)).2 ⟨R, hR.1, hz⟩ i⟩

variable [CharZero L] [IsAlgClosed L] [Fintype ι] [Nonempty ι] [Fintype κ] [Fintype κ']

theorem image_cut_out (c : IsCoordinates2 Has) (deg : ∀ i, (σ i).totalDegree ≤ g)
    (cut : ∀ y, y ≠ 0 → ((∀ i, eval y (σ i) = 0) ↔ ∃ Q ∈ V, Has Q y)) {φ : G → G} {u : κ' → ι → MvPolynomial ι L}
    (hu : ∀ j l, (u j l).totalDegree ≤ g) (given : mapsByPolynomials Has V φ u) :
    cutOutInDegree Has (eliminationDegree (Fintype.card ι) (g + 1)) (φ '' V) := by
  classical
  intro a₀ ha out
  let f : κ × ι ⊕ κ' × ι × ι → ι → MvPolynomial ι L := Sum.elim (fun k l => if l = k.2 then σ k.1 else 0)
    fun k l => (if l = k.2.1 then u k.1 k.2.2 else 0) - if l = k.2.2 then u k.1 k.2.1 else 0
  have left (a y : ι → L) (i : κ) (b : ι) : eval y (∑ l, a l • f (.inl (i, b)) l) = a b * eval y (σ i) := by
    simp [f, smul_eval]
  have right (a y : ι → L) (j : κ') (b b' : ι) :
      eval y (∑ l, a l • f (.inr (j, b, b')) l) = a b * eval y (u j b') - a b' * eval y (u j b) := by
    simp [f, smul_sub, Finset.sum_sub_distrib, smul_eval]
  have ite (p : MvPolynomial ι L) (hp : p.totalDegree ≤ g) (l b : ι) : (if l = b then p else 0).totalDegree ≤ g := by
    split_ifs
    exacts [hp, by simp]
  obtain ⟨b, hb⟩ := Function.ne_iff.1 ha
  obtain ⟨p, dp, hNormLeR, zero⟩ := exists_bounded_degree_cone_eliminant f (g := g) (by
    rintro (k | k) l
    · exact ite _ (deg _) _ _
    · exact (totalDegree_sub _ _).trans (max_le (ite _ (hu _ _) _ _) (ite _ (hu _ _) _ _))) a₀ (fun y hy => by
    by_contra ne
    obtain ⟨Q, hQ, has_transfer⟩ := (cut y ne).1 fun i => (mul_eq_zero.1 ((left a₀ y i b).symm.trans (hy _))).resolve_left hb
    obtain ⟨⟨j, l, hl⟩, all⟩ := given Q hQ y has_transfer
    have minor (b' : ι) : a₀ b' * eval y (u j l) = a₀ l * eval y (u j b') :=
      sub_eq_zero.1 ((right a₀ y j b' l).symm.trans (hy _))
    have haLe4 : a₀ l ≠ 0 := fun h => mul_ne_zero hb hl (by rw [minor b, h, zero_mul])
    refine out ⟨φ Q, ⟨Q, hQ, rfl⟩, ?_⟩
    have := c.smul (all j l hl) (div_ne_zero haLe4 hl)
    convert this using 1
    funext b'
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← minor, mul_div_cancel_right₀ _ hl])
  refine ⟨p, dp, hNormLeR, ?_⟩
  rintro z ⟨_, ⟨Q, hQ, rfl⟩, hz⟩
  obtain ⟨y, hy⟩ := c.cover Q
  refine zero z y (c.ne_zero hy) fun t ht => ?_
  have has_transfer := c.smul hy ht
  rintro (⟨i, b⟩ | ⟨j, b, b'⟩)
  · rw [left, (cut _ (c.ne_zero has_transfer)).2 ⟨Q, hQ, has_transfer⟩ i, mul_zero]
  · rw [right]
    by_cases some : ∃ l, eval (t • y) (u j l) ≠ 0
    · obtain ⟨l, hl⟩ := some
      obtain ⟨s, hs⟩ := c.compatible3 hz ((given Q hQ _ has_transfer).2 j l hl)
      rw [congrFun hs b, congrFun hs b', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    · rw [not_not.1 (not_exists.1 some b), not_not.1 (not_exists.1 some b'), mul_zero, mul_zero, sub_zero]

theorem exists_subgroup_cut_out [CommGroup G] (c : IsCoordinates2 Has) (deg : ∀ i, (σ i).totalDegree ≤ g)
    (cut : ∀ y, y ≠ 0 → ((∀ i, eval y (σ i) = 0) ↔ ∃ Q ∈ V, Has Q y))
    (first : ∀ w ∈ V, ∃ u : κ' → ι → MvPolynomial ι L, (∀ j l, (u j l).totalDegree ≤ g) ∧
      mapsByPolynomials Has V (fun Q => Q * w⁻¹) u)
    (second : ∀ w ∈ V, ∃ u : κ' → ι → MvPolynomial ι L, (∀ j l, (u j l).totalDegree ≤ g) ∧
      mapsByPolynomials Has V (fun Q => w * Q⁻¹) u)
    (P : G) (H : Subgroup G) (hH : ∀ b ∈ H, P * b ∈ V) :
    ∃ H' : Subgroup G, H ≤ H' ∧ (∀ b ∈ H', P * b ∈ V) ∧
      cutOutInDegree Has (eliminationDegree (Fintype.card ι) (g + 1)) H' ∧
      cutOutInDegree Has (eliminationDegree (Fintype.card ι) (g + 1) * g) ((P * ·) '' H') := by
  let W : Set G := {w | ∀ h ∈ H, w * h ∈ V}
  have sub {w : G} (hw : w ∈ W) : w ∈ V := mul_one w ▸ hw 1 H.one_mem
  have bounded_images_form_sublattice {w b : G} (hw : w ∈ W) (hb : ∀ w ∈ W, w * b ∈ V) : w * b ∈ W := fun h hh => by
    rw [mul_right_comm]
    exact hb _ fun h' hh' => by rw [mul_assoc]; exact hw _ (H.mul_mem hh hh')
  let H' : Subgroup G :=
    { carrier := {b | (∀ w ∈ W, w * b ∈ V) ∧ ∀ w ∈ W, w * b⁻¹ ∈ V}
      one_mem' := ⟨fun w hw => by simpa using sub hw, fun w hw => by simpa using sub hw⟩
      mul_mem' := fun {a b} ha hb => ⟨fun w hw => by rw [← mul_assoc]; exact hb.1 _ (bounded_images_form_sublattice hw ha.1),
        fun w hw => by rw [mul_inv, ← mul_assoc]; exact hb.2 _ (bounded_images_form_sublattice hw ha.2)⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by simpa using ha.1⟩ }
  have hP : P ∈ W := hH
  have sep : cutOutInDegree Has (eliminationDegree (Fintype.card ι) (g + 1)) H' := by
    intro a ha out
    by_cases h₁ : ∃ w ∈ W, ¬ ∃ b ∈ (fun Q => Q * w⁻¹) '' V, Has b a
    · obtain ⟨w, hw, no⟩ := h₁
      obtain ⟨u, hu, given⟩ := first w (sub hw)
      obtain ⟨p, dp, hNormLeR, zero⟩ := image_cut_out c deg cut hu given a ha no
      exact ⟨p, dp, hNormLeR, fun z ⟨b, hb, hz⟩ => zero z ⟨b, ⟨w * b, hb.1 w hw, by simp⟩, hz⟩⟩
    by_cases h₂ : ∃ w ∈ W, ¬ ∃ b ∈ (fun Q => w * Q⁻¹) '' V, Has b a
    · obtain ⟨w, hw, no⟩ := h₂
      obtain ⟨u, hu, given⟩ := second w (sub hw)
      obtain ⟨p, dp, hNormLeR, zero⟩ := image_cut_out c deg cut hu given a ha no
      exact ⟨p, dp, hNormLeR, fun z ⟨b, hb, hz⟩ => zero z ⟨b, ⟨w * b⁻¹, hb.2 w hw, by simp⟩, hz⟩⟩
    obtain ⟨b, -, hb⟩ := not_not.1 fun no => h₁ ⟨P, hP, no⟩
    refine (out ⟨b, ⟨fun w hw => ?_, fun w hw => ?_⟩, hb⟩).elim
    · obtain ⟨_, ⟨Q, hQ, rfl⟩, has_transfer⟩ := not_not.1 fun no => h₁ ⟨w, hw, no⟩
      simpa [c.ext hb has_transfer] using hQ
    · obtain ⟨_, ⟨Q, hQ, rfl⟩, has_transfer⟩ := not_not.1 fun no => h₂ ⟨w, hw, no⟩
      simpa [c.ext hb has_transfer] using hQ
  refine ⟨H', fun h hh => ⟨fun w hw => hw h hh, fun w hw => hw _ (H.inv_mem hh)⟩, fun b hb => hb.1 P hP, sep, ?_⟩
  obtain ⟨u, hu, given⟩ := first P (sub hP)
  have eq : (P * ·) '' H' = {Q | Q ∈ V ∧ Q * P⁻¹ ∈ (H' : Set G)} := by
    ext Q
    refine ⟨?_, fun h => ⟨_, h.2, by simp⟩⟩
    rintro ⟨b, hb, rfl⟩
    exact ⟨hb.1 P hP, by simpa using hb⟩
  rw [eq]
  exact sep.preimage_cut_out c deg cut hu given (pow_pos (Nat.succ_pos _) _) ⟨1, H'.one_mem⟩

end ArithmeticCore.CutOutDegree
