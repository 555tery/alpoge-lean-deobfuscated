/- Reading edition
Combines torsion cardinality bounds and small polynomial annihilators to obtain a nonzero
polynomial that lowers the dimension of an equivariant image.
-/

module
public import P.Consequences.T.TorsionCountViaDegreeBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.nonzeroAnnihilatorOfDegreeBound
open MvPolynomial

theorem aeval_end_commutes_with_add_hom {W V : Type} [AddCommGroup W] [AddCommGroup V] (s : Module.End ℤ W)
    (π : Module.End ℤ V) (g : W →+ V) (hg : ∀ w, g (s w) = π (g w)) (φ : Polynomial ℤ) (w : W) :
    Polynomial.aeval π φ (g w) = g (Polynomial.aeval s φ w) := by
  have hp : ∀ (j : ℕ) (x : W), (π ^ j) (g x) = g ((s ^ j) x) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih => intro x; rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hg]
  induction φ using Polynomial.induction_on' with
  | add p q hp' hq' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp', hq', map_add]
  | monomial j a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, hp, map_zsmul]

theorem card_prime_power_torsion_le {W : Type} [AddCommGroup W] (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite)
    {l : ℕ} (hl : l ≠ 0) (k : ℕ) : Nat.card {w : W | l ^ k • w = 0} ≤ Nat.card {w : W | l • w = 0} ^ k := by
  classical
  have hF : ∀ j, Finite {w : W | l ^ j • w = 0} := fun j => (hfin _ (pow_ne_zero _ hl)).to_subtype
  have hOneLeF : Finite {w : W | l • w = 0} := (hfin _ hl).to_subtype
  induction k with
  | zero =>
    haveI := hF 0
    have : Subsingleton {w : W | l ^ 0 • w = 0} :=
      ⟨fun a b => Subtype.ext (by have ha := a.2; have hb := b.2; simp_all)⟩
    rw [pow_zero (Nat.card _)]
    exact Finite.card_le_one_iff_subsingleton.2 this
  | succ k ih =>
    let σ : W → W := fun y => if h : ∃ w, l • w = y then h.choose else 0
    have hσ : ∀ w : W, l • σ (l • w) = l • w := fun w => by
      have h : ∃ w', l • w' = l • w := ⟨w, rfl⟩
      simp only [σ, dif_pos h]
      exact h.choose_spec
    let e : {w : W | l ^ (k + 1) • w = 0} → {w : W | l ^ k • w = 0} × {w : W | l • w = 0} :=
      fun w => (⟨l • w.1, by
        have h := w.2
        simp only [Set.mem_setOf_eq] at h ⊢
        rw [smul_smul, ← pow_succ]
        exact h⟩, ⟨w.1 - σ (l • w.1), by simp only [Set.mem_setOf_eq, smul_sub, hσ, sub_self]⟩)
    have he : Function.Injective e := by
      intro a b h
      simp only [e, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1] at h2
      exact Subtype.ext (sub_left_inj.1 h2)
    calc Nat.card {w : W | l ^ (k + 1) • w = 0}
        ≤ Nat.card ({w : W | l ^ k • w = 0} × {w : W | l • w = 0}) := Nat.card_le_card_of_injective e he
      _ = Nat.card {w : W | l ^ k • w = 0} * Nat.card {w : W | l • w = 0} := Nat.card_prod _ _
      _ ≤ Nat.card {w : W | l • w = 0} ^ (k + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

theorem exists_small_annihilating_polynomial {W : Type} [AddCommGroup W] (s : Module.End ℤ W) (B : AddSubgroup W) [Finite B]
    (hB : ∀ w ∈ B, s w ∈ B) {w : W} (hw : w ∈ B) (K e : ℕ) (h : Nat.card B < 2 ^ (e * (K + 1))) :
    ∃ φ : Polynomial ℤ, φ ≠ 0 ∧ φ.natDegree ≤ K ∧ (∀ i, |φ.coeff i| < 2 ^ e) ∧ Polynomial.aeval s φ w = 0 := by
  classical
  have hPowBound8 : ∀ (j : ℕ) (x : W), x ∈ B → (s ^ j) x ∈ B := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hB _ (ih x hx)
  have hmem : ∀ φ : Polynomial ℤ, Polynomial.aeval s φ w ∈ B := by
    intro φ
    induction φ using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, LinearMap.add_apply]; exact B.add_mem hp hq
    | monomial j a =>
      rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
      exact B.zsmul_mem (hPowBound8 j w hw) a
  let F : (Fin (K + 1) → Fin (2 ^ e)) → Polynomial ℤ :=
    fun a => ∑ i : Fin (K + 1), Polynomial.C ((a i : ℕ) : ℤ) * Polynomial.X ^ (i : ℕ)
  have hc : ∀ a (i : Fin (K + 1)), (F a).coeff i = ((a i : ℕ) : ℤ) := by
    intro a i
    simp only [F, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      exact fun h => hj (Fin.ext h.symm)
    · simp
  have hc' : ∀ a (j : ℕ), K < j → (F a).coeff j = 0 := by
    intro a j hj
    simp only [F, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    have := i.2
    omega
  haveI := Fintype.ofFinite B
  let m : (Fin (K + 1) → Fin (2 ^ e)) → B := fun a => ⟨Polynomial.aeval s (F a) w, hmem _⟩
  have hcard : Fintype.card B < Fintype.card (Fin (K + 1) → Fin (2 ^ e)) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
    exact h
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt m hcard
  refine ⟨F a - F b, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hab
    funext i
    have := congrArg (fun p => Polynomial.coeff p i) h0
    simp only [Polynomial.coeff_sub, hc, Polynomial.coeff_zero, sub_eq_zero] at this
    exact Fin.ext (by exact_mod_cast this)
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [Polynomial.coeff_sub, hc' a j (by exact_mod_cast hj), hc' b j (by exact_mod_cast hj), sub_zero]
  · intro j
    by_cases hj : j ≤ K
    · have h1 := hc a ⟨j, by omega⟩
      have h2 := hc b ⟨j, by omega⟩
      simp only at h1 h2
      rw [Polynomial.coeff_sub, h1, h2]
      have ha : (((a ⟨j, by omega⟩ : Fin (2 ^ e)) : ℕ) : ℤ) < 2 ^ e := by exact_mod_cast (a ⟨j, by omega⟩).2
      have hb : (((b ⟨j, by omega⟩ : Fin (2 ^ e)) : ℕ) : ℤ) < 2 ^ e := by exact_mod_cast (b ⟨j, by omega⟩).2
      rw [abs_lt]
      constructor <;> omega
    · rw [Polynomial.coeff_sub, hc' a j (by omega), hc' b j (by omega), sub_zero, abs_zero]
      positivity
  · have := congrArg Subtype.val heq
    simp only [m] at this
    rw [map_sub, LinearMap.sub_apply, this, sub_self]

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : ProjectiveGroupCoords law V)

theorem exists_polynomial_dim_drop (hIndexWeightEq : rationalSubfieldDegreeBound) {q : ℕ} (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W] (s : Module.End ℤ W)
    (g : W →+ V) (hg : ∀ w, g (s w) = π (g w)) (hDivEq2 : isDivisibleSubgroup (⊤ : AddSubgroup W))
    (hTorsion2 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) (hNonzero : ∃ w, g w ≠ 0) :
    ∃ φ : Polynomial ℤ, φ ≠ 0 ∧ dim c (Set.range fun w => Polynomial.aeval π φ (g w)) < dim c (Set.range g) := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨C, hC⟩ := exists_kernel_translation_card_bound c hIndexWeightEq (Set.range g)
  obtain ⟨M, hMBound, hM⟩ := polyRepresentable_aeval_endo c π hπ
  set d := dim c (Set.range g) with hd
  obtain ⟨w, hw⟩ := hNonzero
  have hN := (hTorsion2 w).addOrderOf_pos
  have hu1 : addOrderOf (g w) ≠ 1 := fun h => hw (AddMonoid.addOrderOf_eq_one_iff.1 h)
  obtain ⟨l, hl, hlu⟩ := Nat.exists_prime_and_dvd hu1
  obtain ⟨b, m₁, hm₁, hN'⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l hl.ne_one
  set w₀ := m₁ • w with hw₀
  have hTorsion6 : l ^ b • w₀ = 0 := by rw [hw₀, smul_smul, ← hN', addOrderOf_nsmul_eq_zero]
  have hgNe2 : g w₀ ≠ 0 := by
    intro h0
    rw [hw₀, map_nsmul] at h0
    exact hm₁ (hlu.trans (addOrderOf_dvd_of_nsmul_eq_zero h0))
  set hEq7 := Nat.card {x : W | l • x = 0}
  have hCoeff4 : 0 < hEq7 := by
    haveI := (hfin l hl.ne_zero).to_subtype
    exact Nat.card_pos_iff.2 ⟨⟨⟨0, by simp⟩⟩, inferInstance⟩
  set m := 2 * M ^ d
  have hm : 2 * M ^ d < 2 ^ m := Nat.lt_two_pow_self
  set K := hEq7 ^ (m + 1)
  have hK : hEq7 ^ (m + 1) < 2 ^ (K + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  obtain ⟨CK, hCKPos, hCK⟩ := hM K
  set e := b + C * CK ^ d + 1
  have he0 : e ≠ 0 := by omega
  have hbe : b ≤ e := by omega
  have hESq : C * CK ^ d < 2 ^ e := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  set k := e * m
  obtain ⟨theta_transport_of_fixes_level_eight, -, hwk⟩ := hDivEq2 (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  let B : AddSubgroup W :=
    { carrier := {x | l ^ (k + b) • x = 0}
      add_mem' := fun {x y} hx hy => by simp_all [smul_add]
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simp_all [smul_neg] }
  haveI : Finite B := (hfin _ (pow_ne_zero _ hl.ne_zero)).to_subtype
  have hB : ∀ x ∈ B, s x ∈ B := fun x hx => by
    change l ^ (k + b) • s x = 0
    rw [← map_nsmul, show l ^ (k + b) • x = 0 from hx, map_zero]
  have hThetaMemB : theta_transport_of_fixes_level_eight ∈ B := by
    change l ^ (k + b) • theta_transport_of_fixes_level_eight = 0
    rw [pow_add, mul_comm, ← smul_smul, hwk, hTorsion6]
  have hCard9 : Nat.card B < 2 ^ (e * (K + 1)) := by
    calc Nat.card B ≤ hEq7 ^ (k + b) := card_prime_power_torsion_le hfin hl.ne_zero (k + b)
      _ ≤ hEq7 ^ (e * (m + 1)) := Nat.pow_le_pow_right hCoeff4 (by rw [Nat.mul_succ]; omega)
      _ = (hEq7 ^ (m + 1)) ^ e := by rw [← pow_mul, mul_comm]
      _ < (2 ^ (K + 1)) ^ e := Nat.pow_lt_pow_left hK he0
      _ = 2 ^ (e * (K + 1)) := by rw [← pow_mul, mul_comm]
  obtain ⟨φ, hPhiNonneg, hPhi2, hPhiEq3, hφw⟩ := exists_small_annihilating_polynomial s B hB hThetaMemB K e hCard9
  set t₀ := g theta_transport_of_fixes_level_eight
  have ht₀ : Polynomial.aeval π φ t₀ = 0 := by rw [aeval_end_commutes_with_add_hom s π g hg, hφw, map_zero]
  have hSmulEq5 : l ^ k • t₀ = g w₀ := by rw [← map_nsmul, hwk]
  have hValEq : l ^ k < addOrderOf t₀ := by
    have hdvd : addOrderOf t₀ ∣ l ^ (k + b) :=
      addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul]; exact (show l ^ (k + b) • theta_transport_of_fixes_level_eight =
          0 from hThetaMemB).symm ▸ map_zero g)
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hl).1 hdvd
    rw [ha]
    by_contra hle
    push_neg at hle
    apply hgNe2
    rw [← hSmulEq5]
    have : addOrderOf t₀ ∣ l ^ k := ha ▸ Nat.pow_dvd_pow l (by
      by_contra h
      push_neg at h
      exact absurd hle (not_le.2 (Nat.pow_lt_pow_right hl.one_lt h)))
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 this
  let Θ : Finset V := (Finset.range (l ^ k + 1)).image fun j => j • t₀
  have hΘ : Θ.card = l ^ k + 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have hi' : i < addOrderOf t₀ := by
      have := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      omega
    have hj' : j < addOrderOf t₀ := by
      have := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      omega
    exact nsmul_injOn_Iio_addOrderOf hi' hj' hij
  have hrange : (⇑(Polynomial.aeval π φ).toAddMonoidHom) '' Set.range g =
      Set.range fun w => Polynomial.aeval π φ (g w) := by
    rw [← Set.range_comp]
    rfl
  have hGood : polyRepresentable c ⇑(Polynomial.aeval π φ).toAddMonoidHom (CK * M ^ e) := hCK e φ hPhi2 hPhiEq3
  have hle := hC (CK * M ^ e) (Polynomial.aeval π φ).toAddMonoidHom (Nat.mul_pos hCKPos (pow_pos hMBound _)) hGood
    (by rw [hrange]; exact hcon φ hPhiNonneg) Θ
    (by
      intro t ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      refine ⟨⟨j • theta_transport_of_fixes_level_eight, map_nsmul g j theta_transport_of_fixes_level_eight⟩, ?_⟩
      change Polynomial.aeval π φ (j • t₀) = 0
      rw [map_nsmul, ht₀, smul_zero])
    (by
      rintro _ ⟨w', rfl⟩ t ht
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      exact ⟨w' + j • theta_transport_of_fixes_level_eight, by rw [map_add, map_nsmul]⟩)
  rw [hΘ] at hle
  have h1 : C * (CK * M ^ e) ^ d < 2 ^ e * M ^ (e * d) := by
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hESq (pow_pos hMBound _)
  have h2 : 2 ^ e * M ^ (e * d) < 2 ^ k := by
    calc 2 ^ e * M ^ (e * d) = (2 * M ^ d) ^ e := by rw [mul_pow, ← pow_mul, mul_comm d e]
      _ < (2 ^ m) ^ e := Nat.pow_lt_pow_left hm he0
      _ = 2 ^ k := by rw [← pow_mul, mul_comm]
  have h3 : 2 ^ k ≤ l ^ k := Nat.pow_le_pow_left hl.two_le k
  omega

end ArithmeticResults.LogCotangent2.nonzeroAnnihilatorOfDegreeBound

namespace ArithmeticResults.LogCotangent2

open nonzeroAnnihilatorOfDegreeBound in
theorem assemble_torsion_dimension_descent : nonzeroAnnihilatorOfDegreeBound := by
  intro hIndexWeightEq κ _ _ r n law V _ c q π _ hπ W _ s f hf hDivEq2 hTorsion2 hfin
  suffices h : ∀ (d : ℕ) (F₀ : Polynomial ℤ), F₀ ≠ 0 →
      dim c (Set.range fun w => Polynomial.aeval π F₀ (f w)) = d →
      ∃ F : Polynomial ℤ, F ≠ 0 ∧ ∀ w, Polynomial.aeval π F (f w) = 0 from
    h _ 1 one_ne_zero rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro F₀ hF₀ hd
  by_cases h0 : ∀ w, Polynomial.aeval π F₀ (f w) = 0
  · exact ⟨F₀, hF₀, h0⟩
  push_neg at h0
  let g : W →+ V := (Polynomial.aeval π F₀).toAddMonoidHom.comp f
  have hg : ∀ w, g (s w) = π (g w) := fun w => by
    change Polynomial.aeval π F₀ (f (s w)) = π (Polynomial.aeval π F₀ (f w))
    rw [hf]
    exact aeval_end_commutes_with_add_hom π π π.toAddMonoidHom (fun _ => rfl) F₀ (f w)
  obtain ⟨φ, hφ, hlt⟩ := exists_polynomial_dim_drop c hIndexWeightEq π hπ s g hg hDivEq2 hTorsion2 hfin h0
  have e1 : (Set.range fun w => Polynomial.aeval π (φ * F₀) (f w)) =
      Set.range fun w => Polynomial.aeval π φ (g w) := by
    ext v
    simp [g, map_mul, Module.End.mul_apply]
  refine ih _ ?_ (φ * F₀) (mul_ne_zero hφ hF₀) rfl
  rw [e1, ← hd]
  exact hlt

end ArithmeticResults.LogCotangent2
