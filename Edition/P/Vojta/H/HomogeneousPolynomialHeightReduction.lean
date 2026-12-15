/- Reading edition
Combines a height inequality for homogeneous polynomial maps with weighted elimination
bounds, using partial derivative estimates and determinants that recover individual
coordinates.
-/

module

public import P.Vojta.E.ExplicitHeightBoundImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open NumberField Height MvPolynomial Module

section Bounds

variable {G G' : ℕ → ℕ}

private theorem self_le_growth (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans (hG.2 b) |>.trans' (by simp)

private theorem two_pow_le_growth2 (hG : Good G) (b : ℕ) : 2 ^ b ≤ G b :=
  (Nat.pow_le_pow_left (by omega : 2 ≤ b + 2) b).trans
    ((Nat.pow_le_pow_right (by omega) (by omega : b ≤ b + 2)).trans (hG.2 b))

private theorem iterate_le_iterate_of_le_of_le5 (hG : Good G) {i j b c : ℕ} (hij : i ≤ j) (hbc : b ≤ c) :
    G^[i] b ≤ G^[j] c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] c := hG.1.iterate i hbc
    _ ≤ G^[k] (G^[i] c) := Function.id_le_iterate_of_id_le (self_le_growth hG) k _
    _ = G^[i + k] c := by rw [add_comm, Function.iterate_add_apply]

private theorem bounded_of_degree_and_coeff_le_growth {n g : ℕ} (hG : Lift G G') (hn : n ≤ g) (H : MvPolynomial (Fin n) ℤ)
    (hIndexWeightEq : H.totalDegree ≤ G (2 ^ g)) (hcoeff : ∀ a, (H.coeff a).natAbs ≤ G (2 ^ g)) :
    Bounded2 (G' g) H := by
  classical
  set D := G (2 ^ g)
  set E := G (G g)
  have hDE : D ≤ E := hG.1.1 (two_pow_le_growth2 hG.1 g)
  have hg4 : g ≤ E := (self_le_growth hG.1 g).trans (self_le_growth hG.1 _)
  have hE : G E ≤ G' g := (iterate_le_iterate_of_le_of_le5 hG.1 (by norm_num : 3 ≤ 99) le_rfl).trans (hG.2 g)
  have hsupp : H.support ⊆ (Fintype.piFinset fun _ : Fin n => Finset.range (D + 1)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding := by
    intro a ha
    refine Finset.mem_map.mpr ⟨a, Fintype.mem_piFinset.mpr fun i => ?_, by simp⟩
    refine Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((?_ : a i ≤ _).trans (le_totalDegree ha) |>.trans hIndexWeightEq))
    by_cases hi : i ∈ a.support
    · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  have hcard : H.support.card ≤ (D + 1) ^ n :=
    (Finset.card_le_card hsupp).trans (by simp)
  refine ⟨hIndexWeightEq.trans (hDE.trans ((self_le_growth hG.1 E).trans hE)), ?_⟩
  calc ∑ a ∈ H.support, (H.coeff a).natAbs ≤ H.support.card * D := by
        simpa using Finset.sum_le_card_nsmul _ _ _ fun a _ => hcoeff a
    _ ≤ (D + 1) ^ n * (D + 1) := Nat.mul_le_mul hcard (by omega)
    _ = (D + 1) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ (E + 2) ^ (E + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G E := hG.1.2 E
    _ ≤ G' g := hE
    _ ≤ 2 ^ G' g := Nat.lt_two_pow_self.le

private theorem two_mul_growth_add_mul_le_lift (hG : Lift G G') (g d : ℕ) :
    2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ G' (g + d) := by
  set A := G (g + d)
  set B := G A
  have hA : (g + d + 2) ^ 2 ≤ A :=
    (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + d + 2)).trans (hG.1.2 _)
  have hgd : 2 ^ g + d ≤ 2 ^ (g + d) := by
    have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have h2 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    rw [pow_add]; nlinarith
  have hA1 : 2 ^ g + d ≤ A := hgd.trans (two_pow_le_growth2 hG.1 _)
  have hA2 : 3 * g ≤ A := le_trans (by nlinarith) hA
  have hAB : A ≤ B := self_le_growth hG.1 A
  have hB : 4 ≤ B := le_trans (by nlinarith) (hA.trans hAB)
  have h3 : (B + 2) ^ 3 ≤ G B :=
    (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ B + 2)).trans (hG.1.2 B)
  have h4 : G^[3] (g + d) ≤ G' (g + d) :=
    (iterate_le_iterate_of_le_of_le5 hG.1 (by norm_num : 3 ≤ 99) le_rfl).trans (hG.2 _)
  calc 2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ 2 * B + 2 * B * B := by
        gcongr
        · exact hG.1.1 hA1
        · exact hG.1.1 hA2
        · exact le_trans (by omega) ((self_le_growth hG.1 _).trans hAB)
    _ ≤ (B + 2) ^ 3 := by
        have h5 : (B + 2) ^ 3 = B ^ 3 + 6 * B ^ 2 + 12 * B + 8 := by ring
        rw [h5]; nlinarith
    _ ≤ G B := h3
    _ ≤ G' (g + d) := h4

end Bounds

section MainLemmas2

variable {ι κ : Type}

private theorem nat_abs_coeff_le_sum_nat_abs_coeff (P : MvPolynomial ι ℤ) (a : ι →₀ ℕ) :
    (P.coeff a).natAbs ≤ ∑ b ∈ P.support, (P.coeff b).natAbs := by
  by_cases h : a ∈ P.support
  · exact Finset.single_le_sum (f := fun b => (P.coeff b).natAbs) (fun _ _ => Nat.zero_le _) h
  · simp [notMem_support_iff.mp h]

private theorem sum_nat_abs_coeff_rename_of_injective3 {f : ι → κ} (hf : Function.Injective f)
    (P : MvPolynomial ι ℤ) :
    ∑ b ∈ (rename f P).support, ((rename f P).coeff b).natAbs =
      ∑ b ∈ P.support, (P.coeff b).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem sum_nat_abs_coeff_pderiv_le (P : MvPolynomial ι ℤ) (i : ι) :
    ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs ≤
      P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  have hinj : Function.Injective fun a : ι →₀ ℕ => a + Finsupp.single i 1 :=
    add_left_injective _
  have hmem : ∀ a ∈ (pderiv i P).support, a + Finsupp.single i 1 ∈ P.support := by
    intro a ha
    rw [MvPolynomial.mem_support_iff] at ha ⊢
    intro h
    rw [coeff_pderiv, h, zero_mul] at ha
    exact ha rfl
  calc ∑ a ∈ (pderiv i P).support, ((pderiv i P).coeff a).natAbs
      ≤ ∑ a ∈ (pderiv i P).support, P.totalDegree * (P.coeff (a + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hIndexWeightEq := le_totalDegree (hmem a ha)
        set b : ι →₀ ℕ := a + Finsupp.single i 1 with hb
        have hi : b i ≤ b.sum fun _ e => e := by
          by_cases h : i ∈ b.support
          · exact Finset.single_le_sum (f := fun j => b j) (fun _ _ => Nat.zero_le _) h
          · simp [Finsupp.notMem_support_iff.mp h]
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        gcongr
        have : ((a i : ℤ) + 1).natAbs = b i := by simp [hb]; omega
        rw [this]
        exact hi.trans hIndexWeightEq
    _ = P.totalDegree * ∑ b ∈ (pderiv i P).support.image fun a => a + Finsupp.single i 1,
          (P.coeff b).natAbs := by
        rw [← Finset.mul_sum, Finset.sum_image fun a _ b _ h => hinj h]
    _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := by
        gcongr
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact hmem a ha

private theorem bounded_pderiv_of_homogeneous {g N : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous N)
    (hb : Bounded2 g P) (i : ι) : Bounded2 (3 * g) (pderiv i P) := by
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  refine ⟨?_, ?_⟩
  · by_cases h0 : P = 0
    · simp [h0]
    · have := hP.totalDegree h0
      have := hP.pderiv (i := i) |>.totalDegree_le
      have := hb.1
      omega
  · calc _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs := sum_nat_abs_coeff_pderiv_le P i
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hb.1.trans hg.le) hb.2
      _ ≤ 2 ^ (3 * g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

private theorem unit_weighted_iff_homogeneous (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun _ => Pi.single () 1) k ↔ P.IsHomogeneous (k ()) := by
  have hw : ∀ d : ι →₀ ℕ,
      Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d = fun _ => Finsupp.weight 1 d := by
    intro d; ext u; simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · have := congrFun ((hw d).symm.trans (h hd)) ()
    simpa using this
  · rw [hw d, h hd]

end MainLemmas2

private def augmentedIdentityRow {n : ℕ} {F : Type} [Field F] (w : Fin n → F) (s : Fin n) :
    Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

private def replaceColumnIndex {n : ℕ} : Option (Fin n) → Fin n → Fin n ⊕ Unit :=
  fun o => o.elim Sum.inl fun s => Function.update Sum.inl s (Sum.inr ())

private theorem det_augmented_identity_minor {n : ℕ} {F : Type} [Field F] (w : Fin n → F)
    (o : Option (Fin n)) :
    (Matrix.of fun s t => augmentedIdentityRow w s (replaceColumnIndex o t)).det = o.elim 1 w := by
  classical
  cases o with
  | none =>
    have : (Matrix.of fun s t => augmentedIdentityRow w s (replaceColumnIndex none t)) = 1 := by
      ext s t; simp [augmentedIdentityRow, replaceColumnIndex, Matrix.one_apply]
    simp [this]
  | some s =>
    have : (Matrix.of fun s' t => augmentedIdentityRow w s' (replaceColumnIndex (some s) t)) =
        1 + Matrix.replicateCol Unit (w - Pi.single s (1 : F)) *
          Matrix.replicateRow Unit (Pi.single s (1 : F)) := by
      ext s' t
      by_cases ht : t = s
      · subst ht
        simp [augmentedIdentityRow, replaceColumnIndex, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
      · simp [augmentedIdentityRow, replaceColumnIndex, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          Function.update_apply, ht]
    rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp

theorem homogeneous_bound_of_elimination : HomogeneousBoundOfElimination := by
  intro G G' hG hRatCase hValuationLe g n N Φ hN hΦ hb hOff2 F _ _ x hx h0
  classical
  have hPhiNeZero : Φ ≠ 0 := by
    rintro rfl
    have := congrFun (hOff2 1 fun i => by simp) none
    simp at this
  have hNLeG : N ≤ g := (hΦ.totalDegree hPhiNeZero).symm.le.trans hb.1
  have hg : g < 2 ^ g := Nat.lt_two_pow_self
  let j : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl
  have hj : Function.Injective j := by rintro (_ | a) (_ | b) h <;> simp_all [j]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxPrimeComp : x' ∘ j = x := by funext o; cases o <;> rfl
  have hxx' : logHeight x' = logHeight x := by
    refine le_antisymm ?_ ?_
    · have : x' = x ∘ Sum.elim some fun _ => none := by funext l; cases l <;> rfl
      rw [this]; exact logHeight_comp_le _ _
    · rw [← hxPrimeComp]; exact logHeight_comp_le _ _
  have hDerivative : ∀ o, aeval x' (pderiv (j o) (rename j Φ)) = aeval x (pderiv o Φ) := by
    intro o; rw [pderiv_rename hj, aeval_rename, hxPrimeComp]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  have hUpper : HeightFunctions.Small2 (fun _ : Fin n ⊕ Unit => ()) (2 ^ g) (rename j Φ) := by
    refine ⟨⟨fun _ => N, (unit_weighted_iff_homogeneous _ _).mpr hΦ.rename_isHomogeneous⟩,
      (totalDegree_rename_le j Φ).trans (hb.1.trans hg.le), fun a => ?_⟩
    exact (nat_abs_coeff_le_sum_nat_abs_coeff _ a).trans ((sum_nat_abs_coeff_rename_of_injective3 hj Φ).le.trans hb.2)
  obtain hH | hh := hValuationLe (2 ^ g) (Fin n) Unit Unit (fun _ => ()) (fun _ => rename j Φ)
    (by simp; omega) (fun _ => hUpper) F x' (augmentedIdentityRow w)
    (fun _ => by rw [aeval_rename, hxPrimeComp, hx])
    (by rw [Matrix.det_unique, Matrix.of_apply]; exact (hDerivative none).trans_ne h0)
    (fun _ _ => rfl)
    (fun s _ => by
      rw [Fintype.sum_sum_type]
      simp only [augmentedIdentityRow, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
      rw [show (Sum.inl s : Fin n ⊕ Unit) = j (some s) from rfl, hDerivative,
        show (Sum.inr default : Fin n ⊕ Unit) = j none from rfl, hDerivative]
      simp only [w]
      field_simp
      ring)
  · obtain ⟨H, hHNonneg, ⟨⟨k, hk⟩, hHDegree, hHEstimate⟩, hHx⟩ := hH
    exact Or.inl ⟨H, k (), hHNonneg, (unit_weighted_iff_homogeneous H k).mp hk,
      bounded_of_degree_and_coeff_le_growth hG (by omega) H hHDegree hHEstimate, hHx⟩
  right
  set d := finrank ℚ F
  set L := 1 + Real.log |(discr F : ℝ)|
  have hL : 1 ≤ L := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg this
    linarith
  have hUniform2 : ∀ b, HeightFunctions.blockLogHeight (fun _ : Fin n ⊕ Unit => ()) x' b = logHeight x := by
    intro b
    rw [← hxx']
    exact logHeight_comp_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _) x'
  simp only [hUniform2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_unit,
    nsmul_eq_mul, Nat.cast_one, one_mul, growthValue] at hh
  let forms2 : Option (Fin n) → MvPolynomial (Option (Fin n)) ℤ :=
    fun o => o.elim (pderiv none Φ) fun s => -pderiv (some s) Φ
  have hForms := hRatCase (3 * g) (N - 1) (Option (Fin n)) (Option (Fin n)) forms2
    (by simp; omega)
    (fun o => by
      cases o with
      | none => exact ⟨hΦ.pderiv, bounded_pderiv_of_homogeneous hΦ hb none⟩
      | some s =>
        refine ⟨hΦ.pderiv.neg, ?_⟩
        simpa [forms2, Bounded2, totalDegree_neg] using bounded_pderiv_of_homogeneous hΦ hb (some s))
    (fun y hy => hOff2 y fun i => by
      cases i with
      | none => exact hy none
      | some s => simpa [forms2] using hy (some s))
    F x
  have hPartial : (fun o => aeval x (forms2 o)) =
      c • fun o => (Matrix.of fun s t => augmentedIdentityRow w s (replaceColumnIndex o t)).det := by
    funext o
    cases o with
    | none => simp [forms2, det_augmented_identity_minor, hc]
    | some s =>
      simp only [forms2, det_augmented_identity_minor, Pi.smul_apply, smul_eq_mul, Option.elim_some, w, map_neg]
      field_simp
  have hInd2 : logHeight (fun o => aeval x (forms2 o)) ≤
      logHeight fun I : {I : Fin n → Fin n ⊕ Unit //
        (fun _ : Fin n ⊕ Unit => ()) ∘ I = (fun _ => ()) ∘ (Sum.inl : Fin n → Fin n ⊕ Unit)} =>
          (Matrix.of fun s t => augmentedIdentityRow w s (I.1 t)).det := by
    rw [hPartial, logHeight_smul_eq_logHeight _ h0]
    exact logHeight_comp_le (ι := Option (Fin n)) (fun o => ⟨replaceColumnIndex o, rfl⟩)
      fun I : {I : Fin n → Fin n ⊕ Unit // (fun _ : Fin n ⊕ Unit => ()) ∘ I =
        (fun _ => ()) ∘ (Sum.inl : Fin n → Fin n ⊕ Unit)} =>
          (Matrix.of fun s t => augmentedIdentityRow w s (I.1 t)).det
  have hLabelBound := hInd2.trans hh
  change _ ≤ _ + (G (3 * g) : ℝ) * d at hForms
  simp only [growthValue]
  have hEstimate20 : ((2 * G (2 ^ g + d) + 2 * G (3 * g) * d : ℕ) : ℝ) * L ≤ (G' (g + d) : ℝ) * L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast two_mul_growth_add_mul_le_lift hG g d) (by linarith)
  push_cast at hEstimate20
  have hx0 := logHeight_nonneg x
  have hN1 : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
  have hq : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    gcongr
    linarith
  have hSumLeHalf := mul_le_mul_of_nonneg_right hq hx0
  have hNh := mul_le_mul_of_nonneg_right hN1 hx0
  have hd : (G (3 * g) : ℝ) * d ≤ G (3 * g) * d * L :=
    le_mul_of_one_le_right (by positivity) hL
  nlinarith

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
