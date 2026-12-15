/- Reading edition
Defines indexing of incidence values by pairs, builds matched witness lists, and produces
integer relations for valuation cover sections, assembling these into the polynomial
presentation search statement.
-/

module

public import P.Vojta.V.ValuationCoverAtlasCertificate
public import P.Vojta.J.JacobianChartExtensions
public import P.Vojta.J.JacobianChartCertEncoding

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2

open CertificateExistence

open MvPolynomial Encodable ArithmeticCore.V.Vojta

def paddedPairCoordinate {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d : ℕ) : K :=
  if hj : d / (2 * G) < J then
    if hk : d % (2 * G) / 2 < f ⟨d / (2 * G), hj⟩ then
      if d % 2 = 0 then (v ⟨_, hj⟩ ⟨_, hk⟩).1 else (v ⟨_, hj⟩ ⟨_, hk⟩).2
    else 1
  else 1

lemma incidenceValues_eq {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d j : ℕ) (hj : j < J) (k : ℕ) (hk : k < f ⟨j, hj⟩)
    (h1 : d / (2 * G) = j) (h2 : d % (2 * G) / 2 = k) :
    paddedPairCoordinate G J f v d = if d % 2 = 0 then (v ⟨j, hj⟩ ⟨k, hk⟩).1 else (v ⟨j, hj⟩ ⟨k, hk⟩).2 := by
  subst h1 h2
  simp only [paddedPairCoordinate, hj, hk, dite_true]

lemma incidenceValues_pair {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ) (hf : ∀ j, f j ≤ G)
    (v : (j : Fin J) → Fin (f j) → K × K) (j : Fin J) (k : Fin (f j)) :
    paddedPairCoordinate G J f v (2 * G * j + 2 * k) = (v j k).1 ∧
      paddedPairCoordinate G J f v (2 * G * j + 2 * k + 1) = (v j k).2 := by
  have hk : (k : ℕ) < G := lt_of_lt_of_le k.2 (hf j)
  have hG : 0 < 2 * G := by omega
  have hd : ∀ e < 2, (2 * G * j + (2 * k + e)) / (2 * G) = j ∧
      (2 * G * j + (2 * k + e)) % (2 * G) / 2 = k ∧ (2 * G * j + (2 * k + e)) % 2 = e := by
    intro e he
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt (by omega), zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.add_comm, mul_assoc, Nat.add_mul_mod_self_left]
      omega
  obtain ⟨hPair2, hNondeg9, hLt03⟩ := hd 0 (by norm_num)
  obtain ⟨hEleven, h12, h13⟩ := hd 1 (by norm_num)
  rw [Nat.add_zero] at hPair2 hNondeg9 hLt03
  rw [← Nat.add_assoc] at hEleven h12 h13
  constructor
  · rw [incidenceValues_eq G J f v _ j j.2 k k.2 hPair2 hNondeg9]
    simp [hLt03]
  · rw [incidenceValues_eq G J f v _ j j.2 k k.2 hEleven h12]
    simp [h13]

lemma double_block_offset_le {G J j m : ℕ} (hj : j < J) (hm : m ≤ G) : 2 * G * j + 2 * m ≤ 2 * G * J := by
  have h := Nat.mul_le_mul_left (2 * G) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at h
  omega

lemma exists_list_matching {α β : Type} (p : β → α → Bool) (Q : β → Prop) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true ∧ Q y) :
    ∃ cutAtSix : List β, cutAtSix.length = l.length ∧ (cutAtSix.zip l).all (fun q => p q.1 q.2) = true ∧
      ∀ y ∈ cutAtSix, Q y := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨y, hy, hQ⟩ := h x List.mem_cons_self
    obtain ⟨cutAtSix, hlen, imported_bound_spec, hQs⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    refine ⟨y :: cutAtSix, by simp [hlen], by simp [hy, imported_bound_spec], ?_⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hQ
    · exact hQs z hz

lemma exists_relation_for_sections (hL : SignedPolynomialCorrectness) {K : Type} [Field K] [CharZero K] (a B : ℕ)
    (ζ : ℕ → K) (MixedArithmeticBounds : List (List ℕ)) (haLe2 : a ≤ B)
    (hpos : ∀ (i : ℕ) (hi : i < MixedArithmeticBounds.length), ∀ m ∈ MixedArithmeticBounds[i], a ≤ m ∧ m < B ∧ ζ m ≠ 0)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < MixedArithmeticBounds.length), ∀ m ∈ MixedArithmeticBounds[i], (ζ m)⁻¹ ∈ O) :
    ∀ ch ∈ MixedArithmeticBounds.sections, ∃ c : SearchProcedure2 × SearchProcedure2,
      (c.1.isNonzeroBelow a && c.2.usesAllowedVariables a ch && c.2.all fun m => m.2.any (a ≤ ·)) = true ∧
        toPolynomial4 (c.1.sub2 c.2) ∈ supported ℤ (Set.Iio B) ∧
          aeval ζ (toPolynomial4 (c.1.sub2 c.2)) = 0 := by
  intro ch hch
  have hF := List.mem_sections.1 hch
  have hlen : ch.length = MixedArithmeticBounds.length := hF.length_eq
  have hmem : ∀ (i : ℕ) (hi : i < ch.length), ch[i] ∈ MixedArithmeticBounds[i] := fun i hi => by
    simpa using hF.get hi (by omega)
  have hBounded3 : ∀ i ∈ ch, a ≤ i ∧ i < B := by
    intro i hi
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hi
    obtain ⟨h1, h2, -⟩ := hpos i' (by omega) _ (hmem i' hi')
    exact ⟨h1, h2⟩
  have hcov' : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ j : Fin ch.length, (ζ ch[j])⁻¹ ∈ O := by
    intro O hO
    obtain ⟨i, hi, h⟩ := hcov O hO
    exact ⟨⟨i, by omega⟩, h _ (hmem i (by omega))⟩
  have hxz : ∀ j : Fin ch.length, (ζ ch[j])⁻¹ * ζ ch[j] = 1 := fun j =>
    inv_mul_cancel₀ (hpos j (by omega) _ (hmem j j.2)).2.2
  obtain ⟨e, P, he, hPEq2, hPm, hsupp, hVal2⟩ :=
    exists_valuation_cover_cert hL a B ζ ch hBounded3 haLe2 (fun j => (ζ ch[j])⁻¹) hxz hcov'
  exact ⟨(e, P), by simp [he, hPEq2, hPm], hsupp, hVal2⟩

theorem polynomial_presentation_search : AtlasCertificateReduction := by
  intro hL K _ _ a n ξ W hWs hWNeZero hKer hRatioBound J A hA
  classical
  have hLimit4 : ∀ j, ∃ C' : JacobianChart (fun i : Fin a => ξ i) n, ChartExtends (A j) C' ∧
      ∀ t : Fin (a + n + 1), ∃ i j k, C'.x j * ξ t = C'.x i - C'.x k :=
    fun j => exists_extend_represent_family (A j) (fun t : Fin (a + n + 1) => ξ t)
  choose C valuation_criterion hEntry7 using hLimit4
  set G := Finset.univ.sup fun j => n + (C j).s with hGEq2
  have hG : ∀ j, n + (C j).s ≤ G := fun j =>
    Finset.le_sup (f := fun j => n + (C j).s) (Finset.mem_univ j)
  set L := 2 * G * J with hLDef
  set v : (j : Fin J) → Fin (n + (C j).s) → K × K := fun j k =>
    ((C j).x (finSumFinEquiv.symm k), ((C j).x (finSumFinEquiv.symm k))⁻¹) with hWitness
  set κ : ℕ → K := paddedPairCoordinate G J (fun j => n + (C j).s) v with hκ
  set ζ : ℕ → K := fun t => if t ≤ a + n then ξ t else κ (t - (a + n + 1)) with hζ
  have hAgree5 : ∀ t ≤ a + n, ζ t = ξ t := fun t ht => by simp [hζ, ht]
  have hShift18 : ∀ d, ζ (a + n + 1 + d) = κ d := fun d => by
    have h : ¬ a + n + 1 + d ≤ a + n := by omega
    simp only [hζ, h, ite_false]
    congr 1
    omega
  have hAgree : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = aeval ξ f := fun f hf =>
    aeval_eq_of_eq_on_supported ζ ξ (fun t ht => hAgree5 t (by simp only [Set.mem_Iio] at ht; omega))
      f hf
  have hEvalEq39 : ∀ f ∈ supported ℤ (Set.Iio (a + n)), aeval ζ f = aeval ξ f := fun f hf =>
    hAgree f (supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hf)
  have hsFamily : ∀ (j : Fin J) (k : Fin (n + (C j).s)),
      ζ (a + n + 1 + 2 * G * j + 2 * k) = (C j).x (finSumFinEquiv.symm k) ∧
        ζ (a + n + 1 + 2 * G * j + 2 * k + 1) = ((C j).x (finSumFinEquiv.symm k))⁻¹ := by
    intro j k
    obtain ⟨h1, h2⟩ := incidenceValues_pair G J (fun j => n + (C j).s) hG v j k
    have e1 : a + n + 1 + 2 * G * j + 2 * k = a + n + 1 + (2 * G * j + 2 * k) := by ring
    have e2 : a + n + 1 + 2 * G * j + 2 * k + 1 = a + n + 1 + (2 * G * j + 2 * k + 1) := by ring
    rw [e2, e1, hShift18, hShift18]
    exact ⟨h1, h2⟩
  obtain ⟨hEq7, hCoeff4, hExtend5⟩ := exists_encode_vars_bounded hL W (a + n + 1) [] fun i hi =>
    Or.inl (by simpa using mem_supported.1 hWs hi)
  choose D p hD hp hDXi hDCondition using hRatioBound
  set fr : List (SearchProcedure2 × SearchProcedure2) :=
    List.ofFn fun d : Fin L => (encodePoly hL (D (κ d)), encodePoly hL (p (κ d))) with hfr
  have hLength2 : fr.length = L := List.length_ofFn
  have hFrameEq3 : ∀ d : Fin fr.length, fr[d] = (encodePoly hL (D (κ d)), encodePoly hL (p (κ d))) :=
    fun d => by simp [hfr]
  have hFst3 : ∀ d : Fin fr.length, toPolynomial4 fr[d].1 = D (κ d) := fun d => by
    rw [hFrameEq3, poly_val_encode_poly]
  have hSnd3 : ∀ d : Fin fr.length, toPolynomial4 fr[d].2 = p (κ d) := fun d => by
    rw [hFrameEq3, poly_val_encode_poly]
  have hD' : ∀ d : Fin fr.length, toPolynomial4 fr[d].1 ∈ supported ℤ (Set.Iio (a + n)) := fun d => by
    rw [hFst3]; exact hD _
  have hp' : ∀ d : Fin fr.length, toPolynomial4 fr[d].2 ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    fun d => by rw [hSnd3]; exact hp _
  have hDerivAlg : ∀ d : Fin fr.length, aeval ζ (toPolynomial4 fr[d].1) ≠ 0 := fun d => by
    rw [hFst3, hEvalEq39 _ (hD _)]; exact hDXi _
  have hRelation28 : ∀ d : Fin fr.length,
      aeval ζ (toPolynomial4 fr[d].1) * ζ (a + n + 1 + d) = aeval ζ (toPolynomial4 fr[d].2) := fun d => by
    rw [hFst3, hSnd3, hEvalEq39 _ (hD _), hAgree _ (hp _), hShift18]
    exact hDCondition _
  have hAevalZero2 : aeval ζ (toPolynomial4 hEq7) = 0 := by rw [hCoeff4, hAgree _ hWs]; exact hWNeZero
  have hKerEq : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = 0 → toPolynomial4 hEq7 ∣ f :=
    fun f hf h0 => by rw [hCoeff4]; exact hKer f hf (by rw [← hAgree f hf]; exact h0)
  have hy : ∀ i : Fin a, ζ i = (fun i : Fin a => ξ i) i := fun i => hAgree5 i (by omega)
  have hRecover : ∀ j : Fin J, ∃ CC : ChartCertificate, CC.coneGenerators = (List.finRange (n + (C j).s)).map
        (fun k : Fin (n + (C j).s) => a + n + 1 + 2 * G * j + 2 * (k : ℕ)) ∧
      CC.bounded_coordinate_chart a (a + n) = true ∧ ∀ q ∈ CC.constraints,
        toPolynomial4 q ∈ supported ℤ (Set.Iio (a + n + 1 + 2 * G * j + 2 * (n + (C j).s))) ∧
          aeval ζ (toPolynomial4 q) = 0 := by
    intro j
    refine exists_valid_chart_cert hL a n (a + n + 1 + 2 * G * j) ζ _ hy (C j) (by omega) ?_ ?_ ?_
    · intro i
      rw [chart_var_slot_inr]
      have := (hsFamily j (finSumFinEquiv i)).1
      rwa [Equiv.symm_apply_apply] at this
    · intro i
      rw [chart_var_slot_inr]
      have := (hsFamily j (finSumFinEquiv i)).2
      rwa [Equiv.symm_apply_apply] at this
    · intro t
      rw [hAgree5 t (by omega)]
      exact hEntry7 j t
  choose CC hListDef hIndex7 hIndexedSupport using hRecover
  set MixedArithmeticBounds : List (List ℕ) := (List.ofFn CC).map fun C => C.coneGenerators.map (· + 1) with hL4
  have hLen3 : MixedArithmeticBounds.length = J := by simp [hL4]
  have hMemBounds : ∀ (i : ℕ) (hi : i < MixedArithmeticBounds.length), ∀ m ∈ MixedArithmeticBounds[i],
      ∃ k : Fin (n + (C ⟨i, hLen3 ▸ hi⟩).s), m = a + n + 1 + 2 * G * i + 2 * k + 1 := by
    intro i hi m hm
    simp only [hL4, List.getElem_map, List.getElem_ofFn, hListDef, List.map_map, List.mem_map,
      List.mem_finRange, true_and, Function.comp_apply] at hm
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k, rfl⟩
  have hEntrySpec3 : ∀ (i : ℕ) (hi : i < MixedArithmeticBounds.length), ∀ m ∈ MixedArithmeticBounds[i],
      a ≤ m ∧ m < a + n + 1 + fr.length ∧ ζ m ≠ 0 := by
    intro i hi m hm
    obtain ⟨k, rfl⟩ := hMemBounds i hi m hm
    have h1 := double_block_offset_le (G := G) (hLen3 ▸ hi) (hG ⟨i, hLen3 ▸ hi⟩)
    have h2 := k.2
    have h3 := (hsFamily ⟨i, hLen3 ▸ hi⟩ k).2
    refine ⟨by omega, by rw [hLength2]; omega, ?_⟩
    rw [h3]
    exact inv_ne_zero ((C _).ne _)
  have hValuationClosure : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < MixedArithmeticBounds.length), ∀ m ∈ MixedArithmeticBounds[i], (ζ m)⁻¹ ∈ O := by
    intro O hO
    have hOAux : ∀ c ∈ gen (fun i : Fin a => ξ i), c ∈ O := by
      have : (fun i : Fin a => ζ i) = fun i : Fin a => ξ i := funext hy
      rwa [this] at hO
    obtain ⟨hInvJNonneg, hj0⟩ := hA O hOAux
    have hC := (valuation_criterion hInvJNonneg).2 O hOAux hj0
    refine ⟨hInvJNonneg, by omega, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := hMemBounds hInvJNonneg (by omega) m hm
    rw [(hsFamily ⟨hInvJNonneg, by omega⟩ k).2, inv_inv]
    exact hC _
  have hZetaAux2 := exists_relation_for_sections hL a (a + n + 1 + fr.length) ζ MixedArithmeticBounds
      (by omega) hEntrySpec3 hValuationClosure
  obtain ⟨vanishing_on_generated_subgroup, hGenSpec7, hGenAux3, hGenBound2⟩ := exists_list_matching
    (fun (c : SearchProcedure2 × SearchProcedure2) (ch : List ℕ) =>
      c.1.isNonzeroBelow a && c.2.usesAllowedVariables a ch && c.2.all fun m => m.2.any (a ≤ ·))
    (fun c => toPolynomial4 (c.1.sub2 c.2) ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧
      aeval ζ (toPolynomial4 (c.1.sub2 c.2)) = 0) MixedArithmeticBounds.sections hZetaAux2
  have hQuerySpec2 : ∀ q ∈ FactorCertificate.constraints (hEq7, fr, List.ofFn CC, vanishing_on_generated_subgroup, []),
      toPolynomial4 q ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧ aeval ζ (toPolynomial4 q) = 0 := by
    intro q hq
    simp only [FactorCertificate.constraints, List.mem_append, List.mem_flatMap, List.mem_ofFn,
      List.mem_map] at hq
    rcases hq with ⟨hQueryMem, ⟨j, rfl⟩, hJZero⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨h1, h2⟩ := hIndexedSupport j q hJZero
      refine ⟨supported_mono (Set.Iio_subset_Iio ?_) h1, h2⟩
      have := double_block_offset_le (G := G) j.2 (hG j)
      rw [hLength2]
      omega
    · exact hGenBound2 c hc
  obtain ⟨cert2, hCertValid, hCertSpec⟩ := exists_list_zip_all_of_forall
    (fun (cert : SearchProcedure2 × List SearchProcedure2) q => cert.1.isNonzeroBelow (a + n) &&
      ((cert.1.mul q).sub2
        (SearchProcedure2.dotProduct2 cert.2 (FactorCertificate.equations (hEq7, fr, [], [], []) (a + n)))).isZero2)
    (FactorCertificate.constraints (hEq7, fr, List.ofFn CC, vanishing_on_generated_subgroup, [])) fun q hq => by
      obtain ⟨h1, h2⟩ := hQuerySpec2 q hq
      obtain ⟨cert, hc1, hcBound3⟩ := exists_ideal_membership_cert hL (a + n) ζ hEq7 fr hD' hp' hDerivAlg hAevalZero2 hRelation28 hKerEq
        q h1 h2
      exact ⟨cert, by simp [hc1, hcBound3]⟩
  refine ⟨(hEq7, fr, List.ofFn CC, vanishing_on_generated_subgroup, cert2), hCoeff4, ?_⟩
  simp only [FactorCertificate.check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨hExtend5, ?_⟩, ?_⟩, hGenSpec7⟩, hGenAux3⟩, hCertValid⟩, hCertSpec⟩
  · rw [List.all_eq_true]
    intro d hd
    obtain ⟨d, rfl⟩ := List.mem_ofFn.1 hd
    simp only [Bool.and_eq_true]
    refine ⟨?_, encode_poly_vars_check hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hp _) hi)⟩
    simp only [SearchProcedure2.isNonzeroBelow, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨encode_poly_vars_check hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hD _) hi), ?_⟩
    have : ¬ (encodePoly hL (D (κ d))).isZero2 = true := by
      rw [is_zero_iff_polynomial_eq_zero2 hL, poly_val_encode_poly]
      intro h0
      exact hDXi _ (by rw [h0, map_zero])
    simpa using this
  · rw [List.all_eq_true]
    intro C' hC'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC'
    exact hIndex7 j


end ArithmeticCore.V.SchemeSetting2
