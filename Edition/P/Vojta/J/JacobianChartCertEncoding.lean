/- Reading edition
Encodes a Jacobian chart and its inverse-Jacobian adjugate data into a list-based
polynomial certificate using even variable slots, proving syntactic validity, support
bounds, and vanishing of all certificate equations at the target point.
-/

module

public import P.Vojta.I.IdealAndValuationCoverCerts

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2.CertificateExistence

open MvPolynomial Encodable ArithmeticCore.V.Vojta

section Auxiliary27

lemma aeval_eq_of_eq_on_supported {K : Type} [CommRing K] {s : Set ℕ} (ξ ζ : ℕ → K)
    (h : ∀ t ∈ s, ξ t = ζ t) (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ s) :
    aeval ξ f = aeval ζ f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    simp [h t ht]
  | algebraMap z => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

def chartVarSlot (a n s b : ℕ) : Fin a ⊕ Fin n ⊕ Fin s → ℕ :=
  Sum.elim (fun i => (i : ℕ)) (Sum.elim (fun u => b + 2 * (u : ℕ)) fun v => b + 2 * (n + (v : ℕ)))

lemma chart_var_slot_injective (a n s b : ℕ) (hb : a ≤ b) :
    Function.Injective (chartVarSlot a n s b) := by
  intro i j hij
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [chartVarSlot, Sum.elim_inl, Sum.elim_inr] at hij
  · exact congrArg Sum.inl (Fin.ext hij)
  · have := i.2; omega
  · have := i.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · have := i.2; omega
  · have := j.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

lemma aeval_jacobian_mul_adjugate {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (C : JacobianChart y n) (r c : Fin C.s) :
    aeval (Sum.elim y C.x) (∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ r) *
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c)) =
      if r = c then 1 else 0 := by
  set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
  set φ := (aeval (Sum.elim y C.x) : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ →ₐ[ℤ] K)
  have hunit : φ C.inv * (φ.mapMatrix M).det = 1 := by
    have := C.unit
    rw [map_mul, AlgHom.map_det] at this
    exact this
  have key : (φ.mapMatrix M) * (φ.mapMatrix M).adjugate = (φ.mapMatrix M).det • 1 :=
    Matrix.mul_adjugate _
  have h := congrFun (congrFun key r) c
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  rw [map_sum]
  simp only [map_mul]
  have hadj : ∀ l, φ (M.adjugate l c) = (φ.mapMatrix M).adjugate l c := fun l => by
    have := congrFun (congrFun (RingHom.map_adjugate φ.toRingHom M) l) c
    simpa using this
  simp only [hadj]
  calc ∑ l, φ (pderiv (Sum.inr (Sum.inr l)) (C.ρ r)) * (φ C.inv * (φ.mapMatrix M).adjugate l c)
      = φ C.inv * ∑ l, (φ.mapMatrix M) r l * (φ.mapMatrix M).adjugate l c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply]
        ring
    _ = if r = c then 1 else 0 := by
        rw [h, ← mul_assoc, hunit, one_mul]

def encodePoly (hL : SignedPolynomialCorrectness) (f : MvPolynomial ℕ ℤ) : SearchProcedure2 :=
    (exists_representation_with_support hL f).choose

lemma poly_val_encode_poly (hL : SignedPolynomialCorrectness) (f : MvPolynomial ℕ ℤ) :
    toPolynomial4 (encodePoly hL f) = f :=
  (exists_representation_with_support hL f).choose_spec.1

def encodeChartCert (hL : SignedPolynomialCorrectness) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K} (b : ℕ)
    (C : JacobianChart y n) (degree_blockSum_ge : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) ×
      (Fin n ⊕ Fin C.s)) : ChartCertificate :=
  (List.ofFn (fun u : Fin n => b + 2 * (u : ℕ)),
    List.ofFn (fun v : Fin C.s => b + 2 * (n + (v : ℕ))),
    List.ofFn (fun r => encodePoly hL (rename (chartVarSlot a n C.s b) (C.ρ r))),
    List.ofFn (fun c => List.ofFn fun l => encodePoly hL (rename (chartVarSlot a n C.s b)
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c))),
    List.ofFn (fun t => (chartVarSlot a n C.s b (Sum.inr (degree_blockSum_ge t).1),
      chartVarSlot a n C.s b (Sum.inr (degree_blockSum_ge t).2.1), chartVarSlot a n C.s b (Sum.inr (degree_blockSum_ge t).2.2))))

lemma encode_chart_cert_slots (hL : SignedPolynomialCorrectness) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (C : JacobianChart y n) (degree_blockSum_ge) :
    (encodeChartCert hL b C degree_blockSum_ge).coneGenerators =
      (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
  rw [← List.ofFn_eq_map, List.ofFn_add]
  simp [encodeChartCert, ChartCertificate.coneGenerators]

lemma encode_poly_vars_check (hL : SignedPolynomialCorrectness) (f : MvPolynomial ℕ ℤ) (B : ℕ) (L : List ℕ)
    (hf : ∀ i ∈ f.vars, i < B ∨ i ∈ L) : (encodePoly hL f).usesAllowedVariables B L = true := by
  classical
  have hm := (exists_representation_with_support hL f).choose_spec.2
  simp only [SearchProcedure2.usesAllowedVariables, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  intro m hOneLe3 i hi
  refine hf i ((mem_vars_iff_mem_support i).2 ⟨_, hm m hOneLe3, ?_⟩)
  simpa [Multiset.toFinsupp_support] using hi

lemma chart_var_slot_lt_or_mem (a n s b : ℕ) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    chartVarSlot a n s b v < a ∨ chartVarSlot a n s b v ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  rcases v with i | u | v
  · exact Or.inl i.2
  · exact Or.inr (List.mem_map.2 ⟨Fin.castAdd s u, List.mem_finRange _, by simp [chartVarSlot]⟩)
  · exact Or.inr (List.mem_map.2 ⟨Fin.natAdd n v, List.mem_finRange _, by simp [chartVarSlot]⟩)

lemma rename_chart_var_slot_vars (a n s b : ℕ) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    ∀ i ∈ (rename (chartVarSlot a n s b) f).vars, i < a ∨ i ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact chart_var_slot_lt_or_mem a n s b v

lemma encode_chart_cert_valid (hL : SignedPolynomialCorrectness) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (hb : a + n < b) (C : JacobianChart y n) (degree_blockSum_ge) :
    (encodeChartCert hL b C degree_blockSum_ge).bounded_coordinate_chart a (a + n) = true := by
  classical
  have hG := encode_chart_cert_slots hL b C degree_blockSum_ge
  have hnd : ((List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ))).Nodup :=
    (List.nodup_finRange _).map fun k l h => Fin.ext (by simp at h; omega)
  simp only [ChartCertificate.bounded_coordinate_chart, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hG,
    decide_eq_true_eq, List.contains_iff_mem]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [encodeChartCert]; omega
  · simp [encodeChartCert]
  · simp [encodeChartCert]
  · simp [encodeChartCert]
  · intro i hi
    refine ⟨?_, List.count_eq_one_of_mem hnd hi⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    omega
  · intro p hp
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact encode_poly_vars_check hL _ a _ fun i hi => by
      rw [hG]; exact rename_chart_var_slot_vars a n C.s b _ i hi
  · intro col hcol p hp
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hcol
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact encode_poly_vars_check hL _ a _ fun i hi => by
      rw [hG]; exact rename_chart_var_slot_vars a n C.s b _ i hi
  · intro t ht
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ht
    have h : ∀ v : Fin n ⊕ Fin C.s, chartVarSlot a n C.s b (Sum.inr v) ∈
        (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
      intro v
      rcases chart_var_slot_lt_or_mem a n C.s b (Sum.inr v) with h | h
      · rcases v with u | v <;> simp [chartVarSlot] at h <;> omega
      · exact h
    exact ⟨⟨h _, h _⟩, h _⟩

lemma chart_var_slot_inr (a n s b : ℕ) (v : Fin n ⊕ Fin s) :
    chartVarSlot a n s b (Sum.inr v) = b + 2 * (finSumFinEquiv v : ℕ) := by
  rcases v with u | v <;> simp [chartVarSlot]

lemma chart_var_slot_lt (a n s b : ℕ) (hb : a ≤ b) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    chartVarSlot a n s b v < b + 2 * (n + s) := by
  rcases v with i | u | v
  · have := i.2; simp only [chartVarSlot, Sum.elim_inl]; omega
  · have := u.2; simp only [chartVarSlot, Sum.elim_inr, Sum.elim_inl]; omega
  · have := v.2; simp only [chartVarSlot, Sum.elim_inr]; omega

lemma rename_chart_var_slot_supported (a n s b : ℕ) (hb : a ≤ b)
    (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    rename (chartVarSlot a n s b) f ∈ supported ℤ (Set.Iio (b + 2 * (n + s))) := by
  rw [mem_supported]
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact chart_var_slot_lt a n s b hb v

lemma encode_chart_cert_equations_vanish (hL : SignedPolynomialCorrectness) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : JacobianChart y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (chartVarSlot a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (chartVarSlot a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (degree_blockSum_ge : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s))
    (hTriangle : ∀ t, C.x (degree_blockSum_ge t).2.1 * ζ t = C.x (degree_blockSum_ge t).1 - C.x (degree_blockSum_ge t).2.2) :
    ∀ q ∈ (encodeChartCert hL b C degree_blockSum_ge).constraints,
      toPolynomial4 q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (toPolynomial4 q) = 0 := by
  classical
  have hab : a ≤ b := by omega
  have hι : ζ ∘ chartVarSlot a n C.s b = Sum.elim y C.x := by
    funext v
    rcases v with i | v
    · exact hy i
    · exact hgen v
  have hRename : ∀ f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      aeval ζ (rename (chartVarSlot a n C.s b) f) = aeval (Sum.elim y C.x) f := fun f => by
    rw [aeval_rename, hι]
  intro q hq
  simp only [ChartCertificate.constraints, List.mem_append, List.mem_map, List.mem_flatMap] at hq
  rcases hq with ((⟨i, hi, rfl⟩ | hq) | ⟨⟨r, relIndex_ne_zero3⟩, hr, ⟨⟨c, ci⟩, hc, rfl⟩⟩) | ⟨⟨t, invLambdaPow⟩, ht, rfl⟩
  · rw [encode_chart_cert_slots] at hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    set v := finSumFinEquiv.symm k
    have hk : (k : ℕ) = (finSumFinEquiv v : ℕ) := by simp [v]
    have h1 := hgen v
    have h2 := hinv v
    rw [chart_var_slot_inr, ← hk] at h1 h2
    have hq : toPolynomial4 [(false, [b + 2 * (k : ℕ), b + 2 * (k : ℕ) + 1]), (true, [])] =
        X (b + 2 * (k : ℕ)) * X (b + 2 * (k : ℕ) + 1) - 1 := by
      simp [SearchProcedure2.val, sub_eq_add_neg]
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (X_mem_supported.2 ?_)
      (X_mem_supported.2 ?_)) (Subalgebra.one_mem _), ?_⟩
    · have := k.2; simp only [Set.mem_Iio]; omega
    · have := k.2; simp only [Set.mem_Iio]; omega
    · simp only [map_sub, map_mul, aeval_X, map_one, h1, h2]
      rw [mul_inv_cancel₀ (C.ne v), sub_self]
  · simp only [encodeChartCert, List.mem_ofFn] at hq
    obtain ⟨r, rfl⟩ := hq
    rw [poly_val_encode_poly]
    exact ⟨rename_chart_var_slot_supported a n C.s b hab _, by rw [hRename]; exact C.root r⟩
  · obtain ⟨-, hri, hrx⟩ := List.mem_zipIdx hr
    obtain ⟨-, hci, hcx⟩ := List.mem_zipIdx hc
    simp only [encodeChartCert, List.length_ofFn, zero_add] at hri hci
    simp only [encodeChartCert, Nat.sub_zero, List.getElem_ofFn] at hrx hcx
    set R : Fin C.s := ⟨relIndex_ne_zero3, hri⟩
    set GateVarIndex : Fin C.s := ⟨ci, hci⟩
    set ι := chartVarSlot a n C.s b
    set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
    set S : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ :=
      ∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ R) * (C.inv * M.adjugate l GateVarIndex)
    have hδ : toPolynomial4 (if relIndex_ne_zero3 = ci then [(false, [])] else []) = if R = GateVarIndex then 1 else 0 := by
      by_cases h : relIndex_ne_zero3 = ci
      · have : R = GateVarIndex := Fin.ext h
        simp [h, this, SearchProcedure2.val]
      · have : R ≠ GateVarIndex := fun e => h (congrArg Fin.val e)
        simp [h, this, SearchProcedure2.val]
    have hq : toPolynomial4 ((SearchProcedure2.dotProduct2 ((encodeChartCert hL b C degree_blockSum_ge).2.1.map fun l =>
        r.partialDerivative l) c).sub2
        (if relIndex_ne_zero3 = ci then [(false, [])] else [])) = rename ι S - if R = GateVarIndex then 1 else 0 := by
      rw [to_polynomial_sub hL, hδ, hrx, hcx]
      simp only [encodeChartCert, List.map_ofFn]
      rw [poly_val_dot_product_of_fn hL]
      simp only [S, map_sum, map_mul]
      refine congrArg (· - _) (Finset.sum_congr rfl fun l _ => ?_)
      simp only [Function.comp_apply, poly_val_pderiv hL, poly_val_encode_poly]
      rw [← pderiv_rename (chart_var_slot_injective a n C.s b hab)]
      rfl
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (rename_chart_var_slot_supported a n C.s b hab S) ?_, ?_⟩
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · rw [map_sub, hRename, aeval_jacobian_mul_adjugate C R GateVarIndex]
      split_ifs <;> simp
  · obtain ⟨-, hti, hx⟩ := List.mem_zipIdx ht
    simp only [encodeChartCert, List.length_ofFn, zero_add] at hti
    simp only [encodeChartCert, Nat.sub_zero, List.getElem_ofFn] at hx
    rw [hx]
    dsimp only
    set T : Fin (a + n + 1) := ⟨invLambdaPow, hti⟩
    set ι := chartVarSlot a n C.s b
    have hq : toPolynomial4 [(false, [ι (Sum.inr (degree_blockSum_ge T).2.1), invLambdaPow]), (true,
        [ι (Sum.inr (degree_blockSum_ge T).1)]),
        (false, [ι (Sum.inr (degree_blockSum_ge T).2.2)])] = X (ι (Sum.inr (degree_blockSum_ge T).2.1)) * X invLambdaPow -
          X (ι (Sum.inr (degree_blockSum_ge T).1)) + X (ι (Sum.inr (degree_blockSum_ge T).2.2)) := by
      simp [SearchProcedure2.val]
      ring
    rw [hq]
    have hlt : ∀ v, ι v ∈ Set.Iio (b + 2 * (n + C.s)) := fun v => chart_var_slot_lt a n C.s b hab v
    refine ⟨Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _
      (X_mem_supported.2 (hlt _)) (X_mem_supported.2 ?_)) (X_mem_supported.2 (hlt _)))
      (X_mem_supported.2 (hlt _)), ?_⟩
    · simp only [Set.mem_Iio]; omega
    · have h := hTriangle T
      simp only [map_add, map_sub, map_mul, aeval_X, hgen, ι]
      have : ζ invLambdaPow = ζ (T : ℕ) := rfl
      rw [this, h]
      ring

lemma exists_valid_chart_cert (hL : SignedPolynomialCorrectness) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : JacobianChart y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (chartVarSlot a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (chartVarSlot a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (hTriangle : ∀ t : Fin (a + n + 1), ∃ i j k, C.x j * ζ t = C.x i - C.x k) :
    ∃ CC : ChartCertificate,
      CC.coneGenerators = (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) ∧
      CC.bounded_coordinate_chart a (a + n) = true ∧ ∀ q ∈ CC.constraints,
        toPolynomial4 q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (toPolynomial4 q) = 0 := by
  choose i j k hIndicesSpec using hTriangle
  refine ⟨encodeChartCert hL b C fun t => (i t, j t, k t), encode_chart_cert_slots hL b C _,
    encode_chart_cert_valid hL b hb C _, encode_chart_cert_equations_vanish hL a n b ζ y hy C hb hgen hinv _ hIndicesSpec⟩

end Auxiliary27

end ArithmeticCore.V.SchemeSetting2.CertificateExistence
