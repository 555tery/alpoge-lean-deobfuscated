/- Reading edition
Constructs a weighted basis of derivation and scalar pairs from local monomial data and
proves that logarithmic pairs have local coordinates in this basis.
-/

import P.Hyperbolicity.A.AdaptedDerivationBasis

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section LocalRing

variable {Y : ImportedModel k K} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.chart2 b)}

private theorem mul_not_mem_prime2 {s t : Y.chart2 b} (hs : s ∉ q.asIdeal) (ht : t ∉ q.asIdeal) :
    s * t ∉ q.asIdeal := fun h => (q.isPrime.mem_or_mem h).elim hs ht

private theorem mul_mem_localRing2 {y w : K} (hy : y ∈ Y.localRing2 b q) (hw : w ∈ Y.localRing2 b q) :
    y * w ∈ Y.localRing2 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, hSmulMem13⟩ := hw
  refine ⟨s * t, mul_not_mem_prime2 hs ht, ?_⟩
  have e : ((s * t : Y.chart2 b) : K) * (y * w) = ((s : K) * y) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact mul_mem hsy hSmulMem13

private theorem add_mem_localRing2 {y w : K} (hy : y ∈ Y.localRing2 b q) (hw : w ∈ Y.localRing2 b q) :
    y + w ∈ Y.localRing2 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, hSmulMem13⟩ := hw
  refine ⟨s * t, mul_not_mem_prime2 hs ht, ?_⟩
  have e : ((s * t : Y.chart2 b) : K) * (y + w) =
      (t : K) * ((s : K) * y) + (s : K) * ((t : K) * w) := by
    rw [MulMemClass.coe_mul]; ring
  rw [e]
  exact add_mem (mul_mem t.2 hsy) (mul_mem s.2 hSmulMem13)

private theorem neg_mem_localRing2 {y : K} (hy : y ∈ Y.localRing2 b q) : -y ∈ Y.localRing2 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  exact ⟨s, hs, by rw [mul_neg]; exact neg_mem hsy⟩

variable (Y b q) in
private def localRingSubring : Subring K where
  carrier := Y.localRing2 b q
  mul_mem' := mul_mem_localRing2
  one_mem' := mem_localRing_of_mem_chart Y b q (one_mem _)
  add_mem' := add_mem_localRing2
  zero_mem' := mem_localRing_of_mem_chart Y b q (zero_mem _)
  neg_mem' := neg_mem_localRing2

private theorem mem_local_subring_iff {y : K} : y ∈ localRingSubring Y b q ↔ y ∈ Y.localRing2 b q := Iff.rfl

private theorem sub_mem_localRing {y w : K} (hy : y ∈ Y.localRing2 b q) (hw : w ∈ Y.localRing2 b q) :
    y - w ∈ Y.localRing2 b q := by
  rw [sub_eq_add_neg]; exact add_mem_localRing2 hy (neg_mem_localRing2 hw)

private theorem exists_common_local_denominator {ι : Type} [Finite ι] (y : ι → K)
    (hy : ∀ i, y i ∈ Y.localRing2 b q) :
    ∃ t : Y.chart2 b, t ∉ q.asIdeal ∧ ∀ i, (t : K) * y i ∈ Y.chart2 b := by
  classical
  have := Fintype.ofFinite ι
  choose s hs hsy using hy
  refine ⟨∏ i, s i, fun h => ?_, fun i => ?_⟩
  · exact (q.asIdeal.primeCompl.prod_mem fun i _ => hs i) h
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have e : (((∏ j ∈ Finset.univ.erase i, s j) * s i : Y.chart2 b) : K) * y i =
        ((∏ j ∈ Finset.univ.erase i, s j : Y.chart2 b) : K) * ((s i : K) * y i) := by
      rw [MulMemClass.coe_mul]; ring
    rw [e]
    exact mul_mem (Subtype.prop _) (hsy i)

private theorem derivation_preserves_localRing (E : Derivation k K K) (hE : ∀ y ∈ Y.chart2 b, E y ∈ Y.chart2 b)
    {y : K} (hy : y ∈ Y.localRing2 b q) : E y ∈ Y.localRing2 b q := by
  obtain ⟨s, hs, hsy⟩ := hy
  refine ⟨s * s, mul_not_mem_prime2 hs hs, ?_⟩
  have e : ((s * s : Y.chart2 b) : K) * E y =
      (s : K) * E ((s : K) * y) - E (s : K) * ((s : K) * y) := by
    rw [E.leibniz, smul_eq_mul, smul_eq_mul, MulMemClass.coe_mul]; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (hE _ hsy)) (mul_mem (hE _ s.2) hsy)

private theorem preserves_chart_of_ratios (E : Derivation k K K)
    (hE : ∀ i, E (Y.x i / Y.x b) ∈ Y.chart2 b) : ∀ y ∈ Y.chart2 b, E y ∈ Y.chart2 b := by
  intro y hy
  have hy' : y ∈ Algebra.adjoin k (Set.range fun i => Y.x i / Y.x b) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hE i
  | algebraMap r => rw [E.map_algebraMap]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | mul x w hx' hw' hx hw =>
    have hx'' : x ∈ Y.chart2 b := hx'
    have hw'' : w ∈ Y.chart2 b := hw'
    rw [E.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx'' hw) (mul_mem hw'' hx)

private theorem mem_log_pairs_iff {J : Submodule (Y.chart2 b) K} {w : TwistedDerivation k K} :
    w ∈ preservingFields Y b J ↔ (∀ y ∈ Y.chart2 b, w.1 y ∈ Y.chart2 b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.chart2 b := Iff.rfl

end LocalRing

private theorem derivation_prod_pow_log {ι : Type} (E : Derivation k K K) {z : ι → K} (hz : ∀ i, z i ≠ 0)
    (a : ι → ℕ) (S : Finset ι) :
    E (∏ i ∈ S, z i ^ a i) = (∑ i ∈ S, (a i : K) * (E (z i) / z i)) * ∏ i ∈ S, z i ^ a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, E.leibniz, ih, E.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    have hzj := hz j
    rcases Nat.eq_zero_or_pos (a j) with h | h
    · simp only [h, Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul, mul_zero, add_zero]
    · obtain ⟨r, hr⟩ : ∃ r, a j = r + 1 := ⟨a j - 1, by omega⟩
      simp only [hr, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

variable [CharZero k] {n s d : ℕ} {Y₀ Y : ImportedModel k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
  {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.chart2 b)} {z : Fin n → K}
  {a : Fin n → ℕ} {l : Fin s}

omit [CharZero k] in
private theorem weighted_derivation_monomial (hz : ∀ i, z i ≠ 0) (D : Derivation k K K) (m : Fin n)
    (hD : ∀ i, D (z i) = if i = m then 1 else 0) :
    baseOrOne z a m * D (∏ i, z i ^ a i) = (a m : K) * ∏ i, z i ^ a i := by
  rw [derivation_prod_pow_log D hz a, ← mul_assoc]
  congr 1
  simp only [hD, ite_div, one_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold baseOrOne
  split_ifs with h
  · field_simp [hz m]
  · have h0 : a m = 0 := by omega
    simp [h0]

omit [CharZero k] in
private theorem weight_mem_localRing (hloc : IsLocalParameterSystem Y₀ Y g d b₀ b q z a l) (m : Fin n) :
    baseOrOne z a m ∈ Y.localRing2 b q := by
  unfold baseOrOne
  split_ifs
  · exact (hloc.1 m).1
  · exact mem_localRing_of_mem_chart Y b q (one_mem _)

omit [CharZero k] in
private theorem local_generator_ne_zero (hloc : IsLocalParameterSystem Y₀ Y g d b₀ b q z a l) :
    chartFunction Y₀ g d b₀ l ≠ 0 :=
  div_ne_zero hloc.2.2.1 (pow_ne_zero _ (Y₀.x_ne b₀))

omit [CharZero k] in
private theorem local_monomial_ne_zero (hloc : IsLocalParameterSystem Y₀ Y g d b₀ b q z a l) :
    ∏ i, z i ^ a i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hloc.1 i).2.1

omit [CharZero k] in
private theorem weighted_deriv_generator_div_mem (hloc : IsLocalParameterSystem Y₀ Y g d b₀ b q z a l)
    (D : Derivation k K K) (m : Fin n) (hD : ∀ i, D (z i) = if i = m then 1 else 0)
    (hLocalStable : ∀ w ∈ Y.localRing2 b q, D w ∈ Y.localRing2 b q) (l' : Fin s) :
    baseOrOne z a m * D (chartFunction Y₀ g d b₀ l') / chartFunction Y₀ g d b₀ l ∈ Y.localRing2 b q := by
  have hGenNeZero := local_generator_ne_zero hloc
  have hπ := local_monomial_ne_zero hloc
  have hLocal := weighted_derivation_monomial (a := a) (fun i => (hloc.1 i).2.1) D m hD
  obtain ⟨u, hu, hfu⟩ : ∃ u ∈ Y.localRing2 b q, chartFunction Y₀ g d b₀ l' = u * ∏ i, z i ^ a i :=
    ⟨_, hloc.2.2.2.2 l', (div_mul_cancel₀ _ hπ).symm⟩
  obtain ⟨w, hw, hPiVal⟩ : ∃ w ∈ Y.localRing2 b q, ∏ i, z i ^ a i = w * chartFunction Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ hGenNeZero).symm⟩
  have e : baseOrOne z a m * D (chartFunction Y₀ g d b₀ l') / chartFunction Y₀ g d b₀ l =
      ((a m : K) * u + baseOrOne z a m * D u) * w := by
    rw [hfu, D.leibniz, smul_eq_mul, smul_eq_mul]
    have e2 : baseOrOne z a m * (u * D (∏ i, z i ^ a i) + (∏ i, z i ^ a i) * D u) =
        u * (baseOrOne z a m * D (∏ i, z i ^ a i)) +
          (∏ i, z i ^ a i) * (baseOrOne z a m * D u) := by
      ring
    rw [e2, hLocal, hPiVal]
    field_simp
  rw [e]
  refine mul_mem_localRing2 (add_mem_localRing2 (mul_mem_localRing2 ?_ hu) (mul_mem_localRing2 (weight_mem_localRing hloc m)
    (hLocalStable u hu))) hw
  exact mem_localRing_of_mem_chart Y b q (natCast_mem _ _)

omit [CharZero k] in
private theorem div_monomial_mem_localRing (hloc : IsLocalParameterSystem Y₀ Y g d b₀ b q z a l) {h : K}
    (hh : h ∈ chartFunctionSpan Y₀ Y g d b₀ b) : h / ∏ i, z i ^ a i ∈ Y.localRing2 b q := by
  have hh' : h ∈ Submodule.span (Y.chart2 b) (Set.range (chartFunction Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hloc.2.2.2.2 l'
  | zero => rw [zero_div]; exact mem_localRing_of_mem_chart Y b q (zero_mem _)
  | add x w _ _ hx hw => rw [add_div]; exact add_mem_localRing2 hx hw
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact mul_mem_localRing2 (mem_localRing_of_mem_chart Y b q r.2) hx

omit [CharZero k] in
private theorem preserves_span_of_generators (E : Derivation k K K) (hE : ∀ y ∈ Y.chart2 b, E y ∈ Y.chart2 b)
    (hgen : ∀ l', E (chartFunction Y₀ g d b₀ l') ∈ chartFunctionSpan Y₀ Y g d b₀ b) :
    ∀ h ∈ chartFunctionSpan Y₀ Y g d b₀ b, E h ∈ chartFunctionSpan Y₀ Y g d b₀ b := by
  intro h hh
  have hh' : h ∈ Submodule.span (Y.chart2 b) (Set.range (chartFunction Y₀ g d b₀)) := hh
  clear hh
  induction hh' using Submodule.span_induction with
  | mem x hx => obtain ⟨l', rfl⟩ := hx; exact hgen l'
  | zero => rw [map_zero]; exact zero_mem _
  | add x w _ _ hx hw => rw [map_add]; exact add_mem hx hw
  | smul r x hx' hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, E.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
    have hx'' : x ∈ chartFunctionSpan Y₀ Y g d b₀ b := hx'
    exact add_mem ((chartFunctionSpan Y₀ Y g d b₀ b).smul_mem r hx)
      ((chartFunctionSpan Y₀ Y g d b₀ b).smul_mem ⟨E r, hE r r.2⟩ hx'')

private theorem log_deriv_parameter_mem_localRing (hloc : IsLocalParameterSystem Y₀ Y g d b₀ b q z a l) (E : Derivation k K K)
    (hChartClosed : ∀ y ∈ Y.chart2 b, E y ∈ Y.chart2 b)
    (hStable15 : ∀ h ∈ chartFunctionSpan Y₀ Y g d b₀ b, E h ∈ chartFunctionSpan Y₀ Y g d b₀ b) (m : Fin n)
    (ham : 0 < a m) : E (z m) / z m ∈ Y.localRing2 b q := by
  classical
  have hz : ∀ i, z i ≠ 0 := fun i => (hloc.1 i).2.1
  have hzLocal : ∀ i, z i ∈ Y.localRing2 b q := fun i => (hloc.1 i).1
  have hEndoLocal : ∀ y ∈ Y.localRing2 b q, E y ∈ Y.localRing2 b q := fun y hy => derivation_preserves_localRing E hChartClosed hy
  have hGenNeZero := local_generator_ne_zero hloc
  have hπ := local_monomial_ne_zero hloc
  obtain ⟨w, hw, hPiVal⟩ : ∃ w ∈ Y.localRing2 b q, ∏ i, z i ^ a i = w * chartFunction Y₀ g d b₀ l :=
    ⟨_, hloc.2.2.2.1, (div_mul_cancel₀ _ hGenNeZero).symm⟩
  have hfl : chartFunction Y₀ g d b₀ l ∈ chartFunctionSpan Y₀ Y g d b₀ b := Submodule.subset_span ⟨l, rfl⟩
  have h1 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i ∈ Y.localRing2 b q := by
    have e : E (∏ i, z i ^ a i) = E w * chartFunction Y₀ g d b₀ l + w * E (chartFunction Y₀ g d b₀ l) := by
      rw [hPiVal, E.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have e2 : E (∏ i, z i ^ a i) / ∏ i, z i ^ a i = E w * (chartFunction Y₀ g d b₀ l / ∏ i, z i ^ a i) +
        w * (E (chartFunction Y₀ g d b₀ l) / ∏ i, z i ^ a i) := by
      rw [e]; ring
    rw [e2]
    exact add_mem_localRing2 (mul_mem_localRing2 (hEndoLocal w hw) (hloc.2.2.2.2 l))
      (mul_mem_localRing2 hw (div_monomial_mem_localRing hloc (hStable15 _ hfl)))
  rw [derivation_prod_pow_log E hz a Finset.univ, mul_div_assoc, div_self hπ, mul_one] at h1
  have hProdLocal : ∏ j ∈ Finset.univ.erase m, z j ∈ Y.localRing2 b q :=
    mem_local_subring_iff.mp (prod_mem fun j _ => mem_local_subring_iff.mpr (hzLocal j))
  have h2 := mul_mem_localRing2 h1 hProdLocal
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), add_mul, Finset.sum_mul] at h2
  have h3 : ∑ i ∈ Finset.univ.erase m, (a i : K) * (E (z i) / z i) *
      ∏ j ∈ Finset.univ.erase m, z j ∈ Y.localRing2 b q := by
    refine mem_local_subring_iff.mp (sum_mem fun i hi => mem_local_subring_iff.mpr ?_)
    have e : (a i : K) * (E (z i) / z i) * ∏ j ∈ Finset.univ.erase m, z j =
        (a i : K) * E (z i) * ∏ j ∈ (Finset.univ.erase m).erase i, z j := by
      rw [← Finset.mul_prod_erase _ _ hi]
      field_simp [hz i]
    rw [e]
    refine mul_mem_localRing2 (mul_mem_localRing2 (mem_localRing_of_mem_chart Y b q (natCast_mem _ _))
      (hEndoLocal _ (hzLocal i))) ?_
    exact mem_local_subring_iff.mp (prod_mem fun j _ => mem_local_subring_iff.mpr (hzLocal j))
  have h4 : (a m : K) * E (z m) * (∏ j ∈ Finset.univ.erase m, z j) / z m ∈ Y.localRing2 b q := by
    have := sub_mem_localRing h2 h3
    convert this using 1
    field_simp [hz m]
    ring
  have h5 := (hloc.1 m).2.2 _ (mul_mem_localRing2 (mem_localRing_of_mem_chart Y b q (natCast_mem _ _))
    (hEndoLocal _ (hzLocal m))) h4
  have ha0 : (a m : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr ham.ne')
  have hinv : ((a m : K))⁻¹ ∈ Y.localRing2 b q := by
    refine mem_localRing_of_mem_chart Y b q ?_
    rw [← map_natCast (algebraMap k K), ← map_inv₀]
    exact Subalgebra.algebraMap_mem _ _
  have := mul_mem_localRing2 hinv h5
  convert this using 1
  field_simp

theorem exists_local_log_basis (hK : HasTrdeg2 k K n) (hloc : IsLocalParameterSystem Y₀ Y g d b₀ b q z a l) :
    ∃ (D : Fin n → Derivation k K K) (v : Module.Basis (Fin (n + 1)) K (TwistedDerivation k K)),
      (∀ m i, D m (z i) = if i = m then 1 else 0) ∧
      (∀ m, ∀ w ∈ Y.localRing2 b q, D m w ∈ Y.localRing2 b q) ∧
      ⇑v = adaptedFrame (baseOrOne z a) D (Y.x b) ∧
      (∀ (E : Derivation k K K) (c : K), v.repr (E, c) 0 = c + E (Y.x b) / Y.x b ∧
        ∀ m : Fin n, v.repr (E, c) m.succ = E (z m) / baseOrOne z a m) ∧
      (∀ m, ∃ t : Y.chart2 b, t ∉ q.asIdeal ∧
        (t : K) • v m ∈ preservingFields Y b (chartFunctionSpan Y₀ Y g d b₀ b)) ∧
      ∀ w ∈ preservingFields Y b (chartFunctionSpan Y₀ Y g d b₀ b), ∀ m, v.repr w m ∈ Y.localRing2 b q := by
  classical
  obtain ⟨D, hD, hLocalStable, hsum⟩ := exists_dual_derivations3 hK hloc
  have hζ : ∀ m, baseOrOne z a m ≠ 0 := fun m => by
    unfold baseOrOne
    split_ifs
    exacts [(hloc.1 m).2.1, one_ne_zero]
  obtain ⟨v, hvSpec, hvProp⟩ := exists_adapted_basis2 hζ hD hsum
  refine ⟨D, v, hD, hLocalStable, hvSpec, hvProp, fun m => ?_, fun w hw m => ?_⟩
  · refine Fin.cases ?_ (fun m => ?_) m
    · refine ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
      rw [hvSpec, adaptedFrame, Fin.cons_zero, OneMemClass.coe_one, one_smul]
      refine mem_log_pairs_iff.mpr ⟨fun _ _ => zero_mem _, fun _ _ => zero_mem _, ?_⟩
      simp only [Derivation.zero_apply, zero_div, add_zero]
      exact one_mem _
    · obtain ⟨t₁, ht₁, h₁⟩ := exists_common_local_denominator (q := q)
        (fun i : Fin (Y.M + 1) => baseOrOne z a m * D m (Y.x i / Y.x b))
        (fun i => mul_mem_localRing2 (weight_mem_localRing hloc m)
          (hLocalStable m _ (mem_localRing_of_mem_chart Y b q (coord_ratio_mem_chart2 Y b i))))
      obtain ⟨t₂, ht₂, h₂⟩ := exists_common_local_denominator (q := q)
        (fun l' : Fin s => baseOrOne z a m * D m (chartFunction Y₀ g d b₀ l') / chartFunction Y₀ g d b₀ l)
        (weighted_deriv_generator_div_mem hloc (D m) m (hD m) (hLocalStable m))
      refine ⟨t₁ * t₂, mul_not_mem_prime2 ht₁ ht₂, ?_⟩
      have hE : ∀ y ∈ Y.chart2 b,
          (((t₁ * t₂ : Y.chart2 b) : K) • baseOrOne z a m • D m) y ∈ Y.chart2 b := by
        refine preserves_chart_of_ratios _ fun i => ?_
        have e : (((t₁ * t₂ : Y.chart2 b) : K) • baseOrOne z a m • D m) (Y.x i / Y.x b) =
            (t₂ : K) * ((t₁ : K) * (baseOrOne z a m * D m (Y.x i / Y.x b))) := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]; ring
        rw [e]
        exact mul_mem t₂.2 (h₁ i)
      have hGenNeZero := local_generator_ne_zero hloc
      rw [hvSpec, adaptedFrame, Fin.cons_succ, Prod.smul_mk]
      refine mem_log_pairs_iff.mpr ⟨hE, preserves_span_of_generators _ hE fun l' => ?_, ?_⟩
      · have e : (((t₁ * t₂ : Y.chart2 b) : K) • baseOrOne z a m • D m) (chartFunction Y₀ g d b₀ l') =
            ((t₁ : K) * ((t₂ : K) * (baseOrOne z a m * D m (chartFunction Y₀ g d b₀ l') /
              chartFunction Y₀ g d b₀ l))) * chartFunction Y₀ g d b₀ l := by
          simp only [Derivation.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
          field_simp
        rw [e]
        exact (chartFunctionSpan Y₀ Y g d b₀ b).smul_mem ⟨_, mul_mem t₁.2 (h₂ l')⟩
          (Submodule.subset_span ⟨l, rfl⟩)
      · have e : ((t₁ * t₂ : Y.chart2 b) : K) • -(baseOrOne z a m * D m (Y.x b) / Y.x b) +
            (((t₁ * t₂ : Y.chart2 b) : K) • baseOrOne z a m • D m) (Y.x b) / Y.x b = 0 := by
          simp only [Derivation.smul_apply, smul_eq_mul]; ring
        rw [e]
        exact zero_mem _
  · obtain ⟨E, c⟩ := w
    obtain ⟨hChartClosed, hStable15, hRest⟩ := mem_log_pairs_iff.mp hw
    refine Fin.cases ?_ (fun m => ?_) m
    · rw [(hvProp E c).1]
      exact mem_localRing_of_mem_chart Y b q hRest
    · rw [(hvProp E c).2 m]
      unfold baseOrOne
      split_ifs with ham
      · exact log_deriv_parameter_mem_localRing hloc E hChartClosed hStable15 m ham
      · rw [div_one]
        exact derivation_preserves_localRing E hChartClosed (hloc.1 m).1

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
