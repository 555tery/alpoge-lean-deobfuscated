/- Reading edition
Shows sections form subspaces closed under monomial multiplication, bounds intersections
of subspaces by dimension counting, and combines these to derive special linear
containment from growth and few-sections hypotheses.
-/

import P.Arithmetic.H.HeightReductionStatements

noncomputable section

namespace ArithmeticCore.Brody2

open MvPolynomial NumberField Module Height V V.Vojta HeightTransfer2 Hyperbolic2 MilnorWood2.Cone MilnorWood2.CombinedExplicitBoundsForm

namespace SpecialLinearFromGrowth

variable {M r : ℕ} (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ)

theorem zero_is_section_of_exists (hF : ∃ m k f, X.CoordinateDomination B m k f) (m k : ℕ) : X.CoordinateDomination B m k 0 := by
  obtain ⟨m₀, k₀, f₀, h₀⟩ := hF
  intro O b hO hb hi
  obtain ⟨u, hu, -, hunit⟩ := h₀ O b hO hb hi
  exact ⟨u, hu, by simp, hunit⟩

theorem add {m k : ℕ} {f g : X.K} (hf : X.CoordinateDomination B m k f) (hg : X.CoordinateDomination B m k g) :
    X.CoordinateDomination B m k (f + g) := by
  intro O b hO hb hi
  obtain ⟨u, hu, hfu, hunit⟩ := hf O b hO hb hi
  obtain ⟨w, hw, hMain, hWSpec12⟩ := hg O b hO hb hi
  have hxb : X.x b ^ k ≠ 0 := pow_ne_zero _ hb
  rcases O.mem_or_inv_mem (X.determinantValue u / X.determinantValue w) with h | h
  · refine ⟨w, hw, ?_, hWSpec12⟩
    have e : f / (X.x b ^ k * X.determinantValue w ^ m) =
        f / (X.x b ^ k * X.determinantValue u ^ m) * (X.determinantValue u / X.determinantValue w) ^ m := by
      rw [div_pow]; field_simp
    rw [add_div, e]
    exact O.add_mem _ _ (O.mul_mem _ _ hfu (pow_mem h m)) hMain
  · refine ⟨u, hu, ?_, hunit⟩
    have e : g / (X.x b ^ k * X.determinantValue u ^ m) =
        g / (X.x b ^ k * X.determinantValue w ^ m) * (X.determinantValue u / X.determinantValue w)⁻¹ ^ m := by
      rw [inv_div, div_pow]; field_simp
    rw [add_div, e]
    exact O.add_mem _ _ hfu (O.mul_mem _ _ hMain (pow_mem h m))

theorem smul {m k : ℕ} {f : X.K} (c : ℚ) (hf : X.CoordinateDomination B m k f) :
    X.CoordinateDomination B m k (c • f) := by
  intro O b hO hb hi
  obtain ⟨u, hu, hfu, hunit⟩ := hf O b hO hb hi
  refine ⟨u, hu, ?_, hunit⟩
  rw [Algebra.smul_def, mul_div_assoc]
  exact O.mul_mem _ _ (hO.1 c) hfu

theorem inv_coord_mem_of_ratios_mem {O : ValuationSubring X.K} {b : Fin (M + 1)} (hi : ∀ i, X.x i / X.x b ∈ O) :
    (X.x b)⁻¹ ∈ O := by
  simpa [X.one] using hi 0

theorem mono {m k k' : ℕ} {f : X.K} (hk : k ≤ k') (hf : X.CoordinateDomination B m k f) :
    X.CoordinateDomination B m k' f := by
  intro O b hO hb hi
  obtain ⟨u, hu, hfu, hunit⟩ := hf O b hO hb hi
  refine ⟨u, hu, ?_, hunit⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hk
  have eq : f / (X.x b ^ (k + e) * X.determinantValue u ^ m) =
      f / (X.x b ^ k * X.determinantValue u ^ m) * (X.x b)⁻¹ ^ e := by
    rw [pow_add, inv_pow]; field_simp
  rw [eq]
  exact O.mul_mem _ _ hfu (pow_mem (inv_coord_mem_of_ratios_mem X hi) e)

theorem isSection_mul_pow {m k : ℕ} {f : X.K} (c : Fin (M + 1)) (j : ℕ) (hf : X.CoordinateDomination B m k f) :
    X.CoordinateDomination B m (k + j) (X.x c ^ j * f) := by
  intro O b hO hb hi
  obtain ⟨u, hu, hfu, hunit⟩ := hf O b hO hb hi
  refine ⟨u, hu, ?_, hunit⟩
  have eq : X.x c ^ j * f / (X.x b ^ (k + j) * X.determinantValue u ^ m) =
      (X.x c / X.x b) ^ j * (f / (X.x b ^ k * X.determinantValue u ^ m)) := by
    rw [pow_add, div_pow]; field_simp
  rw [eq]
  exact O.mul_mem _ _ (pow_mem (hi c) j) hfu

theorem isSection_mul_prod_pow {m k : ℕ} {f : X.K} (T : Finset (Fin (M + 1))) (j : ℕ)
    (hf : X.CoordinateDomination B m k f) :
    X.CoordinateDomination B m (k + T.card * j) ((∏ c ∈ T, X.x c ^ j) * f) := by
  induction T using Finset.induction_on with
  | empty => simpa using hf
  | insert c T hc ih =>
    rw [Finset.prod_insert hc, Finset.card_insert_of_notMem hc, mul_assoc]
    have h := isSection_mul_pow X B c j ih
    rwa [show k + (T.card + 1) * j = k + T.card * j + j by ring]

def V (hF : ∃ m k f, X.CoordinateDomination B m k f) (m k : ℕ) : Submodule ℚ X.K where
  carrier := {f | X.CoordinateDomination B m k f}
  add_mem' := add X B
  zero_mem' := zero_is_section_of_exists X B hF m k
  smul_mem' c _ hf := smul X B c hf

theorem finite_dimensional_and_finrank_le (hF : ∃ m k f, X.CoordinateDomination B m k f) (u a : ℕ)
    (hFewOpt : ∀ (m i t : ℕ) (f : Fin t → X.K), LinearIndependent ℚ f →
      (∀ a, X.CoordinateDomination B m i (f a)) → t ≤ u * (m + i + a) ^ X.n) (m k : ℕ) :
    FiniteDimensional ℚ (V X B hF m k) ∧ finrank ℚ (V X B hF m k) ≤ u * (m + k + a) ^ X.n := by
  have H : ∀ s : Finset (V X B hF m k), (LinearIndependent ℚ fun i : s => (i : V X B hF m k)) →
      s.card ≤ u * (m + k + a) ^ X.n := by
    intro s hs
    have hli : LinearIndependent ℚ
        (fun j : Fin s.card => ((s.equivFin.symm j : V X B hF m k) : X.K)) :=
      (hs.map' (V X B hF m k).subtype (Submodule.ker_subtype _)).comp _ s.equivFin.symm.injective
    exact hFewOpt m k s.card _ hli (fun j => (s.equivFin.symm j : V X B hF m k).2)
  have hr := rank_le H
  exact ⟨rank_lt_aleph0_iff.mp (hr.trans_lt (Cardinal.natCast_lt_aleph0)),
    finrank_le_of_rank_le hr⟩

theorem sectionSpace_mono (hF : ∃ m k f, X.CoordinateDomination B m k f) {m k k' : ℕ} (hk : k ≤ k') :
    V X B hF m k ≤ V X B hF m k' := fun _ hf => mono X B hk hf

end SpecialLinearFromGrowth

theorem finrank_inf_lower_bound {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
    [DecidableEq ι] (W : Submodule K E) [FiniteDimensional K W] (U : ι → Submodule K E) (d : ℕ)
    (S : Finset ι) (hU : ∀ b ∈ S, U b ≤ W) (hd : ∀ b ∈ S, d ≤ finrank K (U b)) :
    finrank K W + S.card * d ≤ finrank K ↥(S.inf U ⊓ W) + S.card * finrank K W := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.inf_empty, top_inf_eq]; simp
  | insert b S hb ih =>
    have ih' := ih (fun c hc => hU c (Finset.mem_insert_of_mem hc))
      (fun c hc => hd c (Finset.mem_insert_of_mem hc))
    have hUNondeg := hU b (Finset.mem_insert_self b S)
    have hdb := hd b (Finset.mem_insert_self b S)
    have : FiniteDimensional K (U b) := Submodule.finiteDimensional_of_le hUNondeg
    have : FiniteDimensional K ↥(S.inf U ⊓ W) := Submodule.finiteDimensional_of_le inf_le_right
    have e := Submodule.finrank_sup_add_finrank_inf_eq (U b) (S.inf U ⊓ W)
    have hs : finrank K ↥(U b ⊔ (S.inf U ⊓ W)) ≤ finrank K W :=
      Submodule.finrank_mono (sup_le hUNondeg inf_le_right)
    rw [Finset.inf_insert, inf_assoc, Finset.card_insert_of_notMem hb]
    nlinarith


namespace SpecialLinearFromGrowth

variable {M r : ℕ} (X : ImportedHeightTransferSite M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ)

theorem combined_bound_of_coord_pow_sections {m k N' : ℕ} {q : X.K} (hm : 0 < m) (hq : q ≠ 0) (hAuxBound6 : m ≤ N' * k)
    (h : ∀ b, X.x b ≠ 0 → X.CoordinateDomination B m k (X.x b ^ (2 * k) * q)) :
    X.CombinedExplicitBoundsForm B N' 0 X.x := by
  refine ⟨m, q ^ N', hm, pow_ne_zero _ hq, fun i => ?_⟩
  intro O b hO hb hi
  obtain ⟨u, hu, hfu, hunit⟩ := h b hb O b hO hb hi
  refine ⟨u, hu, ?_, hunit⟩
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hAuxBound6
  have hY : (X.x b ^ k) ^ N' = X.x b ^ m * X.x b ^ e := by
    rw [← pow_mul, mul_comm k N', he, pow_add]
  have h2 : X.x b ^ (2 * k) * q / (X.x b ^ k * X.determinantValue u ^ m) =
      X.x b ^ k * q / X.determinantValue u ^ m := by
    rw [two_mul, pow_add]; field_simp
  rw [h2] at hfu
  have key : X.x i ^ m * q ^ N' / (X.x b ^ (0 * m) * X.determinantValue u ^ (N' * m)) =
      (X.x i / X.x b) ^ m * (X.x b)⁻¹ ^ e * (X.x b ^ k * q / X.determinantValue u ^ m) ^ N' := by
    rw [zero_mul, pow_zero, one_mul, mul_comm N' m, pow_mul]
    simp only [div_pow, mul_pow, inv_pow, hY]
    field_simp
  rw [key]
  exact O.mul_mem _ _ (O.mul_mem _ _ (pow_mem (hi i) m) (pow_mem (inv_coord_mem_of_ratios_mem X hi) e)) (pow_mem hfu N')

theorem linear_growth_of_step_bound (M t : ℕ) (d : ℕ → ℕ) (hmono : ∀ j, d j ≤ d (j + 1)) (h0 : t ≤ d 0) :
    ∀ l, (∀ j < l, d (j + 1) ≤ (M + 1) * (d (j + 1) - d j)) → t ≤ d l ∧ (M + l) * t ≤ M * d l
  | 0, _ => ⟨h0, by simpa using Nat.mul_le_mul_left M h0⟩
  | l + 1, hBadCard => by
    obtain ⟨ih1, ih2⟩ := linear_growth_of_step_bound M t d hmono h0 l (fun j hj => hBadCard j (by omega))
    have hb := hBadCard l (by omega)
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (hmono l)
    rw [he, Nat.add_sub_cancel_left] at hb
    rw [he]
    refine ⟨by omega, ?_⟩
    nlinarith

end SpecialLinearFromGrowth

theorem SpecialLinearFromGrowth : GrowthImpliesSpecialLinear := by
  classical
  intro M r u v B X hSeq hFewOpt
  obtain ⟨a, hFewOpt⟩ := hFewOpt
  set c := 2 * M + 3 with hc
  set E := (M + 1) * u * v * 3 ^ X.n + 1 with hE
  set N := c ^ E with hN
  have hNPos : 0 < N := pow_pos (by omega) _
  obtain ⟨m, i, t, f, hL, hf, hSection, hmt⟩ := hSeq (N + a)
  have hmN : N * (i + 1) ≤ m := le_trans (Nat.mul_le_mul_right _ (by omega)) hL
  have ham : a ≤ m := le_trans (by nlinarith) hL
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hmN
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h
      have : 0 < m ^ X.n := pow_pos hm _
      simp at hmt; omega
    · exact h
  have hF : ∃ m k g, X.CoordinateDomination B m k g := ⟨m, i, f ⟨0, ht⟩, hSection _⟩
  set k₀ := m / N with hk₀
  have hik : i + 1 ≤ k₀ := (Nat.le_div_iff_mul_le hNPos).mpr (by linarith [mul_comm N (i + 1)])
  have hNLeK : N * k₀ ≤ m := Nat.mul_div_le m N
  have hAuxBound6 : m ≤ 2 * N * k₀ := by
    have := Nat.lt_mul_div_succ m hNPos
    nlinarith
  have fin := SpecialLinearFromGrowth.finite_dimensional_and_finrank_le X B hF u a hFewOpt m
  have hfin : ∀ k, FiniteDimensional ℚ (SpecialLinearFromGrowth.V X B hF m k) := fun k => (fin k).1
  set d : ℕ → ℕ := fun j => finrank ℚ (SpecialLinearFromGrowth.V X B hF m (c ^ j * k₀)) with hd
  have hMono18 : ∀ j, d j ≤ d (j + 1) := fun j =>
    Submodule.finrank_mono (SpecialLinearFromGrowth.sectionSpace_mono X B hF
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))))
  have hdNonneg : t ≤ d 0 := by
    have hle : ∀ a, f a ∈ SpecialLinearFromGrowth.V X B hF m (c ^ 0 * k₀) := fun a =>
      SpecialLinearFromGrowth.mono X B (by simp; omega) (hSection a)
    have hli : LinearIndependent ℚ
        (fun a => (⟨f a, hle a⟩ : SpecialLinearFromGrowth.V X B hF m (c ^ 0 * k₀))) :=
      LinearIndependent.of_comp (SpecialLinearFromGrowth.V X B hF m (c ^ 0 * k₀)).subtype hf
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    exact h
  have hFinrankPos : d E ≤ u * 3 ^ X.n * v * t := by
    have h1 := (fin (N * k₀)).2
    have h2 : m + N * k₀ + a ≤ 3 * m := by omega
    calc d E ≤ u * (m + N * k₀ + a) ^ X.n := h1
      _ ≤ u * (3 * m) ^ X.n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
      _ = u * 3 ^ X.n * m ^ X.n := by ring
      _ ≤ u * 3 ^ X.n * (v * t) := Nat.mul_le_mul_left _ hmt
      _ = u * 3 ^ X.n * v * t := by ring
  obtain ⟨j, hjBound, hj⟩ : ∃ j < E, (M + 1) * (d (j + 1) - d j) < d (j + 1) := by
    by_contra hcon
    push Not at hcon
    have := (SpecialLinearFromGrowth.linear_growth_of_step_bound M t d hMono18 hdNonneg E hcon).2
    have h3 : M * d E ≤ M * (u * 3 ^ X.n * v * t) := Nat.mul_le_mul_left _ hFinrankPos
    nlinarith
  set k := c ^ j * k₀ with hk
  have hHeightBound : c ^ (j + 1) * k₀ = (2 * M + 3) * k := by rw [hk, pow_succ]; ring
  set S := Finset.univ.filter (fun b : Fin (M + 1) => X.x b ≠ 0) with hS
  have hS1 : S.card ≤ M + 1 := by simpa using Finset.card_le_univ S
  let R : Fin (M + 1) → X.K := fun b => ∏ c' ∈ S.erase b, X.x c' ^ (2 * k)
  have hR : ∀ b, R b ≠ 0 := fun b => Finset.prod_ne_zero_iff.mpr fun c' hc' =>
    pow_ne_zero _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc')).2
  let zeroLocus2 := SpecialLinearFromGrowth.V X B hF m k
  let W := SpecialLinearFromGrowth.V X B hF m ((2 * M + 3) * k)
  let U : Fin (M + 1) → Submodule ℚ X.K := fun b => zeroLocus2.map (LinearMap.mulLeft ℚ (R b))
  have hUW : ∀ b ∈ S, U b ≤ W := by
    rintro b - _ ⟨g, hg, rfl⟩
    have h := SpecialLinearFromGrowth.isSection_mul_prod_pow X B (S.erase b) (2 * k) hg
    refine SpecialLinearFromGrowth.mono X B ?_ h
    have : (S.erase b).card ≤ M + 1 := Finset.card_erase_le.trans hS1
    nlinarith
  have hUAux3 : ∀ b ∈ S, finrank ℚ zeroLocus2 ≤ finrank ℚ (U b) := by
    intro b _
    have hinj : Function.Injective (LinearMap.mulLeft ℚ (R b)) := by
      intro x y hxy
      rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply] at hxy
      exact mul_left_cancel₀ (hR b) hxy
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj zeroLocus2)).le
  have key := finrank_inf_lower_bound W U (finrank ℚ zeroLocus2) S hUW hUAux3
  have hpos : S.inf U ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot, zero_add] at key
    have e2 : d (j + 1) = finrank ℚ W := by
      show finrank ℚ (SpecialLinearFromGrowth.V X B hF m (c ^ (j + 1) * k₀)) = _
      rw [hHeightBound]
    have e1 : d j = finrank ℚ zeroLocus2 := rfl
    rw [e1, e2] at hj
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (hMono18 j)
    rw [e1, e2] at he
    rw [he, Nat.add_sub_cancel_left] at hj
    rw [he] at key
    have := Nat.mul_le_mul_right e hS1
    nlinarith
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpos
  have hgU : ∀ b ∈ S, g ∈ U b := fun b hb =>
    (Finset.inf_le (f := U) hb) (Submodule.mem_inf.mp hg).1
  let P : X.K := ∏ c' ∈ S, X.x c' ^ (2 * k)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c' hc' =>
    pow_ne_zero _ (Finset.mem_filter.mp hc').2
  refine SpecialLinearFromGrowth.combined_bound_of_coord_pow_sections X B (k := k) (q := g / P) hm (div_ne_zero hg0 hP) ?_ ?_
  · have : k₀ ≤ k := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    exact hAuxBound6.trans (Nat.mul_le_mul_left _ this)
  · intro b hb
    have hUniform : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
    obtain ⟨f', hf', hf'g⟩ := hgU b hUniform
    have hPb : P = X.x b ^ (2 * k) * R b := (Finset.mul_prod_erase S _ hUniform).symm
    have eq : X.x b ^ (2 * k) * (g / P) = f' := by
      rw [hPb, ← hf'g, LinearMap.mulLeft_apply]
      field_simp [hR b, pow_ne_zero (2 * k) hb]
    rw [eq]
    exact hf'

end ArithmeticCore.Brody2
