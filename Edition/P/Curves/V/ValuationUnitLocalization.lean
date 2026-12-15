/- Reading edition
Constructs the subalgebra obtained by clearing denominators of valuation one and proves
that it remains inside any valuation ring containing the original subalgebra.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace local_germs_of_unit_localization

variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

def compare_of_coordinate_dependence (R : Subalgebra O K) (W : ValuationSubring K) : Subalgebra O K where
  carrier := {f | ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R}
  mul_mem' := by
    rintro f g ⟨s, hs, hs1, hMulEvalBound⟩ ⟨t, ht, htLower, hTagSpec⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, htLower, one_mul], ?_⟩
    have e : s * t * (f * g) = (s * f) * (t * g) := by ring
    rw [e]; exact R.mul_mem hMulEvalBound hTagSpec
  add_mem' := by
    rintro f g ⟨s, hs, hs1, hMulEvalBound⟩ ⟨t, ht, htLower, hTagSpec⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, htLower, one_mul], ?_⟩
    have e : s * t * (f + g) = t * (s * f) + s * (t * g) := by ring
    rw [e]; exact R.add_mem (R.mul_mem ht hMulEvalBound) (R.mul_mem hs hTagSpec)
  algebraMap_mem' a := ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact R.algebraMap_mem a⟩

theorem mem_localization_iff {R : Subalgebra O K} {W : ValuationSubring K} {f : K} :
    f ∈ compare_of_coordinate_dependence R W ↔ ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R := Iff.rfl

theorem ne_zero_of_valuation_eq_one {W : ValuationSubring K} {s : K} (h : W.valuation s = 1) : s ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact zero_ne_one h

theorem le_regularSubalgebra (R : Subalgebra O K) (W : ValuationSubring K) : R ≤ compare_of_coordinate_dependence R W :=
  fun f hf => ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact hf⟩

theorem inv_mem_localization_of_unit {R : Subalgebra O K} {W : ValuationSubring K} {s : K} (hs : s ∈ R)
    (h : W.valuation s = 1) : s⁻¹ ∈ compare_of_coordinate_dependence R W :=
  ⟨s, hs, h, by rw [mul_inv_cancel₀ (ne_zero_of_valuation_eq_one h)]; exact R.one_mem⟩

theorem mem_of_mem_localization {R : Subalgebra O K} {W : ValuationSubring K} (hR : (R : Set K) ⊆ W) {f : K}
    (hf : f ∈ compare_of_coordinate_dependence R W) : f ∈ W := by
  obtain ⟨s, hs, hs1, hMulEvalBound⟩ := hf
  have h := (W.valuation_le_one_iff _).2 (hR hMulEvalBound)
  rw [map_mul, hs1, one_mul] at h
  exact (W.valuation_le_one_iff _).1 h

end local_germs_of_unit_localization

theorem local_germs_of_unit_localization : ComponentGermsOfChartReduction := by
  intro hOver5 hMatchedGen hComp hSubringExists hLocalInput6 hAffineUnit M Γ Q hQ
  obtain ⟨-, W, hWV, hW⟩ := hComp M.K Γ.L Γ.V Γ.ρ Q Γ.surjective_to_field
  have hOver4 : Over M.O W := fun a => ((hW ⟨_, Γ.base a⟩).1).2 (by rw [Γ.const]; exact hQ _)
  obtain ⟨c, hc, hCoeff4⟩ := M.atlas.cover W hOver4
  have hVAux4 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hWV (hCoeff4 hx)
  obtain ⟨⟨B, hB, hBasicOpenAffine⟩, u, hu, hu1, hUnitAux4⟩ := hAffineUnit M Γ c hc hVAux4
  set A := local_germs_of_unit_localization.compare_of_coordinate_dependence c.1 W with hA
  have hAAux4 : ∀ {f}, f ∈ A → f ∈ W := fun hf => local_germs_of_unit_localization.mem_of_mem_localization hCoeff4 hf
  have hMemA : c.1 ≤ A := local_germs_of_unit_localization.le_regularSubalgebra c.1 W
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hinj : Function.Injective (algebraMap M.O M.K) := by
    rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
    exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)
  have step : ∀ f ∈ Γ.V, ϖ • f ∈ A → f ∈ A := by
    rintro f hMapAux2 ⟨s, hs, hs1, hMulEvalBound⟩
    have hρ : Γ.ρ ⟨_, hVAux4 hMulEvalBound⟩ = 0 := by
      have e : (⟨_, hVAux4 hMulEvalBound⟩ : Γ.V) = ⟨s, hVAux4 hs⟩ * ⟨_, Γ.base ϖ⟩ * ⟨f, hMapAux2⟩ := by
        apply Subtype.ext
        show s * (ϖ • f) = s * algebraMap M.O M.K ϖ * f
        rw [Algebra.smul_def]; ring
      have hr : IsLocalRing.residue M.O ϖ = 0 :=
        (IsLocalRing.residue_eq_zero_iff ϖ).2 (hmax ▸ Ideal.mem_span_singleton_self ϖ)
      rw [e, map_mul, map_mul, Γ.const, hr, map_zero, mul_zero, zero_mul]
    obtain ⟨a', ha', b', hb', he⟩ := hUnitAux4 ⟨_, hVAux4 hMulEvalBound⟩ hMulEvalBound hρ
    rw [hmax] at ha'
    obtain ⟨a'', rfl⟩ := Ideal.mem_span_singleton'.1 ha'
    refine ⟨u.1 * s, c.1.mul_mem hu hs, ?_, ?_⟩
    · rw [map_mul, hs1, mul_one]; exact (hW u).2.2 (by rw [hu1, map_one])
    · have hVarpiPos : algebraMap M.O M.K ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
      have e : u.1 * s * f = a'' • b' := by
        apply mul_left_cancel₀ hVarpiPos
        have heBound2 : u.1 * (s * (ϖ • f)) = (a'' * ϖ) • b' := he
        simp only [Algebra.smul_def, map_mul] at heBound2 ⊢
        linear_combination heBound2
      rw [e]; exact c.1.smul_mem hb' a''
  have pow : ∀ n : ℕ, ∀ f ∈ Γ.V, ϖ ^ n • f ∈ A → f ∈ A := by
    intro n
    induction n with
    | zero => intro f _ h; simpa using h
    | succ n ih =>
      intro f hMapAux2 h
      refine step f hMapAux2 (ih _ ?_ (by rw [smul_smul, ← pow_succ]; exact h))
      rw [Algebra.smul_def]; exact Γ.V.mul_mem _ _ (Γ.base ϖ) hMapAux2
  refine ⟨A, ⟨hQ, fun f hf => hWV (hAAux4 hf), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    ext q
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hW f).1.1 (hAAux4 hf)
    · intro hq
      have hBSub : ((B.toSubring : Subring Γ.L) : Set Γ.L) ⊆ Q := by
        intro x hx
        have hx' : x ∈ (B : Set Γ.L) := hx
        rw [hB] at hx'
        obtain ⟨g, hg, rfl⟩ := hx'
        exact (hW g).1.1 (hCoeff4 hg)
      obtain ⟨-, -, hloc⟩ := hOver5 Γ.L B.toSubring hBasicOpenAffine.isDedekind hBasicOpenAffine.fraction
      obtain ⟨s', hs', hSLeOne, hLocalSpec12⟩ := (hloc Q hBSub).1 q hq
      have hs'' : s' ∈ (B : Set Γ.L) := hs'
      have hsq : s' * q ∈ (B : Set Γ.L) := hLocalSpec12
      rw [hB] at hs'' hsq
      obtain ⟨s, hs, rfl⟩ := hs''
      obtain ⟨b, hb, hbq⟩ := hsq
      have hs1 : W.valuation s.1 = 1 := (hW s).2.2 hSLeOne
      have hs0 : s.1 ≠ 0 := local_germs_of_unit_localization.ne_zero_of_valuation_eq_one hs1
      have hfA : b.1 * s.1⁻¹ ∈ A :=
        ⟨s.1, hs, hs1, by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]; exact hb⟩
      refine ⟨⟨_, hWV (hAAux4 hfA)⟩, hfA, ?_⟩
      have hsNonzero : Γ.ρ s ≠ 0 := fun h => by rw [h, map_zero] at hSLeOne; exact zero_ne_one hSLeOne
      apply mul_left_cancel₀ hsNonzero
      rw [← hbq, ← map_mul]
      congr 1
      apply Subtype.ext
      show s.1 * (b.1 * s.1⁻¹) = b.1
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  ·
    intro f hf hf1
    have hWAux8 : W.valuation f.1 = 1 := (hW f).2.2 hf1
    obtain ⟨s, hs, hs1, hMulEvalBound⟩ := hf
    refine ⟨s * f.1, hMulEvalBound, by rw [map_mul, hs1, hWAux8, one_mul], ?_⟩
    rw [mul_assoc, mul_inv_cancel₀ (local_germs_of_unit_localization.ne_zero_of_valuation_eq_one hWAux8), mul_one]; exact hs
  ·
    have hnR : IsNoetherianRing c.1 := (hMatchedGen M.O M.K c.1 c.2 (M.atlas.chart2 c hc)).1
    let S : Submonoid c.1 :=
      { carrier := {s | W.valuation (s : M.K) = 1}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          show W.valuation ((a : M.K) * b) = 1
          rw [map_mul, ha, hb, one_mul] }
    let _ : Algebra c.1 A := (Subalgebra.inclusion hMemA).toRingHom.toAlgebra
    have : IsLocalization S A :=
      { map_units := fun y => by
          refine isUnit_iff_exists_inv.2 ⟨⟨_, local_germs_of_unit_localization.inv_mem_localization_of_unit y.1.2 y.2⟩, ?_⟩
          apply Subtype.ext
          show (y.1 : M.K) * (y.1 : M.K)⁻¹ = 1
          exact mul_inv_cancel₀ (local_germs_of_unit_localization.ne_zero_of_valuation_eq_one y.2)
        surj := fun z => by
          obtain ⟨s, hs, hs1, hAtomCount2⟩ := z.2
          refine ⟨(⟨_, hAtomCount2⟩, ⟨⟨s, hs⟩, hs1⟩), ?_⟩
          apply Subtype.ext
          show (z : M.K) * s = s * z
          ring
        exists_of_eq := fun {x y} h => ⟨1, by
          have e' := congrArg (fun a : A => (a : M.K)) h
          have e : (x : M.K) = y := e'
          rw [Subtype.ext e]⟩ }
    exact IsLocalization.isNoetherianRing S A hnR
  ·
    intro f hMapAux2 a ha haf
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    refine pow n f hMapAux2 ?_
    have h := A.smul_mem haf (↑v⁻¹ : M.O)
    rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h
  ·
    intro f hf
    obtain ⟨hCover3, -, hmem⟩ := hSubringExists M c hc
    let C : Subring M.K :=
      { carrier := {g | ∃ a : M.O, a ≠ 0 ∧ a • g ∈ A}
        zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact A.zero_mem⟩
        one_mem' := ⟨1, one_ne_zero, by rw [one_smul]; exact A.one_mem⟩
        add_mem' := by
          rintro g h ⟨a, ha, haAux⟩ ⟨b, hb, hBridge⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g + h) = b • (a • g) + a • (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.add_mem (A.smul_mem haAux b) (A.smul_mem hBridge a)
        mul_mem' := by
          rintro g h ⟨a, ha, haAux⟩ ⟨b, hb, hBridge⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g * h) = (a • g) * (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.mul_mem haAux hBridge
        neg_mem' := by
          rintro g ⟨a, ha, haAux⟩
          exact ⟨a, ha, by rw [smul_neg]; exact A.neg_mem haAux⟩ }
    have hle : (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring ≤ C := by
      intro g hg
      obtain ⟨a, ha, haAux⟩ := (hmem g).1 hg
      exact ⟨a, ha, hMemA haAux⟩
    obtain ⟨hOBound, -, -⟩ :=
      hOver5 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring hCover3.isDedekind hCover3.fraction
    have hfC : f ∈ C := by
      refine hOBound C hle f (fun W' hW' => hf W' (fun x => hW' ?_) (fun g hg => hW' ?_))
      · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors M.O) x
        refine ⟨q, nonZeroDivisors.ne_zero q.2, ?_⟩
        have e : (q : M.O) • algebraMap M.F M.K x = algebraMap M.O M.K p := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K,
            IsScalarTower.algebraMap_apply M.O M.F M.K p, ← map_mul, mul_comm]
          exact congrArg _ hpq
        rw [e]; exact A.algebraMap_mem p
      · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hg⟩
    exact hfC
  ·
    refine ⟨c, hc, hMemA, fun f hf => ?_⟩
    obtain ⟨s, hs, hs1, hMulEvalBound⟩ := hf
    exact ⟨s, hs, local_germs_of_unit_localization.ne_zero_of_valuation_eq_one hs1, local_germs_of_unit_localization.inv_mem_localization_of_unit hs hs1, hMulEvalBound⟩

end ArithmeticCore.SmoothCurveData
