/- Reading edition
Records basic valuation inequalities for nested valuation subrings and products, then uses
a uniformizer of the base discrete valuation ring to derive model construction from
compatibility.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace model_construction_of_compatibility

variable {K : Type} [Field K]

theorem valuation_lt_one_of_le {W P : ValuationSubring K} (h : W ≤ P) {x : K} (hx : P.valuation x < 1) :
    W.valuation x < 1 :=
  (ValuationSubring.mem_nonunits_iff (A := W)).1
    ((ValuationSubring.nonunits_le_nonunits.2 h)
      ((ValuationSubring.mem_nonunits_iff (A := P)).2 hx))

theorem valuation_eq_one_of_unit2 {P : ValuationSubring K} {x : K} (h0 : x ≠ 0) (h1 : x ∈ P) (h2 : x⁻¹ ∈ P) :
    P.valuation x = 1 := by
  have a := (P.valuation_le_one_iff x).2 h1
  have b := (P.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at b
  have hpos : 0 < P.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  exact le_antisymm a ((inv_le_one₀ hpos).1 b)

theorem mul_valuation_lt_one {P : ValuationSubring K} {a x : K} (ha : a ∈ P) (hx : P.valuation x < 1) :
    P.valuation (a * x) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff a).2 ha)) hx

end model_construction_of_compatibility

theorem model_construction_of_compatibility : ModelConstructionOfCompatibility := by
  intro hb hcg hTagSpec M Γ P₀ T B hB P hP W hWP hW
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax : IsLocalRing.maximalIdeal M.O = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have hPiMemMaximal2 : π ∈ IsLocalRing.maximalIdeal M.O := by rw [hmax]; exact Ideal.mem_span_singleton_self π
  have hFP : Over M.F P := (hB.place P (Set.mem_insert_of_mem _ hP)).1
  have hinj : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ≠ 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have hMapAndInvMem : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ∈ P ∧ (algebraMap M.O M.K a)⁻¹ ∈ P := by
    intro a _
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]
    exact ⟨hFP _, hFP _⟩
  have hValMapOne : ∀ a : M.O, a ≠ 0 → P.valuation (algebraMap M.O M.K a) = 1 := fun a ha =>
    model_construction_of_compatibility.valuation_eq_one_of_unit2 (hinj a ha) (hMapAndInvMem a ha).1 (hMapAndInvMem a ha).2
  set p : M.K := algebraMap M.O M.K π with hp
  have hPiNeZero : π ≠ 0 := hπ.ne_zero
  have hp0 : p ≠ 0 := hinj π hPiNeZero
  have hpP : p ∈ P := (hMapAndInvMem π hPiNeZero).1
  have hInv16 : p⁻¹ ∈ P := (hMapAndInvMem π hPiNeZero).2
  have hpW : W.valuation p < 1 := hW.2 π hPiMemMaximal2
  have hDivEq2 : ∀ c ∈ IsLocalRing.maximalIdeal M.O, ∃ c' : M.O, c = π * c' := by
    intro c hc
    rw [hmax, Ideal.mem_span_singleton'] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, by rw [← ha, mul_comm]⟩
  have hPBound2 : ∀ x, P.valuation x < 1 → x ∈ W := fun x hx =>
    (W.valuation_le_one_iff x).1 (model_construction_of_compatibility.valuation_lt_one_of_le hWP hx).le
  have germ : ∀ Q A, IsComponentGerm Γ Q A → InvClosedOnUnits W (A : Set M.K) →
      (∀ P' ∈ insert P₀ T, (A : Set M.K) ⊆ P' → P' = P) ∧
      (∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1) ∧
      ∀ y ∈ W, ∃ a ∈ A, P.valuation (y - a) < 1 := by
    intro Q A hA hdom
    have hAAux4 : ∀ x ∈ A, x ∈ W := fun x hx => hdom.1 hx
    have hAAux : (A : Set M.K) ⊆ P := fun x hx => hWP (hdom.1 hx)
    obtain ⟨huniq, hReductionBound⟩ := hTagSpec M Γ Q A (insert P₀ T) hA hB.components2 hB.place P
      (Set.mem_insert_of_mem _ hP) hAAux
    have hQBound3 : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) ≤ 1 := by
      intro f hf
      have : Γ.ρ f ∈ (Q : Set Γ.L) := hA.image ▸ ⟨f, hf, rfl⟩
      exact (Q.valuation_le_one_iff _).2 this
    have hunit : ∀ r (hr : r ∈ A), Q.valuation (Γ.ρ ⟨r, hA.le hr⟩) = 1 → r ≠ 0 ∧ r⁻¹ ∈ A := by
      intro r hr h1
      refine ⟨?_, hA.unit ⟨r, hA.le hr⟩ hr h1⟩
      rintro rfl
      have h0 : (⟨0, hA.le hr⟩ : Γ.V) = 0 := rfl
      rw [h0, map_zero, map_zero] at h1
      exact zero_ne_one h1
    have hCompare2 : ∀ b (hb : b ∈ A), Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 →
        ∃ b' ∈ A, P.valuation (b - p * b') < 1 := by
      intro b hScaleEq hQ
      obtain ⟨c, hc, a, hAbsLe, ha⟩ := hReductionBound ⟨b, hA.le hScaleEq⟩ hScaleEq hQ
      obtain ⟨c', rfl⟩ := hDivEq2 c hc
      refine ⟨c' • a, A.smul_mem hAbsLe c', ?_⟩
      have e : (π * c') • a = p * (c' • a) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      have ha' : P.valuation (b - (π * c') • a) < 1 := ha
      rwa [e] at ha'
    have hW3 : ∀ b (hb : b ∈ A), W.valuation b < 1 → Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 := by
      intro b hScaleEq hFrame
      refine lt_of_le_of_ne (hQBound3 _ hScaleEq) fun h1 => ?_
      obtain ⟨h0, hinv⟩ := hunit b hScaleEq h1
      exact hFrame.ne (model_construction_of_compatibility.valuation_eq_one_of_unit2 h0 (hAAux4 b hScaleEq) (hAAux4 _ hinv))
    have hApprox26 : ∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1 :=
      fun b hb h => hCompare2 b hb (hW3 b hb h)
    have hpMemW : p ∈ W := (W.valuation_le_one_iff p).1 hpW.le
    have hind : ∀ k : ℕ, ∀ y ∈ W, ∀ b ∈ A, P.valuation (p ^ k * y - b) < 1 →
        ∃ a ∈ A, P.valuation (y - a) < 1 := by
      intro k
      induction k with
      | zero => intro y _ b hScaleEq h; exact ⟨b, hScaleEq, by simpa using h⟩
      | succ k ih =>
        intro y hy b hScaleEq h
        have hFrame : W.valuation b < 1 := by
          have h1 : W.valuation (p ^ (k + 1) * y) < 1 := by
            have e : p ^ (k + 1) * y = (p ^ k * y) * p := by ring
            rw [e]
            exact model_construction_of_compatibility.mul_valuation_lt_one (mul_mem (W.pow_mem hpMemW k) hy) hpW
          have h2 := model_construction_of_compatibility.valuation_lt_one_of_le hWP h
          have e : b = p ^ (k + 1) * y - (p ^ (k + 1) * y - b) := by ring
          rw [e]
          exact Valuation.map_sub_lt _ h1 h2
        obtain ⟨b', hbPrimeMem, hb'⟩ := hApprox26 b hScaleEq hFrame
        refine ih y hy b' hbPrimeMem ?_
        have e : p ^ k * y - b' = p⁻¹ * ((p ^ (k + 1) * y - b) + (b - p * b')) := by
          field_simp
          ring
        rw [e]
        exact model_construction_of_compatibility.mul_valuation_lt_one hInv16 (Valuation.map_add_lt _ h hb')
    refine ⟨huniq, hApprox26, ?_⟩
    intro y hy
    obtain ⟨c, hc, hMemA, -⟩ := hA.chart2
    obtain ⟨hD, -, hMemAux⟩ := hb.hGenerated11 M c hc
    have hDBound3 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := by
      intro x hx
      obtain ⟨a, ha, hax⟩ := (hMemAux x).1 hx
      have hx' : x = (algebraMap M.O M.K a)⁻¹ * (a • x) := by
        rw [Algebra.smul_def, inv_mul_cancel_left₀ (hinj a ha)]
      rw [hx']
      exact mul_mem (hMapAndInvMem a ha).2 (hAAux (hMemA hax))
    obtain ⟨s, hD3, hs1, hsy⟩ :=
      ((hb.hNormalize4 M.K _ hD.isDedekind hD.fraction).2.2 P hDBound3).1 y (hWP hy)
    obtain ⟨a1, hA7, haOneMem⟩ := (hMemAux s).1 hD3
    obtain ⟨a2, haAux6, haTwoMem⟩ := (hMemAux (s * y)).1 hsy
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible haAux6 hπ
    obtain ⟨s2, hSqrtLe4⟩ : ∃ s2 : M.K, s2 = ((u : M.O) * a1) • s := ⟨_, rfl⟩
    have hsTwo : s2 ∈ A := by rw [hSqrtLe4, mul_smul]; exact A.smul_mem (hMemA haOneMem) _
    obtain ⟨t1, htLower⟩ : ∃ t1 : M.K, t1 = a1 • (a2 • (s * y)) := ⟨_, rfl⟩
    have htOneMem : t1 ∈ A := by rw [htLower]; exact A.smul_mem (hMemA haTwoMem) _
    have hrel : p ^ m * (s2 * y) = t1 := by
      rw [hSqrtLe4, htLower, hu, hp]
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring
    have hValSTwo : P.valuation s2 = 1 := by
      rw [hSqrtLe4, Algebra.smul_def, map_mul, hValMapOne _ (mul_ne_zero u.ne_zero hA7), one_mul]
      exact hs1
    have hIdealAux3 : ∃ (e : ℕ) (r : M.K), r ∈ A ∧ r ≠ 0 ∧ r⁻¹ ∈ A ∧
        P.valuation (s2 - p ^ e * r) < 1 := by
      by_contra hno
      have imported_bound_spec : ∀ n : ℕ, ∃ r ∈ A, P.valuation (s2 - p ^ n * r) < 1 := by
        intro n
        induction n with
        | zero => exact ⟨s2, hsTwo, by simp⟩
        | succ n ih =>
          obtain ⟨r, hrAux3, hr⟩ := ih
          rcases lt_or_eq_of_le (hQBound3 ⟨r, hA.le hrAux3⟩ hrAux3) with hlt | heq
          · obtain ⟨b', hbPrimeMem, hb'⟩ := hCompare2 r hrAux3 hlt
            refine ⟨b', hbPrimeMem, ?_⟩
            have e : s2 - p ^ (n + 1) * b' = (s2 - p ^ n * r) + p ^ n * (r - p * b') := by ring
            rw [e]
            exact Valuation.map_add_lt _ hr (model_construction_of_compatibility.mul_valuation_lt_one (pow_mem hpP n) hb')
          · obtain ⟨h0, hinv⟩ := hunit r hrAux3 heq
            exact absurd ⟨n, r, hrAux3, h0, hinv, hr⟩ hno
      let g : A →+* P :=
        { toFun := fun a => ⟨a.1, hAAux a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      let J : Ideal A := (IsLocalRing.maximalIdeal P).comap g
      have hIndexJ : ∀ a : A, a ∈ J ↔ P.valuation (a : M.K) < 1 := fun a =>
        ValuationSubring.valuation_lt_one_iff P (g a)
      have : J.IsPrime := Ideal.comap_isPrime _ _
      have : IsNoetherianRing A := hA.noetherian
      let hAll2 : A := algebraMap M.O A π
      have hpAux2 : (hAll2 : M.K) = p := rfl
      let I : Ideal (A ⧸ J) := Ideal.span {Ideal.Quotient.mk J hAll2}
      have hI : I ≠ ⊤ := by
        intro htop
        have h1 : (1 : A ⧸ J) ∈ I := by rw [htop]; exact Submodule.mem_top
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq, hIndexJ] at hz
        have hz' : W.valuation ((z : M.K) * p - 1) < 1 := by
          apply model_construction_of_compatibility.valuation_lt_one_of_le hWP
          have e : ((z * hAll2 - 1 : A) : M.K) = (z : M.K) * p - 1 := by
            push_cast
            rw [hpAux2]
          rw [← e]
          exact hz
        have hFAux6 : W.valuation ((z : M.K) * p) < 1 := model_construction_of_compatibility.mul_valuation_lt_one (hAAux4 _ z.2) hpW
        have e : (1 : M.K) = (z : M.K) * p - ((z : M.K) * p - 1) := by ring
        have h := Valuation.map_sub_lt W.valuation hFAux6 hz'
        rw [← e, map_one] at h
        exact lt_irrefl _ h
      have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := I) hI
      have hmem : Ideal.Quotient.mk J ⟨s2, hsTwo⟩ ∈ (⊥ : Ideal (A ⧸ J)) := by
        rw [← hbot, Ideal.mem_iInf]
        intro n
        obtain ⟨r, hrAux3, hr⟩ := imported_bound_spec n
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
        refine ⟨Ideal.Quotient.mk J ⟨r, hrAux3⟩, ?_⟩
        rw [← map_pow, ← map_mul, Ideal.Quotient.eq, hIndexJ]
        have e : ((⟨r, hrAux3⟩ * hAll2 ^ n - ⟨s2, hsTwo⟩ : A) : M.K) = -(s2 - p ^ n * r) := by
          push_cast
          rw [hpAux2]
          ring
        rw [e, Valuation.map_neg]
        exact hr
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hIndexJ] at hmem
      exact absurd hValSTwo (ne_of_lt hmem)
    obtain ⟨e, r, hrAux3, hr0, hInvR, hr⟩ := hIdealAux3
    refine hind (m + e) y hy (t1 * r⁻¹) (mul_mem htOneMem hInvR) ?_
    have e' : p ^ (m + e) * y - t1 * r⁻¹ = p ^ m * y * r⁻¹ * -(s2 - p ^ e * r) := by
      rw [← hrel]
      field_simp
      ring
    rw [e']
    refine model_construction_of_compatibility.mul_valuation_lt_one ?_ (by rw [Valuation.map_neg]; exact hr)
    exact mul_mem (mul_mem (pow_mem hpP m) (hWP hy)) (hAAux hInvR)
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨Q, A, hA, hdom⟩ := hcg M Γ W hW
    obtain ⟨-, hApprox26, hsurj⟩ := germ Q A hA hdom
    have hyAux8 : y ∈ W := (W.valuation_le_one_iff y).1 hy.le
    obtain ⟨a, hAbsLe, ha⟩ := hsurj y hyAux8
    have haCondition : W.valuation a < 1 := by
      have e : a = y - (y - a) := by ring
      rw [e]
      exact Valuation.map_sub_lt _ hy (model_construction_of_compatibility.valuation_lt_one_of_le hWP ha)
    obtain ⟨b', hbPrimeMem, hb'⟩ := hApprox26 a hAbsLe haCondition
    refine ⟨π, hPiMemMaximal2, p⁻¹ * y, ?_, ?_⟩
    · have e : p⁻¹ * y = p⁻¹ * (y - a) + p⁻¹ * (a - p * b') + b' := by
        field_simp
        ring
      rw [e]
      exact add_mem (add_mem (hPBound2 _ (model_construction_of_compatibility.mul_valuation_lt_one hInv16 ha))
        (hPBound2 _ (model_construction_of_compatibility.mul_valuation_lt_one hInv16 hb'))) (hdom.1 hbPrimeMem)
    · rw [Algebra.smul_def, ← hp, mul_inv_cancel_left₀ hp0]
  · intro Q A hA hdom
    obtain ⟨huniq, -, hsurj⟩ := germ Q A hA hdom
    refine ⟨fun f hf => ?_, fun y => ⟨hsurj y, ?_⟩⟩
    · obtain ⟨hMapAux2, hfP⟩ := (hB.mem f).1 hf
      obtain ⟨a, ha, haf⟩ := hA.normal f fun P' hSpan19 hPPrimeAux2 => by
        by_cases h : P' = P₀
        · rw [h] at hPPrimeAux2
          have h' := huniq P₀ (Set.mem_insert _ _) hPPrimeAux2
          exact absurd (by rw [h']; exact hP) hB.off
        · exact hfP P' h hSpan19
      exact hA.saturated f hMapAux2 a ha haf
    · rintro ⟨a, hAbsLe, ha⟩
      have e : y = a + (y - a) := by ring
      rw [e]
      exact add_mem (hdom.1 hAbsLe) (hPBound2 _ ha)

end ArithmeticCore.SmoothCurveData
