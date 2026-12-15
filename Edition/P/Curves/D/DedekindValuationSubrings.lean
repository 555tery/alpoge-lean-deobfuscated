/- Reading edition
Studies valuation subrings containing a Dedekind domain, building localizations at primes
and centre ideals, proving they are discrete, maximal, and finitely many exclude any
element.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace dedekind_valuation_dictionary

variable {K : Type} [Field K] {A : Subring K}

theorem exists_comparable_multiples [IsDedekindDomain A] (p : Ideal A) [p.IsPrime] (a b : A) :
    ∃ s c : A, s ∉ p ∧ (s * a = c * b ∨ s * b = c * a) := by
  by_cases hp : p = ⊥
  · subst hp
    by_cases hb : b = 0
    · exact ⟨1, 0, by simp, Or.inr (by simp [hb])⟩
    · exact ⟨b, a, by simpa using hb, Or.inl (mul_comm _ _)⟩
  · have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp
      (Localization.AtPrime p)
    have key : ∀ u v : A, algebraMap A (Localization.AtPrime p) v ∣
        algebraMap A (Localization.AtPrime p) u → ∃ s c : A, s ∉ p ∧ s * u = c * v := by
      rintro u v ⟨c, hc⟩
      obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
      refine ⟨s, x, s.2, ?_⟩
      apply IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
      rw [map_mul, map_mul, hc, mul_comm (algebraMap A _ (s : A)), mul_assoc,
        IsLocalization.mk'_spec]
      ring
    rcases ValuationRing.dvd_total (algebraMap A (Localization.AtPrime p) b)
      (algebraMap A _ a) with h | h
    · obtain ⟨s, c, hs, e⟩ := key a b h
      exact ⟨s, c, hs, Or.inl e⟩
    · obtain ⟨s, c, hs, e⟩ := key b a h
      exact ⟨s, c, hs, Or.inr e⟩

theorem exists_mul_mem_or_inv_mem [IsDedekindDomain A] [IsFractionRing A K] (p : Ideal A) [p.IsPrime] (x : K) :
    ∃ s : A, s ∉ p ∧ ((s : K) * x ∈ A ∨ (s : K) * x⁻¹ ∈ A) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
  have hbNe10 : (b : K) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
  obtain ⟨s, c, hs, e | e⟩ := exists_comparable_multiples p a b
  · refine ⟨s, hs, Or.inl ?_⟩
    have e' : (s : K) * a = c * b := congrArg Subtype.val e
    have : (s : K) * (algebraMap A K a / algebraMap A K b) = c := by
      change (s : K) * ((a : K) / (b : K)) = c
      field_simp
      linear_combination e'
    rw [this]; exact c.2
  · by_cases ha : (a : K) = 0
    · refine ⟨s, hs, Or.inl ?_⟩
      change (s : K) * ((a : K) / (b : K)) ∈ A
      rw [ha, zero_div, mul_zero]; exact A.zero_mem
    · refine ⟨s, hs, Or.inr ?_⟩
      have e' : (s : K) * b = c * a := congrArg Subtype.val e
      have : (s : K) * (algebraMap A K a / algebraMap A K b)⁻¹ = c := by
        change (s : K) * ((a : K) / (b : K))⁻¹ = c
        field_simp
        linear_combination e'
      rw [this]; exact c.2

theorem exists_denominator_outside_prime2 [IsDedekindDomain A] [IsFractionRing A K] (p : Ideal A) [hp : p.IsPrime]
    (C M : K → Prop) (hM : ∀ a : A, a ∈ p ↔ M a)
    (hmul : ∀ y c, M y → C c → M (y * c)) (c : K) (hc : C c) :
    ∃ s : A, s ∉ p ∧ (s : K) * c ∈ A := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  by_cases h0 : c = 0
  · exact ⟨1, h1, by rw [h0, mul_zero]; exact A.zero_mem⟩
  obtain ⟨s, hs, h | h⟩ := exists_mul_mem_or_inv_mem p c
  · exact ⟨s, hs, h⟩
  · obtain ⟨t, ht⟩ : ∃ t : A, (t : K) = s * c⁻¹ := ⟨⟨_, h⟩, rfl⟩
    by_cases htp : t ∈ p
    · exfalso; apply hs
      rw [hM] at htp ⊢
      have := hmul _ c htp hc
      convert this using 1
      rw [ht]; field_simp
    · refine ⟨t, htp, ?_⟩
      have : (t : K) * c = s := by rw [ht]; field_simp
      rw [this]; exact s.2

def localizationValuationSubring [IsDedekindDomain A] [IsFractionRing A K] (p : Ideal A) [hp : p.IsPrime] :
    ValuationSubring K where
  carrier := {x | ∃ s : A, s ∉ p ∧ (s : K) * x ∈ A}
  mul_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, hp.mul_notMem hs ht, ?_⟩
    have : ((s * t : A) : K) * (x * y) = ((s : K) * x) * ((t : K) * y) := by push_cast; ring
    rw [this]; exact A.mul_mem hx hy
  one_mem' := ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, by simp⟩
  add_mem' := by
    rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
    refine ⟨s * t, hp.mul_notMem hs ht, ?_⟩
    have : ((s * t : A) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
      push_cast; ring
    rw [this]; exact A.add_mem (A.mul_mem t.2 hx) (A.mul_mem s.2 hy)
  zero_mem' := ⟨1, (Ideal.ne_top_iff_one p).1 hp.ne_top, by simp [A.zero_mem]⟩
  neg_mem' := by
    rintro x ⟨s, hs, hx⟩
    exact ⟨s, hs, by rw [mul_neg]; exact A.neg_mem hx⟩
  mem_or_inv_mem' x := by
    obtain ⟨s, hs, h | h⟩ := exists_mul_mem_or_inv_mem p x
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩

def centre2 (W : ValuationSubring K) (h : (A : Set K) ⊆ W) : Ideal A where
  carrier := {a | W.valuation (a : K) < 1}
  add_mem' {a b} ha hb := by
    change W.valuation ((a : K) + b) < 1
    exact W.valuation.map_add_lt ha hb
  zero_mem' := by
    change W.valuation ((0 : A) : K) < 1
    simp
  smul_mem' c a ha := by
    change W.valuation ((c : K) * a) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (h c.2))) ha

theorem mem_centre_iff (W : ValuationSubring K) (h : (A : Set K) ⊆ W) (a : A) :
    a ∈ centre2 W h ↔ W.valuation (a : K) < 1 := Iff.rfl

theorem centre_isPrime (W : ValuationSubring K) (h : (A : Set K) ⊆ W) : (centre2 W h).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_centre_iff]
    simp
  · intro a b hab
    rw [mem_centre_iff] at hab ⊢
    rw [mem_centre_iff]
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    have ha := le_antisymm ((W.valuation_le_one_iff _).2 (h a.2)) hc.1
    have hb := le_antisymm ((W.valuation_le_one_iff _).2 (h b.2)) hc.2
    change W.valuation ((a : K) * b) < 1 at hab
    rw [map_mul, ha, hb, mul_one] at hab
    exact lt_irrefl _ hab

theorem mem_of_support_monomials_mem2 (W : ValuationSubring K) (h : (A : Set K) ⊆ W) (s : A)
    (hs : W.valuation (s : K) = 1) (x : K) (hx : (s : K) * x ∈ A) : x ∈ W := by
  rw [← W.valuation_le_one_iff]
  have := (W.valuation_le_one_iff _).2 (h hx)
  rwa [map_mul, hs, one_mul] at this

theorem exists_unit_mul_mem2 [IsDedekindDomain A] [IsFractionRing A K] (W : ValuationSubring K)
    (h : (A : Set K) ⊆ W) (f : K) (hf : f ∈ W) :
    ∃ s : A, W.valuation (s : K) = 1 ∧ (s : K) * f ∈ A := by
  have := centre_isPrime W h
  have hmul : ∀ y c : K, W.valuation y < 1 → c ∈ W → W.valuation (y * c) < 1 := by
    intro y c hy hc
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 hc)) hy
  obtain ⟨s, hs, e⟩ := exists_denominator_outside_prime2 (centre2 W h) (· ∈ W) (fun x => W.valuation x < 1)
    (fun a => Iff.rfl) hmul f hf
  exact ⟨s, le_antisymm ((W.valuation_le_one_iff _).2 (h s.2)) (not_lt.1 hs), e⟩

theorem le_of_valuation_lt_one_imp [IsDedekindDomain A] [IsFractionRing A K] (W₁ W₂ : ValuationSubring K)
    (h₁ : (A : Set K) ⊆ W₁) (h₂ : (A : Set K) ⊆ W₂)
    (hp : ∀ a : A, W₂.valuation (a : K) < 1 → W₁.valuation (a : K) < 1) : W₁ ≤ W₂ := by
  intro x hx
  obtain ⟨s, hs, e⟩ := exists_unit_mul_mem2 W₁ h₁ x hx
  have : W₂.valuation (s : K) = 1 := le_antisymm ((W₂.valuation_le_one_iff _).2 (h₂ s.2))
    (not_lt.1 fun hlt => by have := hp s hlt; rw [hs] at this; exact lt_irrefl _ this)
  exact mem_of_support_monomials_mem2 W₂ h₂ s this x e

theorem centre_ne_bot [IsDedekindDomain A] [IsFractionRing A K] (W : ValuationSubring K)
    (h : (A : Set K) ⊆ W) (hW : W ≠ ⊤) : centre2 W h ≠ ⊥ := by
  intro hb
  apply hW
  refine top_le_iff.1 (le_of_valuation_lt_one_imp ⊤ W (fun x _ => ValuationSubring.mem_top x) h fun a ha => ?_)
  have : a ∈ centre2 W h := ha
  rw [hb, Ideal.mem_bot] at this
  subst this
  simp

theorem isDiscreteValuationRing_of_ne_top [IsDedekindDomain A] [IsFractionRing A K] (W : ValuationSubring K)
    (h : (A : Set K) ⊆ W) (hW : W ≠ ⊤) : IsDiscreteValuationRing W := by
  have := centre_isPrime W h
  let : Algebra A W := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have : IsLocalization.AtPrime W (centre2 W h) := by
    refine (isLocalization_iff _ _).2 ⟨fun y => ?_, fun z => ?_, fun {x y} e => ⟨1, ?_⟩⟩
    · rw [W.valuation_eq_one_iff]
      exact le_antisymm ((W.valuation_le_one_iff _).2 (h y.1.2)) (not_lt.1 y.2)
    · obtain ⟨s, hs, e⟩ := exists_unit_mul_mem2 W h z z.2
      refine ⟨(⟨_, e⟩, ⟨s, fun hm => ?_⟩), ?_⟩
      · have hm' : W.valuation (s : K) < 1 := hm
        rw [hs] at hm'
        exact lt_irrefl _ hm'
      · apply Subtype.ext
        change (z : K) * s = s * z
        ring
    · have e' := congrArg Subtype.val e
      have : x = y := Subtype.ext e'
      rw [this]
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A
    (centre_ne_bot W h hW) W

theorem isCoatom_of_ne_top [IsDedekindDomain A] [IsFractionRing A K] (W : ValuationSubring K)
    (h : (A : Set K) ⊆ W) (hW : W ≠ ⊤) : IsCoatom W := by
  refine ⟨hW, fun W' hlt => ?_⟩
  by_contra hW'
  have h' : (A : Set K) ⊆ W' := h.trans hlt.le
  have hsub : centre2 W' h' ≤ centre2 W h := by
    intro a ha
    rw [mem_centre_iff] at ha ⊢
    by_contra hn
    have h1 : W.valuation (a : K) = 1 :=
      le_antisymm ((W.valuation_le_one_iff _).2 (h a.2)) (not_lt.1 hn)
    have ha0 : (a : K) ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hinv : (a : K)⁻¹ ∈ W := by rw [← W.valuation_le_one_iff, map_inv₀, h1, inv_one]
    have hle := (W'.valuation_le_one_iff _).2 (hlt.le hinv)
    have : W'.valuation ((a : K) * (a : K)⁻¹) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hle) ha
    rw [mul_inv_cancel₀ ha0, map_one] at this
    exact lt_irrefl _ this
  have := centre_isPrime W' h'
  have hmax := (centre_isPrime W' h').isMaximal (centre_ne_bot W' h' hW')
  have heq := hmax.eq_of_le (centre_isPrime W h).ne_top hsub
  have hle : W' ≤ W := le_of_valuation_lt_one_imp W' W h' h fun a ha => by
    rw [← mem_centre_iff W h, ← heq] at ha
    exact ha
  exact absurd hlt (not_lt_of_ge hle)

theorem finite_pairs [IsDedekindDomain A] [IsFractionRing A K] (f : K) :
    {W : ValuationSubring K | (A : Set K) ⊆ W ∧ f ∉ W}.Finite := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A f
  have hbNe10 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hKAux : (b : K) ≠ 0 := fun e => hbNe10 (Subtype.ext e)
  let g : ValuationSubring K → Set A := fun W => {x : A | W.valuation (x : K) < 1}
  refine Set.Finite.of_finite_image (f := g) ?_ ?_
  · refine ((Ideal.finite_factors (I := Ideal.span {b}) ?_).image
      fun v : IsDedekindDomain.HeightOneSpectrum A => (v.asIdeal : Set A)).subset ?_
    · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact hbNe10
    · rintro _ ⟨W, ⟨hA, hf⟩, rfl⟩
      have hW : W ≠ ⊤ := fun e => hf (e ▸ ValuationSubring.mem_top _)
      refine ⟨⟨centre2 W hA, centre_isPrime W hA, centre_ne_bot W hA hW⟩, ?_, rfl⟩
      change centre2 W hA ∣ Ideal.span {b}
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, mem_centre_iff]
      by_contra hn
      apply hf
      have h1 : W.valuation (b : K) = 1 :=
        le_antisymm ((W.valuation_le_one_iff _).2 (hA b.2)) (not_lt.1 hn)
      apply mem_of_support_monomials_mem2 W hA b h1
      change (b : K) * ((a : K) / (b : K)) ∈ A
      rw [show (b : K) * ((a : K) / (b : K)) = a by field_simp]
      exact a.2
  · rintro W₁ ⟨h₁, -⟩ W₂ ⟨h₂, -⟩ e
    apply le_antisymm
    · refine le_of_valuation_lt_one_imp W₁ W₂ h₁ h₂ fun a ha => ?_
      have : a ∈ g W₂ := ha
      rw [← e] at this
      exact this
    · refine le_of_valuation_lt_one_imp W₂ W₁ h₂ h₁ fun a ha => ?_
      have : a ∈ g W₁ := ha
      rw [e] at this
      exact this

theorem mem_of_forall_valuationSubring [IsDedekindDomain A] [IsFractionRing A K] (C : Subring K) (hAC : A ≤ C) (f : K)
    (hf : ∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) : f ∈ C := by
  let J : Ideal C :=
    { carrier := {c | (c : K) * f ∈ C}
      add_mem' := fun {x y} hx hy => by
        change ((x : K) + y) * f ∈ C
        rw [add_mul]
        exact C.add_mem hx hy
      zero_mem' := by
        change ((0 : C) : K) * f ∈ C
        simp [C.zero_mem]
      smul_mem' := fun c x hx => by
        change ((c : K) * x) * f ∈ C
        rw [mul_assoc]
        exact C.mul_mem c.2 hx }
  by_cases hIndexJ : J = ⊤
  · have : (1 : C) ∈ J := hIndexJ ▸ Submodule.mem_top
    change ((1 : C) : K) * f ∈ C at this
    simpa using this
  obtain ⟨m, hm, hJ4⟩ := Ideal.exists_le_maximal J hIndexJ
  have := hm.isPrime
  let p : Ideal A := m.comap (Subring.inclusion hAC)
  have hsub : (C : Set K) ⊆ localizationValuationSubring p := by
    intro c hc
    exact exists_denominator_outside_prime2 p (· ∈ C) (fun x => ∃ hx : x ∈ C, (⟨x, hx⟩ : C) ∈ m)
      (fun a => ⟨fun ha => ⟨hAC a.2, ha⟩, fun ⟨_, ha⟩ => ha⟩)
      (fun y c ⟨hy, hMean⟩ hc => ⟨C.mul_mem hy hc, m.mul_mem_right ⟨c, hc⟩ hMean⟩) c hc
  have hfv : f ∈ localizationValuationSubring p := hf _ hsub
  obtain ⟨s, hs, e⟩ := hfv
  exfalso
  apply hs
  change Subring.inclusion hAC s ∈ m
  apply hJ4
  change (s : K) * f ∈ C
  exact hAC e

end dedekind_valuation_dictionary

theorem dedekind_valuation_dictionary : DedekindOverringProperties := by
  intro K _ A hD hF
  refine ⟨fun C hAC f hf => dedekind_valuation_dictionary.mem_of_forall_valuationSubring C hAC f hf, dedekind_valuation_dictionary.finite_pairs,
    fun W h => ⟨fun f hf => ?_, fun hW =>
      ⟨dedekind_valuation_dictionary.isDiscreteValuationRing_of_ne_top W h hW, dedekind_valuation_dictionary.isCoatom_of_ne_top W h hW⟩⟩⟩
  obtain ⟨s, hs, e⟩ := dedekind_valuation_dictionary.exists_unit_mul_mem2 W h f hf
  exact ⟨s, s.2, hs, e⟩

end ArithmeticCore.SmoothCurveData
