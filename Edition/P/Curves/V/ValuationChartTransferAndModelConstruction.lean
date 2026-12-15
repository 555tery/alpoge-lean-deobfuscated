/- Reading edition
Transfers membership and unit conditions between valuation subrings agreeing on a chart,
finds valuations centered at minimal primes over the maximal ideal, and assembles the
model construction input.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace model_construction_input_holds

open IsLocalRing Polynomial


theorem transfer {M : ImportedModel} {W W' : ValuationSubring M.K} {c c' : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.toImportedCharts) (hc' : c' ∈ M.toImportedCharts) (hW : (c.1 : Set M.K) ⊆ W)
    (hW' : (c.1 : Set M.K) ⊆ W') (hAgreement : ∀ b ∈ c.1, W.valuation b < 1 ↔ W'.valuation b < 1)
    (h' : (c'.1 : Set M.K) ⊆ W') (y : M.K) (hy : y ∈ c'.1) :
    y ∈ W ∧ (W.valuation y = 1 ↔ W'.valuation y = 1) := by
  obtain ⟨s, hs, hs1, hsy⟩ := M.atlas.separated W' c hc c' hc' hW' h' y hy
  have hsAux3 : W.valuation s = 1 := by
    rcases ((W.valuation_le_one_iff s).2 (hW hs)).lt_or_eq with h | h
    · exact absurd ((hAgreement s hs).1 h) (by rw [hs1]; exact lt_irrefl 1)
    · exact h
  have hValLe9 : W.valuation (s * y) ≤ 1 := (W.valuation_le_one_iff _).2 (hW hsy)
  rw [map_mul, hsAux3, one_mul] at hValLe9
  have hy' : W'.valuation y ≤ 1 := (W'.valuation_le_one_iff _).2 (h' hy)
  have key := hAgreement (s * y) hsy
  rw [map_mul, map_mul, hsAux3, hs1, one_mul, one_mul] at key
  refine ⟨(W.valuation_le_one_iff _).1 hValLe9, ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · rcases hy'.lt_or_eq with h2 | h2
    · exact absurd (key.2 h2) (by rw [h1]; exact lt_irrefl 1)
    · exact h2
  · rcases hValLe9.lt_or_eq with h2 | h2
    · exact absurd (key.1 h2) (by rw [h1]; exact lt_irrefl 1)
    · exact h2

theorem dominates_of_agreeing_chart {M : ImportedModel} {Γ : RelativeHeightBounds M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : IsComponentGerm Γ Q A) {W W' : ValuationSubring M.K} (hExtension14 : InvClosedOnUnits W' (A : Set M.K))
    {c : Subalgebra M.O M.K × M.K} (hc : c ∈ M.toImportedCharts) (hW : (c.1 : Set M.K) ⊆ W)
    (hW' : (c.1 : Set M.K) ⊆ W') (hAgreement : ∀ b ∈ c.1, W.valuation b < 1 ↔ W'.valuation b < 1) :
    InvClosedOnUnits W (A : Set M.K) := by
  obtain ⟨c', hc', hle, hloc⟩ := hA.chart2
  have h' : (c'.1 : Set M.K) ⊆ W' := fun y hy => hExtension14.1 (hle hy)
  have hT := transfer hc hc' hW hW' hAgreement h'
  have key : ∀ f ∈ A, W.valuation f ≤ 1 ∧ (W.valuation f = 1 → W'.valuation f = 1) := by
    intro f hf
    obtain ⟨s, hs, hs0, hInvMem2, hMulEvalBound⟩ := hloc f hf
    have hSupport7 : W'.valuation s = 1 :=
      (W'.valuation_eq_one_iff ⟨s, hExtension14.1 (hle hs)⟩).1
        (IsUnit.of_mul_eq_one ⟨s⁻¹, hExtension14.1 hInvMem2⟩ (Subtype.ext (by simp [hs0])))
    have hValS : W.valuation s = 1 := (hT s hs).2.2 hSupport7
    obtain ⟨hMemW6, hValW2⟩ := hT (s * f) hMulEvalBound
    have hvf : W.valuation (s * f) = W.valuation f := by rw [map_mul, hValS, one_mul]
    have hValMul3 : W'.valuation (s * f) = W'.valuation f := by rw [map_mul, hSupport7, one_mul]
    refine ⟨?_, fun h1 => ?_⟩
    · rw [← hvf]; exact (W.valuation_le_one_iff _).2 hMemW6
    · rw [← hValMul3]; exact hValW2.1 (by rw [hvf]; exact h1)
  exact ⟨fun f hf => (W.valuation_le_one_iff f).1 (key f hf).1,
    fun f hf h1 => hExtension14.2 f hf ((key f hf).2 h1)⟩


theorem coeff_mem_maximalIdeal_of_aeval_mem {M : ImportedModel} (B : Subalgebra M.O M.K) (p : Ideal B)
    (hp : p ∈ (Ideal.map (algebraMap M.O B) (maximalIdeal M.O)).minimalPrimes) (z : B)
    (het : (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.Etale)
    (h : M.O[X]) (hh : aeval z h ∈ p) (n : ℕ) : h.coeff n ∈ maximalIdeal M.O := by
  let _ : Algebra M.O[X] B := (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.toAlgebra
  have : Module.Flat M.O[X] B := (RingHom.Etale.iff_flat_and_formallyUnramified.1 het).1
  have : Algebra.HasGoingDown M.O[X] B := Algebra.HasGoingDown.of_flat
  have : (Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O)).IsPrime :=
    Ideal.isPrime_map_C_of_isPrime
  have : p.IsPrime := hp.1.1
  have hCSpec : ∀ a, algebraMap M.O[X] B (C a) = algebraMap M.O B a := fun a => aeval_C z a
  have hle : Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O) ≤ p.under M.O[X] := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show algebraMap M.O[X] B (C a) ∈ p
    rw [hCSpec]
    exact hp.1.2 (Ideal.mem_map_of_mem _ ha)
  have heq : Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O) = p.under M.O[X] := by
    by_contra hNonzero
    obtain ⟨P, hPp, hP, hlo⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt p (lt_of_le_of_ne hle hNonzero)
    have hIP : Ideal.map (algebraMap M.O B) (maximalIdeal M.O) ≤ P := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have h1 : C a ∈ P.under M.O[X] := by
        rw [← hlo.over]; exact Ideal.mem_map_of_mem _ ha
      show algebraMap M.O B a ∈ P
      rw [← hCSpec]; exact h1
    have hpP : p ≤ P := hp.2 ⟨hP, hIP⟩ hPp
    apply hNonzero
    rw [hlo.over, le_antisymm hPp hpP]
  have : h ∈ p.under M.O[X] := hh
  rw [← heq] at this
  exact Ideal.mem_map_C_iff.1 this n

theorem exists_valuationSubring_dominating {K : Type} [Field K] (A : Subring K) (p : Ideal A) [p.IsPrime] :
    ∃ V' : ValuationSubring K, (∀ y ∈ A, y ∈ V') ∧ ∀ y : A, V'.valuation y.1 < 1 ↔ y ∈ p := by
  obtain ⟨V', hle, hloc⟩ := (LocalSubring.ofPrime A p).exists_le_valuationSubring
  have hB : ∀ y ∈ A, y ∈ V' := fun y hy => hle (LocalSubring.le_ofPrime A p hy)
  refine ⟨V', hB, fun y => ?_⟩
  rw [← not_iff_not]
  have h1 : ¬ V'.valuation y.1 < 1 ↔ IsUnit (⟨y.1, hB _ y.2⟩ : V') := by
    rw [V'.valuation_eq_one_iff]
    exact ⟨fun h => le_antisymm (V'.valuation_le_one _) (not_lt.1 h), fun h => by
      rw [show V'.valuation y.1 = 1 from h]; exact lt_irrefl 1⟩
  rw [h1, ← Ideal.mem_primeCompl_iff,
    ← IsLocalization.AtPrime.isUnit_to_map_iff (LocalSubring.ofPrime A p).toSubring p y]
  constructor
  · intro hu
    exact hloc.map_nonunit _ hu
  · intro hu
    exact hu.map (Subring.inclusion hle)

def target_matches {R K : Type} [CommRing R] [Field K] [Algebra R K] (B : Subalgebra R K) :
    B.toSubring →+* B := RingHom.id B

theorem exists_relative_bounds_over_minimal_prime (M : ImportedModel) (c : Subalgebra M.O M.K × M.K) (hc : c ∈ M.toImportedCharts)
    (p : Ideal c.1) (hp : p ∈ (Ideal.map (algebraMap M.O c.1) (maximalIdeal M.O)).minimalPrimes) :
    ∃ Γ' : RelativeHeightBounds M, (∀ y ∈ c.1, y ∈ Γ'.V) ∧ ∀ y : c.1, Γ'.V.valuation y.1 < 1 → y ∈ p := by
  obtain ⟨_, hz, het⟩ := M.atlas.chart2 c hc
  have : p.IsPrime := hp.1.1
  have : (p.comap (target_matches c.1)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨V', hB, hVal2⟩ := exists_valuationSubring_dominating c.1.toSubring (p.comap (target_matches c.1))
  have hEvalApply : ∀ y : c.1, V'.valuation y.1 < 1 ↔ y ∈ p := fun y => hVal2 y
  let φ : M.O →+* V' :=
    (algebraMap M.O M.K).codRestrict V' (fun a => hB _ (c.1.algebraMap_mem a))
  have hφ : IsLocalHom φ := ⟨fun a ha => by
    by_contra hna
    have hp' : algebraMap M.O c.1 a ∈ p :=
      hp.1.2 (Ideal.mem_map_of_mem _ ((mem_maximalIdeal a).2 hna))
    have h1 := (hEvalApply (algebraMap M.O c.1 a)).2 hp'
    have h2 := (V'.valuation_eq_one_iff (φ a)).1 ha
    exact absurd h2 (ne_of_lt h1)⟩
  let _ : Algebra M.residueField4 (ResidueField V') := (ResidueField.map φ).toAlgebra
  let x : V' := ⟨c.2, hB _ hz⟩
  have hTrans3 : Transcendental M.residueField4 (residue V' x) := by
    rintro ⟨q, hqPos2, hq⟩
    obtain ⟨h, rfl⟩ := Polynomial.map_surjective (residue M.O) residue_surjective q
    let ι : c.1 →+* V' := (c.1.val.toRingHom).codRestrict V' (fun y => hB _ y.2)
    have e : ((aeval (residue V' x)).toRingHom.comp (mapRingHom (residue M.O)) :
        M.O[X] →+* ResidueField V') =
        (residue V').comp (ι.comp (aeval (⟨c.2, hz⟩ : c.1)).toRingHom) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · show aeval (residue V' x) (Polynomial.map (residue M.O) (C a)) =
          residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) (C a)))
        rw [Polynomial.map_C, aeval_C, aeval_C]
        show ResidueField.map φ (residue M.O a) = _
        rw [ResidueField.map_residue]
        rfl
      · show aeval (residue V' x) (Polynomial.map (residue M.O) Polynomial.X) =
          residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) Polynomial.X))
        rw [Polynomial.map_X, aeval_X, aeval_X]
        rfl
    have h2 : residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) h)) = 0 :=
      (RingHom.congr_fun e h).symm.trans hq
    rw [residue_eq_zero_iff, V'.valuation_lt_one_iff] at h2
    have h3 := coeff_mem_maximalIdeal_of_aeval_mem c.1 p hp _ het h ((hEvalApply (aeval (⟨c.2, hz⟩ : c.1) h)).1 h2)
    apply hqPos2
    ext n
    rw [coeff_map, coeff_zero, residue_eq_zero_iff]
    exact h3 n
  let Γ' : RelativeHeightBounds M :=
    { V := V'
      L := ResidueField V'
      ρ := residue V'
      surjective_to_field := residue_surjective
      base := fun a => hB _ (c.1.algebraMap_mem a)
      const := fun a => (ResidueField.map_residue φ a).symm
      generic2 := ⟨c, hc, fun y hy => hB y hy, x, rfl, hTrans3⟩ }
  exact ⟨Γ', hB, fun y hy => (hEvalApply y).1 hy⟩

end model_construction_input_holds

theorem model_construction_input_holds : ModelConstructionInput := by
  intro b M Γ W hW
  obtain ⟨c, hc, hCoeff4⟩ := M.atlas.cover W hW.1
  let incl2 : c.1 →+* W := (c.1.val.toRingHom).codRestrict W (fun y => hCoeff4 y.2)
  let m : Ideal c.1 := (IsLocalRing.maximalIdeal W).comap incl2
  have hm : ∀ y : c.1, y ∈ m ↔ W.valuation y.1 < 1 := fun y => W.valuation_lt_one_iff (incl2 y)
  have : m.IsPrime := Ideal.comap_isPrime _ _
  have hIm : Ideal.map (algebraMap M.O c.1) (IsLocalRing.maximalIdeal M.O) ≤ m := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact (hm (algebraMap M.O c.1 a)).2 (hW.2 a ha)
  obtain ⟨p, hp, hpPow⟩ := Ideal.exists_minimalPrimes_le hIm
  obtain ⟨Γ', hB', hEvalApply⟩ := model_construction_input_holds.exists_relative_bounds_over_minimal_prime M c hc p hp
  have hV : Γ.V = Γ'.V := b.hSpaceEq M Γ Γ'
  have hBRel2 : ∀ y ∈ c.1, y ∈ Γ.V := fun y hy => by rw [hV]; exact hB' y hy
  have hVW : ∀ y : c.1, Γ.V.valuation y.1 < 1 → W.valuation y.1 < 1 := fun y hy =>
    (hm y).1 (hpPow (hEvalApply y (by rw [← hV]; exact hy)))
  have hunit : ∀ y : c.1, ¬ W.valuation y.1 < 1 → Γ.V.valuation y.1 = 1 := fun y hy =>
    le_antisymm ((Γ.V.valuation_le_one_iff _).2 (hBRel2 _ y.2))
      (not_lt.1 (fun h => hy (hVW y h)))
  let m' : Ideal c.1.toSubring := m.comap (model_construction_input_holds.target_matches c.1)
  have : m'.IsPrime := Ideal.comap_isPrime _ _
  let hRNonneg3 := LocalSubring.ofPrime c.1.toSubring m'
  have hSubV : ∀ x : hRNonneg3.toSubring, x.1 ∈ Γ.V := by
    intro x
    obtain ⟨⟨y, s⟩, hBoundE2⟩ := IsLocalization.surj m'.primeCompl x
    have e : x.1 * (s : c.1.toSubring).1 = y.1 := congrArg Subtype.val hBoundE2
    have hs : ¬ W.valuation (s : c.1.toSubring).1 < 1 := fun h => s.2 ((hm _).2 h)
    have hSetMem := hunit ⟨_, (s : c.1.toSubring).2⟩ hs
    have hy := (Γ.V.valuation_le_one_iff _).2 (hBRel2 _ y.2)
    rw [← e, map_mul, hSetMem, mul_one] at hy
    exact (Γ.V.valuation_le_one_iff _).1 hy
  let incl : hRNonneg3.toSubring →+* Γ.V := (hRNonneg3.toSubring.subtype).codRestrict Γ.V hSubV
  let ρ' : hRNonneg3.toSubring →+* Γ.L := Γ.ρ.comp incl
  obtain ⟨Q, hQBound3, hQSpec22⟩ := (LocalSubring.range ρ').exists_le_valuationSubring
  have hmem : ∀ x, ρ' x ∈ (LocalSubring.range ρ').toSubring := fun x => by
    rw [LocalSubring.range_toSubring]; exact RingHom.mem_range_self ρ' x
  let j : hRNonneg3.toSubring →+* (LocalSubring.range ρ').toSubring := ρ'.codRestrict _ hmem
  have hj : Function.Surjective j := by
    rintro ⟨u, hu⟩
    rw [LocalSubring.range_toSubring] at hu
    obtain ⟨x, rfl⟩ := hu
    exact ⟨x, rfl⟩
  have hLocalHom : IsLocalHom j := IsLocalHom.of_surjective j hj
  let hRAuxiliary : c.1 → hRNonneg3.toSubring := fun y => algebraMap c.1.toSubring hRNonneg3.toSubring ⟨y.1, y.2⟩
  have hIsUnit6 : ∀ y : c.1, IsUnit (hRAuxiliary y) ↔ ¬ W.valuation y.1 < 1 := fun y =>
    (IsLocalization.AtPrime.isUnit_to_map_iff hRNonneg3.toSubring m' (⟨y.1, y.2⟩ : c.1.toSubring)).trans
      (Ideal.mem_primeCompl_iff.trans (not_congr (hm y)))
  have hQLower : ∀ y : c.1, Γ.ρ ⟨y.1, hBRel2 _ y.2⟩ ∈ Q := fun y => hQBound3 (j (hRAuxiliary y)).2
  have hRhoMem8 : ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f ∈ Q := fun f hf => hQLower ⟨f.1, hf⟩
  have hQBound : ∀ y : c.1, Q.valuation (Γ.ρ ⟨y.1, hBRel2 _ y.2⟩) = 1 ↔ ¬ W.valuation y.1 < 1 := by
    intro y
    rw [← Q.valuation_eq_one_iff ⟨_, hQLower y⟩, ← hIsUnit6 y]
    constructor
    · intro hu
      exact hLocalHom.map_nonunit _ (hQSpec22.map_nonunit _ hu)
    · intro hu
      exact (hu.map j).map (Subring.inclusion hQBound3)
  obtain ⟨-, W'', -, hNextScale⟩ := b.hEstimates3 M.K Γ.L Γ.V Γ.ρ Q Γ.surjective_to_field
  have hOpenAux3 : Over M.residueField4 Q := by
    intro a
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
    rw [← Γ.const a]
    exact hRhoMem8 _ (c.1.algebraMap_mem a)
  obtain ⟨A, hA⟩ := b.hBaseInput9 M Γ Q hOpenAux3
  have hDominates2 : InvClosedOnUnits W'' (A : Set M.K) := by
    refine ⟨fun x hx => (hNextScale ⟨x, hA.le hx⟩).1.2 ?_, fun x hx h1 =>
      hA.unit ⟨x, hA.le hx⟩ hx ((hNextScale _).2.1 h1)⟩
    rw [← SetLike.mem_coe, ← hA.image]
    exact ⟨_, hx, rfl⟩
  have hCSub4 : (c.1 : Set M.K) ⊆ W'' := fun y hy => (hNextScale ⟨y, hBRel2 y hy⟩).1.2 (hRhoMem8 _ hy)
  have hAgreement : ∀ y ∈ c.1, W.valuation y < 1 ↔ W''.valuation y < 1 := by
    intro y hy
    have h1 := (hNextScale ⟨y, hBRel2 y hy⟩).2
    have h2 := hQBound ⟨y, hy⟩
    have h3 : W''.valuation y ≤ 1 := (W''.valuation_le_one_iff _).2 (hCSub4 hy)
    constructor
    · intro h
      rcases h3.lt_or_eq with h4 | h4
      · exact h4
      · exact absurd h (h2.1 (h1.1 h4))
    · intro h
      by_contra h5
      exact (ne_of_lt h) (h1.2 (h2.2 h5))
  exact ⟨Q, A, hA, model_construction_input_holds.dominates_of_agreeing_chart hA hDominates2 hc hCoeff4 hCSub4 hAgreement⟩

end ArithmeticCore.SmoothCurveData
