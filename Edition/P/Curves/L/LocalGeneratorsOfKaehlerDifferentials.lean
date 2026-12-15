/- Reading edition
Extends differential divisibility from algebra generators through localization and obtains
a nonzero differential generating the differentials of a valuation ring.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



namespace local_differential_generators
open MilnorWood2 Module KaehlerDifferential PiTensorProduct IntermediateField
open scoped TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem separating_of_differential_ne_zero [PerfectField k]
    (hfin : ∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) (t : K)
    (ht : Function.Bijective fun s : K => s • D k K t) (z : K) (hz : D k K z ≠ 0) :
    IsSeparatingTranscendental k z := by
  have hStepError : Transcendental k z := by
    intro halg
    have hint := halg.isIntegral
    have hsep : (minpoly k z).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    have h1 := (D k K).map_aeval (minpoly k z) z
    rw [minpoly.aeval, map_zero] at h1
    exact hz ((smul_eq_zero.mp h1.symm).resolve_left
      (hsep.aeval_derivative_ne_zero (minpoly.aeval k z)))
  refine ⟨hStepError, ?_⟩
  have := hfin z hStepError
  obtain ⟨c, hc⟩ := ht.2 (D k K z)
  simp only at hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hz hc.symm
  have hz' : D k⟮z⟯ K z = 0 := by
    exact (D k⟮z⟯ K).map_algebraMap (⟨z, mem_adjoin_simple_self k z⟩ : k⟮z⟯)
  have hZeroTerm : ∀ ω : Ω[K⁄k⟮z⟯], ω = 0 := by
    intro ω
    obtain ⟨η, rfl⟩ := KaehlerDifferential.map_surjective k k⟮z⟯ K ω
    obtain ⟨s, rfl⟩ := ht.2 η
    have : s • D k K t = (s * c⁻¹) • D k K z := by
      rw [← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    simp only
    rw [this, LinearMap.map_smul, KaehlerDifferential.map_D, Algebra.algebraMap_self_apply, hz',
      smul_zero]
  have : Subsingleton Ω[K⁄k⟮z⟯] := ⟨fun a b => by rw [hZeroTerm a, hZeroTerm b]⟩
  have : Algebra.FormallyUnramified k⟮z⟯ K := Algebra.FormallyUnramified.mk inferInstance
  exact Algebra.FormallyUnramified.isSeparable k⟮z⟯ K

theorem differential_span_of_generators (A : Subalgebra k K) (W : ValuationSubring K)
    (hAAux4 : (A : Set K) ⊆ W) (ω : Ω[K⁄k]) (s : Set A) (hs : Algebra.adjoin k s = ⊤)
    (hg : ∀ g ∈ s, ∃ a ∈ W, D k K (g : K) = a • ω) (x : A) :
    ∃ a ∈ W, D k K (x : K) = a • ω := by
  have hx : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hg x hx
  | algebraMap r => exact ⟨0, W.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [Subalgebra.coe_add, map_add, hxa, hyb, add_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨(x : K) * b + (y : K) * a,
      add_mem (mul_mem (hAAux4 x.2) hb) (mul_mem (hAAux4 y.2) ha), ?_⟩
    rw [Subalgebra.coe_mul, Derivation.leibniz, hxa, hyb, smul_smul, smul_smul, add_smul]

theorem differential_span_of_localization (A : Subalgebra k K) (W : ValuationSubring K) (ω : Ω[K⁄k])
    (hOBound : ∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A)
    (hA : ∀ x ∈ A, ∃ a ∈ W, D k K x = a • ω) (u : K) (hu : u ∈ W) :
    ∃ a ∈ W, D k K u = a • ω := by
  obtain ⟨s, hs, hWitness, hsu⟩ := hOBound u hu
  obtain ⟨a, ha, h1⟩ := hA _ hsu
  obtain ⟨b, hb, h2⟩ := hA _ hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hWitness
  have hInvMem2 : s⁻¹ ∈ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, hWitness, inv_one]
  refine ⟨s⁻¹ * (a - u * b), mul_mem hInvMem2 (sub_mem ha (mul_mem hu hb)), ?_⟩
  rw [Derivation.leibniz, h2] at h1
  have h3 : s • D k K u = (a - u * b) • ω := by
    rw [sub_smul, ← h1, smul_smul]
    abel
  calc D k K u = s⁻¹ • s • D k K u := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
    _ = _ := by rw [h3, smul_smul]

end local_differential_generators

namespace local_differential_generators
open MilnorWood2 Module KaehlerDifferential PiTensorProduct IntermediateField
open scoped TensorProduct

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_generating_elements (t : K) (ht : Function.Bijective fun s : K => s • D k K t)
    (A : Subalgebra k K) (W : ValuationSubring K) (hA : IsAffineDedekindModel A) (hAAux4 : (A : Set K) ⊆ W)
    (hOBound : ∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) :
    ∃ z ∈ A, D k K z ≠ 0 ∧ ∀ u ∈ W, ∃ a ∈ W, D k K u = a • D k K z := by
  have hDNe : D k K t ≠ 0 := fun h => one_ne_zero (ht.1
    (show (1 : K) • D k K t = (0 : K) • D k K t by rw [h, smul_zero, smul_zero]))
  choose c hc using fun u : K => ht.2 (D k K u)
  simp only at hc
  have := hA.finiteType
  have := hA.fraction
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  by_cases hex : ∃ g ∈ s, c (g : K) ≠ 0
  · obtain ⟨hStepAux5, hg0, hNonzero⟩ := hex
    obtain ⟨i, his, hmax⟩ :=
      s.exists_max_image (fun g : A => W.valuation (c (g : K))) ⟨hStepAux5, hg0⟩
    have hci : c (i : K) ≠ 0 := by
      intro h0
      have := hmax hStepAux5 hg0
      simp only [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
      exact hNonzero this
    refine ⟨i, i.2, by rw [← hc]; exact smul_ne_zero hci hDNe, ?_⟩
    refine differential_span_of_localization A W _ hOBound (fun x hx => ?_)
    refine differential_span_of_generators A W hAAux4 (D k K (i : K)) (s : Set A) hs (fun g hg => ?_) ⟨x, hx⟩
    refine ⟨c g / c i, ?_, ?_⟩
    · rw [← W.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax g hg) zero_le
    · rw [← hc g, ← hc i, smul_smul, div_mul_cancel₀ _ hci]
  · push Not at hex
    have h0 := differential_span_of_generators A W hAAux4 0 (s : Set A) hs
      (fun g hg => ⟨0, W.zero_mem, by rw [← hc, hex g hg, zero_smul, smul_zero]⟩)
    exfalso
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := A) t
    have hy0 : (y : K) ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero hy (Subtype.ext h)
    have hx0 : D k K (x : K) = 0 := by
      obtain ⟨a, -, ha⟩ := h0 x
      rw [ha, smul_zero]
    have hValNeZero : D k K (y : K) = 0 := by
      obtain ⟨a, -, ha⟩ := h0 y
      rw [ha, smul_zero]
    have htLift : t * (y : K) = x := by
      rw [← hxy]
      exact div_mul_cancel₀ _ hy0
    have := congrArg (D k K) htLift
    rw [Derivation.leibniz, hValNeZero, hx0, smul_zero, zero_add] at this
    exact hDNe ((smul_eq_zero.mp this).resolve_left hy0)

end local_differential_generators

theorem local_differential_generators : LocalDifferentialGenerators := by
  intro G PowerOfTwoConstraints k K _ _ _ _ hK A W hA hAAux4
  obtain ⟨hfin, ⟨t, ht⟩, hbij⟩ := G.hExtension12 k K hK
  have hOBound := ((G.hNormalize4 K A.toSubring hA.isDedekind hA.fraction).2.2 W hAAux4).1
  obtain ⟨z, hAnalyticAux, hZero, hz⟩ := local_differential_generators.exists_generating_elements t (hbij t ht) A W hA hAAux4 hOBound
  have hsep := local_differential_generators.separating_of_differential_ne_zero hfin t (hbij t ht) z hZero
  refine ⟨z, hAnalyticAux, hsep, fun m s => ?_⟩
  obtain ⟨hb, hProdBound⟩ := PowerOfTwoConstraints k K hK z m hsep
  constructor
  · intro hmem
    have key : ∀ ω ∈ pluriformsOn2 k m (W : Set K),
        ∃ w ∈ W, ω = w • power2 k m (KaehlerDifferential.D k K z) := by
      intro ω hω
      induction hω using Submodule.span_induction with
      | mem ω hω =>
        obtain ⟨c, hc, u, hu, rfl⟩ := hω
        choose a ha hau using fun i => hz (u i) (hu i)
        refine ⟨c * ∏ i, a i, mul_mem hc (prod_mem fun i _ => ha i), ?_⟩
        rw [show (fun i => KaehlerDifferential.D k K (u i)) =
          fun i => a i • KaehlerDifferential.D k K z from funext hau, hProdBound, smul_smul]
      | zero => exact ⟨0, W.zero_mem, (zero_smul _ _).symm⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb', rfl⟩ := hy
        exact ⟨a + b, add_mem ha hb', (add_smul _ _ _).symm⟩
      | smul r x _ hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        refine ⟨algebraMap k K r * a, mul_mem (hAAux4 (A.algebraMap_mem r)) ha, ?_⟩
        rw [← smul_smul, algebraMap_smul]
    obtain ⟨w, hw, he⟩ := key _ hmem
    have hSwap : s = w := hb.1 he
    exact hSwap ▸ hw
  · intro hs
    exact Submodule.subset_span ⟨s, hs, fun _ => z, fun _ => hAAux4 hAnalyticAux, rfl⟩

end ArithmeticCore.SmoothCurveData
