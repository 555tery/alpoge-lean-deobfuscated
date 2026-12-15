/- Reading edition
Characterizes Laurent expansions of pluriforms regular away from specified valuations
using products of derivatives, local denominator clearing and separation of valuation
rings.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



namespace polar_expansion_of_regularity
open MilnorWood2 KaehlerDifferential PiTensorProduct
open scoped LaurentSeries TensorProduct

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem smul_mem_pluriforms_on {m : ℕ} (W : ValuationSubring K) {w : K} (hw : w ∈ W) {ω : ⨂[K]^m Ω[K⁄F]}
    (h : ω ∈ pluriformsOn2 F m (W : Set K)) : w • ω ∈ pluriformsOn2 F m (W : Set K) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [smul_smul]
    exact Submodule.subset_span ⟨w * c, mul_mem hw hc, u, hu, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

theorem smul_power_D_mem_pluriforms_on_top (m : ℕ) (t s : K) :
    s • power2 F m (D F K t) ∈ pluriformsOn2 F m ((⊤ : ValuationSubring K) : Set K) :=
  Submodule.subset_span
    ⟨s, ValuationSubring.mem_top _, fun _ => t, fun _ => ValuationSubring.mem_top _, rfl⟩

theorem inv_mem_of_valuation_eq_one2 (W : ValuationSubring K) {x : K} (h : W.valuation x = 1) : x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, h, inv_one]

theorem valuation_eq_one_of_mem_and_inv_mem (W : ValuationSubring K) {x : K} (hx : x ∈ W) (hx' : x⁻¹ ∈ W)
    (h0 : x ≠ 0) :
    W.valuation x = 1 :=
  (W.valuation_eq_one_iff ⟨x, hx⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hx'⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩)

theorem valuation_algebraMap_eq_one4 (W : ValuationSubring K) (hW : Over F W) {a : F} (ha : a ≠ 0) :
    W.valuation (algebraMap F K a) = 1 :=
  valuation_eq_one_of_mem_and_inv_mem W (hW a) (by rw [← map_inv₀]; exact hW a⁻¹) (by simpa using ha)

theorem order_algebra_map_nonneg (a : F) : 0 ≤ (algebraMap F F⸨X⸩ a).order := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.order_C]

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

abbrev S (j : K →ₐ[F] F⸨X⸩) (m : ℕ) : Submodule (regularOff2 j) F⸨X⸩ :=
  Submodule.span (regularOff2 j) (Set.range fun a : Fin m → regularOff2 j =>
    ∏ i, LaurentSeries.derivative F (a i).1)

theorem prod_mem_derivative_product_span (j : K →ₐ[F] F⸨X⸩) : ∀ (m : ℕ) (ζ : Fin m → F⸨X⸩),
    (∀ i, ζ i ∈ Submodule.span (regularOff2 j)
      (Set.range fun a : regularOff2 j => LaurentSeries.derivative F a.1)) → ∏ i, ζ i ∈ S j m
  | 0, ζ, _ => Submodule.subset_span ⟨Fin.elim0, by simp⟩
  | m + 1, ζ, h => by
    rw [Fin.prod_univ_succ]
    have h1 := Submodule.mul_mem_mul (h 0) (prod_mem_derivative_product_span j m (fun i => ζ i.succ) fun i => h i.succ)
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨x, ⟨a, rfl⟩, y, ⟨b, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.cons a b, by simp [Fin.prod_univ_succ]⟩

theorem exists_regular_pluriform_of_span (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hR : ∀ c : regularOff2 j, ∃ f ∈ R, j f = c.1)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hPowBound8 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power2 F m (D F K t))
    (W : ValuationSubring K) (hSpanAux2 : (R : Set K) ⊆ W) :
    ∀ ζ ∈ S j m, ∃ g, ζ = j g * LaurentSeries.derivative F (j t) ^ m ∧
      g • power2 F m (D F K t) ∈ pluriformsOn2 F m (W : Set K) := by
  intro ζ hζ
  induction hζ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    choose f hf hVarMem using fun i => hR (a i)
    choose d hd using fun i => hsep (f i)
    refine ⟨∏ i, d i, ?_, ?_⟩
    · calc ∏ i, LaurentSeries.derivative F (a i).1
          = ∏ i, (j (d i) * LaurentSeries.derivative F (j t)) :=
            Finset.prod_congr rfl fun i _ => by rw [← hVarMem i]; exact hch _ _ (hd i)
        _ = _ := by
          rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
    · rw [← hPowBound8 d]
      have : (fun i => d i • D F K t) = fun i => D F K (f i) := funext fun i => (hd i).symm
      rw [this]
      exact Submodule.subset_span ⟨1, W.one_mem, f, fun i => hSpanAux2 (hf i), (one_smul _ _).symm⟩
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, rfl, h1⟩ := hx
    obtain ⟨g2, rfl, h2⟩ := hy
    exact ⟨g1 + g2, by rw [map_add, add_mul], by rw [add_smul]; exact add_mem h1 h2⟩
  | smul c x _ hx =>
    obtain ⟨g, rfl, h⟩ := hx
    obtain ⟨f, hf, hVarMem⟩ := hR c
    refine ⟨f * g, ?_, ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul, ← hVarMem, map_mul, mul_assoc]
    · rw [mul_smul]; exact smul_mem_pluriforms_on W (hSpanAux2 hf) h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem exists_unit_mul_mem_derivative_span (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    (hRA : ∀ f ∈ R, j f ∈ regularOff2 j)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hPowBound8 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power2 F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • power2 F m (D F K t))
    (W : ValuationSubring K)
    (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) (s : K)
    (hs : s • power2 F m (D F K t) ∈ pluriformsOn2 F m (W : Set K)) :
    ∃ b ∈ R, W.valuation b = 1 ∧
      j b * (j s * LaurentSeries.derivative F (j t) ^ m) ∈ S j m := by
  set dt := LaurentSeries.derivative F (j t)
  set e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (power2 F m (D F K t))) hbij
  have he : ∀ g : K, e.symm (g • power2 F m (D F K t)) = g := fun g => e.symm_apply_apply g
  suffices key : ∀ ω ∈ pluriformsOn2 F m (W : Set K), ∃ b ∈ R, W.valuation b = 1 ∧
      j (b * e.symm ω) * dt ^ m ∈ S j m by
    obtain ⟨b, hb, hWitness, h⟩ := key _ hs
    rw [he, map_mul, mul_assoc] at h
    exact ⟨b, hb, hWitness, h⟩
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    obtain ⟨sc, hScMem, hscv, hScMul⟩ := hloc c hc
    choose pathValue hPathMem2 hsuv hPathMul using fun i => hloc (u i) (hu i)
    have hProdAux4 : (∏ i, pathValue i) ∈ R := Subalgebra.prod_mem R fun i _ => hPathMem2 i
    set prodB := sc * ∏ i, pathValue i with hNonneg6
    have hProdMem8 : prodB ∈ R := R.mul_mem hScMem hProdAux4
    have hB0Val : W.valuation prodB = 1 := by
      rw [hNonneg6, map_mul, map_prod, hscv, one_mul]
      exact Finset.prod_eq_one fun i _ => hsuv i
    have hProdCMem : prodB * c ∈ R := by
      rw [hNonneg6, mul_right_comm]; exact R.mul_mem hScMul hProdAux4
    have hProdUMem : ∀ i, prodB * u i ∈ R := by
      intro i
      rw [hNonneg6, ← Finset.mul_prod_erase Finset.univ pathValue (Finset.mem_univ i)]
      have : sc * (pathValue i * ∏ k ∈ Finset.univ.erase i, pathValue k) * u i =
          (pathValue i * u i) * (sc * ∏ k ∈ Finset.univ.erase i, pathValue k) := by ring
      rw [this]
      exact R.mul_mem (hPathMul i) (R.mul_mem hScMem (Subalgebra.prod_mem R fun k _ => hPathMem2 k))
    choose d hd using fun i => hsep (u i)
    obtain ⟨e0, he0⟩ := hsep prodB
    choose chartData4 hExpLe8 using fun i => hsep (prodB * u i)
    have hrel : ∀ i, prodB ^ 2 * d i = prodB * chartData4 i - prodB * u i * e0 := by
      intro i
      have h1 : D F K (prodB * u i) = (prodB * d i + u i * e0) • D F K t := by
        rw [Derivation.leibniz, hd i, he0, smul_smul, smul_smul, ← add_smul]
      have := hinj _ _ ((hExpLe8 i).symm.trans h1)
      rw [this]; ring
    have hx : e.symm (c • tprod K fun i => D F K (u i)) = c * ∏ i, d i := by
      have : (c • tprod K fun i => D F K (u i)) = (c * ∏ i, d i) • power2 F m (D F K t) := by
        simp_rw [hd]; rw [hPowBound8, smul_smul]
      rw [this, he]
    refine ⟨prodB * prodB ^ (2 * m), R.mul_mem hProdMem8 (R.pow_mem hProdMem8 _), by
      rw [map_mul, map_pow, hB0Val, one_pow, one_mul], ?_⟩
    rw [hx]
    have hfac : ∀ i, j (prodB ^ 2 * d i) * dt ∈ Submodule.span (regularOff2 j)
        (Set.range fun a : regularOff2 j => LaurentSeries.derivative F a.1) := by
      intro i
      have : j (prodB ^ 2 * d i) * dt =
          (⟨j prodB, hRA _ hProdMem8⟩ : regularOff2 j) • LaurentSeries.derivative F (j (prodB * u i)) -
          (⟨j (prodB * u i), hRA _ (hProdUMem i)⟩ : regularOff2 j) • LaurentSeries.derivative F (j prodB) := by
        rw [hrel, Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul,
          hch _ _ (hExpLe8 i), hch _ _ he0]
        simp only [map_sub, map_mul]; ring
      rw [this]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ (hProdUMem i)⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, hRA _ hProdMem8⟩, rfl⟩))
    have hProdBound := prod_mem_derivative_product_span j m _ hfac
    have : j (prodB * prodB ^ (2 * m) * (c * ∏ i, d i)) * dt ^ m =
        (⟨j (prodB * c), hRA _ hProdCMem⟩ : regularOff2 j) • ∏ i : Fin m, j (prodB ^ 2 * d i) * dt := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        map_mul, map_pow, map_prod]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hProdBound
  | zero => exact ⟨1, R.one_mem, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, hb1, hv1, h1⟩ := hx
    obtain ⟨b2, hb2, hVSpec3, h2⟩ := hy
    refine ⟨b1 * b2, R.mul_mem hb1 hb2, by rw [map_mul, hv1, hVSpec3, one_mul], ?_⟩
    have : j (b1 * b2 * e.symm (x + y)) * dt ^ m =
        (⟨j b2, hRA _ hb2⟩ : regularOff2 j) • (j (b1 * e.symm x) * dt ^ m) +
        (⟨j b1, hRA _ hb1⟩ : regularOff2 j) • (j (b2 * e.symm y) * dt ^ m) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_add]
      simp only [map_mul, map_add]; ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  | smul a x _ hx =>
    obtain ⟨b, hb, hWitness, h⟩ := hx
    refine ⟨b, hb, hWitness, ?_⟩
    have h1 : e.symm (a • x) = algebraMap F K a * e.symm x := by
      rw [← algebraMap_smul K a x, map_smul, smul_eq_mul]
    have h2 : j (b * e.symm (a • x)) * dt ^ m =
        (algebraMap F (regularOff2 j) a) • (j (b * e.symm x) * dt ^ m) := by
      rw [h1, Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_algebraMap]
      simp only [map_mul, AlgHom.commutes]; ring
    rw [h2]
    exact Submodule.smul_mem _ _ h

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem exists_ker_element_unit_at_valuation (R : Subalgebra F K) (W P' : ValuationSubring K) (κ : R →ₐ[F] F)
    (hOver : Over F P') (hP' : ∀ f : R, P'.valuation ((f : K) - algebraMap F K (κ f)) < 1)
    (hPNeTop2 : P' ≠ ⊤) (hloc : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R)
    (hLocalSpec14 : IsCoatom W) (hNonzero : W ≠ P') : ∃ f : R, κ f = 0 ∧ W.valuation (f : K) = 1 := by
  by_contra hcon
  push Not at hcon
  apply hNonzero
  have hAction : ∀ f : R, (f : K) ∈ P' := fun f => by
    have h := hP' f
    have h1 : (f : K) - algebraMap F K (κ f) ∈ P' := (P'.valuation_le_one_iff _).1 h.le
    simpa using add_mem h1 (hOver (κ f))
  have hle : W ≤ P' := by
    intro g hg
    obtain ⟨b, hbAux2, hbv, hbg⟩ := hloc g hg
    have ha : κ ⟨b, hbAux2⟩ ≠ 0 := fun h0 => hcon ⟨b, hbAux2⟩ h0 hbv
    have hav := valuation_algebraMap_eq_one4 P' hOver ha
    have hbData : P'.valuation b = 1 := by
      have h := hP' ⟨b, hbAux2⟩
      rw [← hav] at h
      have := Valuation.map_add_eq_of_lt_right P'.valuation h
      simpa [hav] using this
    have hNonneg6 : b ≠ 0 := by rintro rfl; simp at hbv
    have : g = (b * g) * b⁻¹ := by field_simp
    rw [this]
    exact mul_mem (hAction ⟨_, hbg⟩) (inv_mem_of_valuation_eq_one2 P' hbData)
  exact ((hLocalSpec14.le_iff.1 hle).resolve_left hPNeTop2).symm

end

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]
open IsDedekindDomain

theorem mem_iff_exists_regular_pluriform_expansion (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ) (R : Subalgebra F K)
    [IsDedekindDomain R] [IsFractionRing R K]
    (hR : ∀ f, f ∈ R ↔ ArithmeticCore.MilnorWood2.Field.IsRegularAwayFromCenter j f)
    (hA : ∀ y, y ∈ regularOff2 j ↔ ∃ f, ArithmeticCore.MilnorWood2.Field.IsRegularAwayFromCenter j f ∧ j f = y)
    (hOver : ∀ W : ValuationSubring K, (R : Set K) ⊆ W →
      (∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) ∧ (W ≠ ⊤ → IsCoatom W))
    (hy : ∃ y, ArithmeticCore.MilnorWood2.Field.IsRegularAwayFromCenter j y ∧ (j y).order < 0)
    (hWNeZero : ∀ W : ValuationSubring K, Over F W → (∀ y ∈ W, 0 ≤ (j y).order) →
      ∀ y, 0 ≤ (j y).order → y ∈ W)
    (hKey2 : ∃ hExponentPos : ValuationSubring K, Over F hExponentPos ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ hExponentPos)
    (hsep : ∀ u : K, ∃ d : K, D F K u = d • D F K t)
    (hinj : ∀ d d' : K, d • D F K t = d' • D F K t → d = d')
    (hch : ∀ u d : K, D F K u = d • D F K t →
      LaurentSeries.derivative F (j u) = j d * LaurentSeries.derivative F (j t))
    (hdt : LaurentSeries.derivative F (j t) ≠ 0)
    (hPowBound8 : ∀ d : Fin m → K, (tprod K fun i => d i • D F K t) = (∏ i, d i) • power2 F m (D F K t))
    (hbij : Function.Bijective fun s : K => s • power2 F m (D F K t))
    (hreg : ∀ s : K, s • power2 F m (D F K t) ∈ pluriformsOn2 F m {f | 0 ≤ (j f).order} ↔
      ∀ n < 0, (j s * LaurentSeries.derivative F (j t) ^ m).coeff n = 0)
    (n : ℕ) (χ : Fin n → regularOff2 j →ₐ[F] F) (P : Fin n → ValuationSubring K)
    (hP : ∀ i, Over F (P i) ∧ ∀ f (c : regularOff2 j), j f = c.1 →
      (P i).valuation (f - algebraMap F K (χ i c)) < 1) (η : F⸨X⸩) :
    IsPolarForm2 m χ η ↔ ∃ s, η = j s * LaurentSeries.derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • power2 F m (D F K t) ∈ pluriformsOn2 F m (W : Set K) := by
  set dt := LaurentSeries.derivative F (j t)
  have hRA : ∀ f ∈ R, j f ∈ regularOff2 j := fun f hf => (hA _).2 ⟨f, (hR f).1 hf, rfl⟩
  have hsurj : ∀ c : regularOff2 j, ∃ f ∈ R, j f = c.1 := fun c => by
    obtain ⟨f, hf, h⟩ := (hA c.1).1 c.2
    exact ⟨f, (hR f).2 hf, h⟩
  let ι : R →ₐ[F] regularOff2 j := (j.comp R.val).codRestrict (regularOff2 j) fun f => hRA f f.2
  have hι : ∀ f : R, ((ι f : regularOff2 j) : F⸨X⸩) = j f := fun f => rfl
  let κ : Fin n → R →ₐ[F] F := fun i => (χ i).comp ι
  have hValLt4 : ∀ i (f : R), (P i).valuation ((f : K) - algebraMap F K (κ i f)) < 1 :=
    fun i f => (hP i).2 f (ι f) rfl
  have hAction : ∀ i (f : R), (f : K) ∈ P i := fun i f => by
    have h1 : (f : K) - algebraMap F K (κ i f) ∈ P i :=
      ((P i).valuation_le_one_iff _).1 (hValLt4 i f).le
    simpa using add_mem h1 ((hP i).1 (κ i f))
  obtain ⟨y, hAdapted2, hyBound8⟩ := hy
  have hyR : y ∈ R := (hR y).2 hAdapted2
  have hyc : ∀ a : F, y - algebraMap F K a ≠ 0 := fun a h => by
    rw [sub_eq_zero] at h
    have := order_algebra_map_nonneg (F := F) a
    rw [← AlgHom.commutes j a, ← h] at this
    exact absurd hyBound8 (not_lt.2 this)
  have hNeTop6 : ∀ i, P i ≠ ⊤ := fun i h => by
    have h1 := hValLt4 i ⟨y, hyR⟩
    rw [h] at h1
    have h2 : (⊤ : ValuationSubring K).valuation (y - algebraMap F K (κ i ⟨y, hyR⟩)) = 1 :=
      valuation_eq_one_of_mem_and_inv_mem _ (ValuationSubring.mem_top _) (ValuationSubring.mem_top _) (hyc _)
    exact absurd h2 (ne_of_lt h1)
  have hjInjective : Function.Injective j := j.toRingHom.injective
  have hCoeProd : ∀ x : Fin n → R, ((∏ i, x i : R) : K) = ∏ i, (x i : K) :=
    fun x => map_prod R.val x Finset.univ
  constructor
  · rintro ⟨hCoeffBound, N, hN⟩
    let hAtZero3 : R := ∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩))
    have hfNeZero2 : ∀ i, χ i (ι hAtZero3) = 0 := fun i => by
      show κ i hAtZero3 = 0
      simp only [hAtZero3, map_prod, map_sub, AlgHom.commutes]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Algebra.algebraMap_self])
    have hProdNe2 : (hAtZero3 : K) ≠ 0 := by
      change ((∏ i, (⟨y, hyR⟩ - algebraMap F R (κ i ⟨y, hyR⟩)) : R) : K) ≠ 0
      rw [hCoeProd]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hyc (κ i ⟨y, hyR⟩)
    obtain ⟨g, hg, -⟩ :=
      exists_regular_pluriform_of_span j t m R hsurj hsep hch hPowBound8 ⊤ (fun _ _ => ValuationSubring.mem_top _)
      _ (hN (ι hAtZero3) hfNeZero2)
    rw [hι] at hg
    have hImageNe3 : j (hAtZero3 : K) ≠ 0 := (map_ne_zero_iff _ hjInjective).2 hProdNe2
    have hη : η = j (g / (hAtZero3 : K) ^ N) * dt ^ m := by
      rw [map_div₀, map_pow, div_mul_eq_mul_div, ← hg]
      field_simp
    refine ⟨g / (hAtZero3 : K) ^ N, hη, fun W hWP hScale3 => ?_⟩
    set s := g / (hAtZero3 : K) ^ N
    by_cases hneg : ∃ z ∈ W, (j z).order < 0
    · have hSpanAux2 : (R : Set K) ⊆ W := fun f hf => (hR f).1 hf W hScale3 hneg
      by_cases hWNeTop : W = ⊤
      · subst hWNeTop; exact smul_power_D_mem_pluriforms_on_top m t s
      obtain ⟨hloc, hLocalSpec14⟩ := hOver W hSpanAux2
      have homogeneous_eq_span_variable_pow : ∀ i, ∃ f : R, κ i f = 0 ∧ W.valuation (f : K) = 1 := fun i =>
        exists_ker_element_unit_at_valuation R W (P i) (κ i) (hP i).1 (hValLt4 i) (hNeTop6 i) hloc (hLocalSpec14 hWNeTop)
          (fun h => hWP ⟨i, h.symm⟩)
      choose bounds_pull hStageNeZero hStageFst using homogeneous_eq_span_variable_pow
      let f : R := ∏ i, bounds_pull i
      have hf1 : W.valuation (f : K) = 1 := by
        change W.valuation ((∏ i, bounds_pull i : R) : K) = 1
        rw [hCoeProd, map_prod]
        exact Finset.prod_eq_one fun i _ => hStageFst i
      have hRegAux2 : ∀ i, χ i (ι f) = 0 := fun i => by
        show κ i f = 0
        simp only [f, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hStageNeZero i)
      obtain ⟨g', hg', hgPrimeSpec3⟩ := exists_regular_pluriform_of_span j t m R hsurj hsep hch hPowBound8 W hSpanAux2 _ (hN (ι f) hRegAux2)
      rw [hι, hη, ← mul_assoc, ← map_pow, ← map_mul] at hg'
      have hGBound5 : g' = (f : K) ^ N * s :=
        hjInjective (mul_right_cancel₀ (pow_ne_zero _ hdt) hg'.symm)
      have hDet11 : (f : K) ≠ 0 := by intro h; rw [h] at hf1; simp at hf1
      have hs : s • power2 F m (D F K t) = ((f : K) ^ N)⁻¹ • (g' • power2 F m (D F K t)) := by
        rw [hGBound5, smul_smul, inv_mul_cancel_left₀ (pow_ne_zero _ hDet11)]
      rw [hs]
      refine smul_mem_pluriforms_on W (inv_mem_of_valuation_eq_one2 W ?_) hgPrimeSpec3
      rw [map_pow, hf1, one_pow]
    · push Not at hneg
      have hWSetEq : (W : Set K) = {f | 0 ≤ (j f).order} :=
        Set.ext fun f => ⟨fun h => hneg f h, fun h => hWNeZero W hScale3 hneg f h⟩
      rw [hWSetEq, hreg]
      rw [← hη]
      exact hCoeffBound
  · rintro ⟨s, rfl, hs⟩
    obtain ⟨hExponentPos, hStdSpec, hWNeZero⟩ := hKey2
    have hNotRange : hExponentPos ∉ Set.range P := by
      rintro ⟨i, hi⟩
      have := hAction i ⟨y, hyR⟩
      rw [hi, ← hWNeZero] at this
      exact absurd hyBound8 (not_lt.2 this)
    have hStdEq : (hExponentPos : Set K) = {f | 0 ≤ (j f).order} := Set.ext fun f => (hWNeZero f).symm
    have hCoeffBound := hs hExponentPos hNotRange hStdSpec
    rw [hStdEq, hreg] at hCoeffBound
    refine ⟨hCoeffBound, ?_⟩
    let I : Ideal R :=
      { carrier := {f | j (f : K) * (j s * dt ^ m) ∈ S j m}
        add_mem' := fun {a b} ha hb => by
          show j ((a + b : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_add, map_add, add_mul]; exact add_mem ha hb
        zero_mem' := by
          show j ((0 : R) : K) * (j s * dt ^ m) ∈ S j m
          rw [Subalgebra.coe_zero, map_zero, zero_mul]; exact zero_mem _
        smul_mem' := fun c x hx => by
          show j ((c * x : R) : K) * (j s * dt ^ m) ∈ S j m
          have := Submodule.smul_mem (S j m) (ι c) hx
          rw [Subalgebra.smul_def, smul_eq_mul, hι] at this
          rw [Subalgebra.coe_mul, map_mul, mul_assoc]; exact this }
    have hlocal : ∀ W : ValuationSubring K, (R : Set K) ⊆ W → W ∉ Set.range P →
        ∃ b ∈ R, W.valuation b = 1 ∧ j b * (j s * dt ^ m) ∈ S j m := fun W hSpanAux2 hWP =>
      exists_unit_mul_mem_derivative_span j t m R hRA hsep hinj hch hPowBound8 hbij W (hOver W hSpanAux2).1 s
        (hs W hWP fun c => hSpanAux2 (R.algebraMap_mem c))
    have hI0 : I ≠ ⊥ := by
      obtain ⟨b, hbAux2, hbv, hb⟩ := hlocal ⊤ (fun _ _ => ValuationSubring.mem_top _)
        (fun ⟨i, hi⟩ => hNeTop6 i hi)
      intro h
      have hB7 : (⟨b, hbAux2⟩ : R) ∈ I := hb
      rw [h, Ideal.mem_bot] at hB7
      have : b = 0 := congrArg Subtype.val hB7
      rw [this, map_zero] at hbv
      exact zero_ne_one hbv
    have hq : (∏ i, RingHom.ker (κ i)) ≤ I.radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J ⟨hIJ, hIndexJ⟩ => ?_
      by_cases hJNonneg : J = ⊥
      · exact absurd (eq_bot_iff.2 (hJNonneg ▸ hIJ)) hI0
      let v : HeightOneSpectrum R := ⟨J, hIndexJ, hJNonneg⟩
      let shifted := (v.valuation K).valuationSubring
      have hSubShift : (R : Set K) ⊆ shifted := fun x hx =>
        (Valuation.mem_valuationSubring_iff _ _).2 (v.valuation_le_one (K := K) ⟨x, hx⟩)
      have hequiv := Valuation.isEquiv_valuation_valuationSubring (v.valuation K)
      have hJ1 : ∀ x : R, shifted.valuation (x : K) < 1 → x ∈ J := fun x hx => by
        change x ∈ v.asIdeal
        rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K)]
        refine lt_of_le_of_ne (v.valuation_le_one (K := K) x) fun h1 => ?_
        have := (hequiv.eq_one_iff_eq_one).1 h1
        exact absurd this (ne_of_lt hx)
      have hJ2 : ∀ x : R, shifted.valuation (x : K) = 1 → x ∉ J := fun x hx => by
        change x ∉ v.asIdeal
        rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K)]
        exact (hequiv.eq_one_iff_eq_one).2 hx
      by_cases hShiftRange2 : shifted ∈ Set.range P
      · obtain ⟨i, hi⟩ := hShiftRange2
        refine (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))).trans
          fun x hx => hJ1 x ?_
        have h := hValLt4 i x
        rw [RingHom.mem_ker.1 hx, map_zero, sub_zero, hi] at h
        exact h
      · obtain ⟨b, hbAux2, hbv, hb⟩ := hlocal shifted hSubShift hShiftRange2
        exact absurd (hIJ (show (⟨b, hbAux2⟩ : R) ∈ I from hb)) (hJ2 ⟨b, hbAux2⟩ hbv)
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hq (IsNoetherian.noetherian _)
    refine ⟨n * N, fun c hc => ?_⟩
    obtain ⟨f, hfR, hVarMem⟩ := hsurj c
    have hfc : ι ⟨f, hfR⟩ = c := Subtype.ext hVarMem
    have hmem : (⟨f, hfR⟩ : R) ^ n ∈ ∏ i, RingHom.ker (κ i) := by
      have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun i => RingHom.ker (κ i))
        (x := fun _ => (⟨f, hfR⟩ : R)) fun i _ => by
          rw [RingHom.mem_ker]; show χ i (ι ⟨f, hfR⟩) = 0; rw [hfc]; exact hc i
      simpa using this
    have h := hN (Ideal.pow_mem_pow hmem N)
    change j (((⟨f, hfR⟩ : R) ^ n) ^ N : R) * (j s * dt ^ m) ∈ S j m at h
    rw [← pow_mul, SubmonoidClass.coe_pow, map_pow, hVarMem] at h
    exact h

end

end polar_expansion_of_regularity

theorem polar_expansion_of_regularity : PolarExpansionOfRegularity := by
  intro hG hPow hCBound _ hRA F K _ _ _ _ hK j t m hz ht hm n χ P hP η
  have hExt2 : IsOneVariableFunctionField F K := hK.1
  obtain ⟨hfin, -, hGSpec14⟩ := hG.hExtension12 F K hExt2
  have hGoodT : IsSeparatingTranscendental F t := by
    refine ⟨ht, ?_⟩
    have := hfin t ht
    have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have hTApp := hGSpec14 t hGoodT
  obtain ⟨hbij, hPowBound8⟩ := hPow F K hExt2 t m hGoodT
  obtain ⟨hdt, hch⟩ := hCBound F K hK j t m hz ht hm
  have hreg := hRA F K hK j t m hz ht hm
  have hgen : MilnorWood2.HasRiemannRochGenus F K (Module.finrank F (regularFormsAtAllValuationRings F K)) :=
    ((hG.hArithmeticData2 F K).1 _).2 ⟨hK, rfl⟩
  obtain ⟨hA, hWNeZero⟩ := hG.place_properties F K _ j hgen hz
  obtain ⟨y, hAdapted2, hyBound8⟩ := hG.closureBound F K _ j hgen hz
  have hTranscendental5 : Transcendental F y := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 y halg
    have := polar_expansion_of_regularity.order_algebra_map_nonneg (F := F) c
    rw [← AlgHom.commutes j c, hc] at this
    exact absurd hyBound8 (not_lt.2 this)
  obtain ⟨hcov, hBasicOpenSpec, -⟩ := hG.hGeneratorData2 F K hExt2 y hTranscendental5
  have hClosure19 := hcov.1.isDedekind
  have hfr := hcov.1.fraction
  have hArithmetic := hG.hNormalize4 K (ArithmeticCore.SmoothCurveData.integralClosureAdjoin F y).toSubring hClosure19 hfr
  have hyR : y ∈ ArithmeticCore.SmoothCurveData.integralClosureAdjoin F y := by
    show y ∈ integralClosure (Algebra.adjoin F {y}) K
    exact (integralClosure (Algebra.adjoin F {y}) K).algebraMap_mem
      (⟨y, Algebra.subset_adjoin (Set.mem_singleton y)⟩ : Algebra.adjoin F {y})
  have hR : ∀ f, f ∈ ArithmeticCore.SmoothCurveData.integralClosureAdjoin F y ↔ ArithmeticCore.MilnorWood2.Field.IsRegularAwayFromCenter j f := by
    intro f
    constructor
    · intro hf Q hQF hQAdapt
      exact (hBasicOpenSpec Q hQF).2 (hAdapted2 Q hQF hQAdapt) hf
    · intro hf
      refine hArithmetic.1 _ le_rfl f fun W hW => ?_
      have hScale3 : Over F W := fun c => hW ((ArithmeticCore.SmoothCurveData.integralClosureAdjoin F y).algebraMap_mem c)
      by_cases hneg : ∃ z ∈ W, (j z).order < 0
      · exact hf W hScale3 hneg
      · push Not at hneg
        exact absurd hyBound8 (not_lt.2 (hneg y (hW hyR)))
  obtain ⟨hExponentPos, hStdMem, hStdProp⟩ := (hG.hDegreeBound18 F K).2 j
  exact polar_expansion_of_regularity.mem_iff_exists_regular_pluriform_expansion j t m (ArithmeticCore.SmoothCurveData.integralClosureAdjoin F y) hR hA
    (fun W hSpanAux2 => ⟨(hArithmetic.2.2 W hSpanAux2).1, fun h => ((hArithmetic.2.2 W hSpanAux2).2 h).2⟩)
    ⟨y, hAdapted2, hyBound8⟩ hWNeZero ⟨hExponentPos, hStdMem.1, hStdProp⟩
    (fun u => (hTApp.2 (KaehlerDifferential.D F K u)).imp fun d h => h.symm)
    (fun d d' h => hTApp.1 h)
    (fun u d h => (hch u d).1 h) hdt hPowBound8 hbij hreg n χ P hP η

end ArithmeticCore.SmoothCurveData
