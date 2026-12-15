/- Reading edition
Extends a derivation of an algebra to its fraction field by the quotient rule, checks
additivity and Leibniz, and shows integrality of derivatives at valuation rings.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace derivation_integrality_proof

section
variable {O B K : Type} [CommRing O] [CommRing B] [IsDomain B] [Algebra O B] [Field K] [Algebra B K]
  [IsFractionRing B K]

def quotientDerivative4 (d : Derivation O B B) (b s : B) : K :=
  (algebraMap B K (d b) * algebraMap B K s - algebraMap B K b * algebraMap B K (d s)) /
    algebraMap B K s ^ 2

omit [IsDomain B] in
theorem quotientDerivative_well_defined (d : Derivation O B B) (b s b' s' : B) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (h : algebraMap B K b / algebraMap B K s = algebraMap B K b' / algebraMap B K s') :
    quotientDerivative4 (K := K) d b s = quotientDerivative4 d b' s' := by
  have i := IsFractionRing.injective B K
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hS' : algebraMap B K s' ≠ 0 := (map_ne_zero_iff _ i).2 hs'
  have e1 : algebraMap B K b * algebraMap B K s' = algebraMap B K b' * algebraMap B K s := by
    field_simp at h; linear_combination h
  have e0 : b * s' = b' * s := i (by simpa using e1)
  have e2 := congrArg (fun x => algebraMap B K (d x)) e0
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul] at e2
  unfold quotientDerivative4
  field_simp
  linear_combination (algebraMap B K s * algebraMap B K s') * e2 -
    (algebraMap B K (d s) * algebraMap B K s' + algebraMap B K (d s') * algebraMap B K s) * e1

def ext (d : Derivation O B B) (x : K) : K :=
  quotientDerivative4 d (IsFractionRing.div_surjective (A := B) x).choose
    (IsFractionRing.div_surjective (A := B) x).choose_spec.choose

theorem ext_div (d : Derivation O B B) (b s : B) (hs : s ≠ 0) :
    ext d (algebraMap B K b / algebraMap B K s) = quotientDerivative4 d b s := by
  set x := algebraMap B K b / algebraMap B K s
  obtain ⟨h1, h2⟩ := (IsFractionRing.div_surjective (A := B) x).choose_spec.choose_spec
  exact quotientDerivative_well_defined d _ _ _ _ (nonZeroDivisors.ne_zero h1) hs h2

theorem exists_eq_div (x : K) : ∃ b s : B, s ≠ 0 ∧ x = algebraMap B K b / algebraMap B K s := by
  obtain ⟨b, s, hs, h⟩ := IsFractionRing.div_surjective (A := B) x
  exact ⟨b, s, nonZeroDivisors.ne_zero hs, h.symm⟩

theorem ext_add (d : Derivation O B B) (x y : K) : ext d (x + y) = ext d x + ext d y := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := exists_eq_div (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := exists_eq_div (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s + algebraMap B K c / algebraMap B K t =
      algebraMap B K (b * t + c * s) / algebraMap B K (s * t) := by
    simp only [map_add, map_mul]; field_simp
  rw [e, ext_div d _ _ (mul_ne_zero hs ht), ext_div d _ _ hs, ext_div d _ _ ht]
  unfold quotientDerivative4
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem ext_mul (d : Derivation O B B) (x y : K) : ext d (x * y) = x * ext d y + y * ext d x := by
  have i := IsFractionRing.injective B K
  obtain ⟨b, s, hs, rfl⟩ := exists_eq_div (B := B) x
  obtain ⟨c, t, ht, rfl⟩ := exists_eq_div (B := B) y
  have hS : algebraMap B K s ≠ 0 := (map_ne_zero_iff _ i).2 hs
  have hT : algebraMap B K t ≠ 0 := (map_ne_zero_iff _ i).2 ht
  have e : algebraMap B K b / algebraMap B K s * (algebraMap B K c / algebraMap B K t) =
      algebraMap B K (b * c) / algebraMap B K (s * t) := by
    simp only [map_mul]; field_simp
  rw [e, ext_div d _ _ (mul_ne_zero hs ht), ext_div d _ _ hs, ext_div d _ _ ht]
  unfold quotientDerivative4
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  field_simp
  ring

theorem ext_algebraMap (d : Derivation O B B) (b : B) :
    ext d (algebraMap B K b) = algebraMap B K (d b) := by
  have := ext_div (K := K) d b 1 one_ne_zero
  rw [map_one, div_one] at this
  rw [this]; unfold quotientDerivative4; simp

end

end derivation_integrality_proof

namespace derivation_integrality_proof

theorem derivation_mem_of_unit_mul {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (W : ValuationSubring K) (f s : K) (hf : f ∈ W) (hs : W.valuation s = 1) (h1 : δ s ∈ W)
    (h2 : δ (s * f) ∈ W) : δ f ∈ W := by
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have stateLabels : s⁻¹ ∈ W := by rw [← W.valuation_le_one_iff]; simp [hs]
  have e : δ f = s⁻¹ * (δ (s * f) - f * δ s) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  rw [e]; exact mul_mem stateLabels (sub_mem h2 (mul_mem hf h1))

theorem derivation_coeff_of_mul {L N : Type} [Field L] [AddCommGroup N] [Module L N] (DomainSizeBound : L → N)
    (hD : ∀ x y, DomainSizeBound (x * y) = x • DomainSizeBound y + y • DomainSizeBound x) (ω : N) (s f readIdx logDetDefect dfAux : L) (hs : s ≠ 0)
    (h1 : DomainSizeBound (s * f) = dfAux • ω) (h2 : DomainSizeBound s = readIdx • ω) (h3 : dfAux = s * logDetDefect + f * readIdx) :
    DomainSizeBound f = logDetDefect • ω := by
  rw [hD, h2, h3, smul_smul, add_smul] at h1
  have h := add_right_cancel h1
  rw [← smul_smul] at h
  exact smul_right_injective N hs h

theorem ext_algebraMap_base (M : ImportedModel) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (a : M.F) : ext d (algebraMap M.F M.K a) = 0 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := M.O) a
  have hqPos2 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hQLe : algebraMap M.O B q ≠ 0 := by
    intro h
    have h' : algebraMap M.O M.K q = 0 := by
      rw [IsScalarTower.algebraMap_apply M.O B M.K, h, map_zero]
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K] at h'
    exact hqPos2 ((map_eq_zero_iff _ (IsFractionRing.injective M.O M.F)).1
      ((map_eq_zero_iff _ (algebraMap M.F M.K).injective).1 h'))
  have e : algebraMap M.F M.K (algebraMap M.O M.F p / algebraMap M.O M.F q) =
      algebraMap B M.K (algebraMap M.O B p) / algebraMap B M.K (algebraMap M.O B q) := by
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [e, ext_div d _ _ hQLe]; unfold quotientDerivative4; simp

def extendedDerivation (M : ImportedModel) (B : Subalgebra M.O M.K) [IsFractionRing B M.K] (d : Derivation M.O B B) :
    Derivation M.F M.K M.K where
  toFun := ext d
  map_add' := ext_add d
  map_smul' a x := by
    simp only [RingHom.id_apply, Algebra.smul_def, ext_mul, ext_algebraMap_base]; ring
  map_one_eq_zero' := by
    show ext d 1 = 0
    have h := ext_algebraMap_base M B d 1; rwa [map_one] at h
  leibniz' a b := by
    show ext d (a * b) = a • ext d b + b • ext d a
    rw [ext_mul]; rfl

theorem mem_and_derivation_mem_of_smul_mem (M : ImportedModel) (B : Subalgebra M.O M.K) [IsFractionRing B M.K]
    (d : Derivation M.O B B) (P : ValuationSubring M.K) (hP : Over M.F P)
    (hBTau : (B : Set M.K) ⊆ P) (x : M.K) (a : M.O) (ha : a ≠ 0) (hx : a • x ∈ B) :
    x ∈ P ∧ extendedDerivation M B d x ∈ P := by
  set u := algebraMap M.F M.K (algebraMap M.O M.F a) with huDef
  have hu : u ≠ 0 :=
    (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have hax : a • x = u * x := by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K]
  have hui : u⁻¹ ∈ P := by rw [huDef, ← map_inv₀]; exact hP _
  have hTwoLe : extendedDerivation M B d (a • x) ∈ P := by
    have h : extendedDerivation M B d (a • x) = ((d ⟨_, hx⟩ : B) : M.K) := ext_algebraMap d ⟨_, hx⟩
    rw [h]; exact hBTau (d _).2
  refine ⟨?_, ?_⟩
  · have e1 : x = u⁻¹ * (a • x) := by rw [hax]; field_simp
    rw [e1]; exact mul_mem hui (hBTau hx)
  · have e2 : extendedDerivation M B d x = u⁻¹ * extendedDerivation M B d (a • x) := by
      have hDeltaLe2 : extendedDerivation M B d u = 0 := Derivation.map_algebraMap _ _
      rw [hax, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDeltaLe2, mul_zero, add_zero]
      field_simp
    rw [e2]; exact mul_mem hui hTwoLe

end derivation_integrality_proof

theorem derivation_integrality_proof : ChartReductionOfEtaleDerivations := by
  intro hValuationCriterion hCF hComp hCA hRepr2 M Γ z c hc hVAux4 hz
  obtain ⟨hRatioBound, hNotMem, het⟩ := M.atlas.chart2 c hc
  have := hRatioBound
  obtain ⟨d, hBasicBound, hDLeMul⟩ := hCF M.O c.1 ⟨c.2, hNotMem⟩ het
  set δ := derivation_integrality_proof.extendedDerivation M c.1 d with hDeltaDef
  have hDeltaAux14 : ∀ x (hx : x ∈ c.1), δ x = ((d ⟨x, hx⟩ : c.1) : M.K) := fun x hx =>
    derivation_integrality_proof.ext_algebraMap d ⟨x, hx⟩
  have hDeltaClosed : ∀ x ∈ c.1, δ x ∈ c.1 := fun x hx => by rw [hDeltaAux14 x hx]; exact (d _).2
  have hDeltaZ : δ z.1 = 1 := by rw [hz, hDeltaAux14 _ hNotMem, hBasicBound]; rfl
  have hDelta19 : ∀ a : M.O, δ (algebraMap M.O M.K a) = 0 := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]; exact δ.map_algebraMap _
  have hPreliminary : ∀ b : c.1, KaehlerDifferential.D M.F M.K (b : M.K) =
      δ b • KaehlerDifferential.D M.F M.K c.2 := by
    intro b
    have : SMulCommClass M.F c.1 M.K := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    have h := congrArg (KaehlerDifferential.map M.O M.F c.1 M.K) (hDLeMul b)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul M.K] at h
    rw [hDeltaAux14 b.1 b.2]; exact h
  have hK : ∀ f, KaehlerDifferential.D M.F M.K f = δ f • KaehlerDifferential.D M.F M.K z.1 := by
    intro f
    obtain ⟨b, s, hs, rfl⟩ := derivation_integrality_proof.exists_eq_div (B := c.1) (K := M.K) f
    have hs' : (s : M.K) ≠ 0 := fun h => hs (Subtype.ext h)
    have e : (s : M.K) * (algebraMap c.1 M.K b / algebraMap c.1 M.K s) = b := by
      change (s : M.K) * ((b : M.K) / s) = b
      field_simp
    rw [hz]
    refine derivation_integrality_proof.derivation_coeff_of_mul (KaehlerDifferential.D M.F M.K)
      (fun x y => Derivation.leibniz _ x y) _ (s : M.K) _ (δ s) _ (δ b) hs' ?_ (hPreliminary s) ?_
    · rw [e]; exact hPreliminary b
    · rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h3 : ∀ P : ValuationSubring M.K, Over M.F P → (c.1 : Set M.K) ⊆ P → ∀ f ∈ P, δ f ∈ P := by
    intro P hP hBTau f hf
    have hA := (hCA M c hc).1
    have hmem := (hCA M c hc).2.2
    obtain ⟨-, -, hW⟩ := hValuationCriterion M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring hA.isDedekind
      hA.fraction
    have hAAux : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := fun x hx => by
      obtain ⟨a, ha, hax⟩ := (hmem x).1 hx
      exact (derivation_integrality_proof.mem_and_derivation_mem_of_smul_mem M c.1 d P hP hBTau x a ha hax).1
    obtain ⟨s, hs, hWitness, hMulEvalBound⟩ := (hW P hAAux).1 f hf
    obtain ⟨a, ha, has_transfer⟩ := (hmem s).1 hs
    obtain ⟨a', ha', haEq3⟩ := (hmem (s * f)).1 hMulEvalBound
    exact derivation_integrality_proof.derivation_mem_of_unit_mul δ P f s hf hWitness (derivation_integrality_proof.mem_and_derivation_mem_of_smul_mem M c.1 d P hP hBTau s a ha has_transfer).2
      (derivation_integrality_proof.mem_and_derivation_mem_of_smul_mem M c.1 d P hP hBTau _ a' ha' haEq3).2
  have hGAux := ((hRepr2 M Γ).2.2.2.2 c hc hVAux4).1
  have hVAux5 : ∀ f ∈ Γ.V, δ f ∈ Γ.V := fun f hf => by
    obtain ⟨s, hs, hWitness, hMulEvalBound⟩ := hGAux f hf
    exact derivation_integrality_proof.derivation_mem_of_unit_mul δ Γ.V f s hf hWitness (hVAux4 (hDeltaClosed s hs)) (hVAux4 (hDeltaClosed _ hMulEvalBound))
  have hRhoPos := (hComp M.K Γ.L Γ.V Γ.ρ ⊤ Γ.surjective_to_field).1
  have hlt : ∀ x ∈ Γ.V, Γ.V.valuation x < 1 → Γ.V.valuation (δ x) < 1 := by
    intro x hx hx1
    by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨a, ha⟩ := (hRepr2 M Γ).2.2.1 x
    have hvx : Γ.V.valuation x ≠ 0 := by simpa using x0
    have u0 : algebraMap M.F M.K a ≠ 0 := by
      intro h; rw [h, map_zero] at ha; exact hvx ha
    have hg : x / algebraMap M.F M.K a ∈ Γ.V := by
      rw [← Γ.V.valuation_le_one_iff, map_div₀, ← ha, div_self hvx]
    have e : δ x = algebraMap M.F M.K a * δ (x / algebraMap M.F M.K a) := by
      conv_lhs => rw [show x = algebraMap M.F M.K a * (x / algebraMap M.F M.K a) by field_simp]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
    rw [e, map_mul, ← ha]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Γ.V.valuation_le_one_iff _).2 (hVAux5 _ hg))) hx1
  let deltaV : Γ.V → Γ.V := fun f => ⟨δ f.1, hVAux5 f.1 f.2⟩
  have hVariance : ∀ f g : Γ.V, Γ.ρ f = Γ.ρ g → Γ.ρ (deltaV f) = Γ.ρ (deltaV g) := by
    intro f g h
    rw [← sub_eq_zero, ← map_sub] at h ⊢
    have e : deltaV f - deltaV g = ⟨δ (f - g).1, hVAux5 _ (f - g).2⟩ := Subtype.ext (by simp [deltaV, map_sub])
    rw [e, hRhoPos]; exact hlt _ (f - g).2 ((hRhoPos _).1 h)
  let r : Γ.L → Γ.L := fun y => Γ.ρ (deltaV (Function.surjInv Γ.surjective_to_field y))
  have hr : ∀ f, r (Γ.ρ f) = Γ.ρ (deltaV f) := fun f => hVariance _ _ (Function.surjInv_eq Γ.surjective_to_field _)
  have hDeltaAdd2 : ∀ f g, deltaV (f + g) = deltaV f + deltaV g := fun f g => Subtype.ext (by simp [deltaV])
  have hDeltaMul5 : ∀ f g, deltaV (f * g) = f * deltaV g + g * deltaV f := fun f g =>
    Subtype.ext (by simp [deltaV, Derivation.leibniz])
  have hDeltaOne2 : deltaV 1 = 0 := Subtype.ext (by simp [deltaV])
  have hDeltaBase : ∀ a : M.O, deltaV ⟨_, Γ.base a⟩ = 0 := fun a => Subtype.ext (by simp [deltaV, hDelta19])
  let hDepL : Derivation M.residueField4 Γ.L Γ.L :=
    { toFun := r
      map_add' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.surjective_to_field x
        obtain ⟨g, rfl⟩ := Γ.surjective_to_field y
        rw [← map_add, hr, hr, hr, hDeltaAdd2, map_add]
      map_smul' := by
        intro a x
        obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective a
        obtain ⟨f, rfl⟩ := Γ.surjective_to_field x
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [← Γ.const o, ← map_mul, hr, hr, hDeltaMul5, hDeltaBase, map_add, map_mul, map_mul, map_zero]
        ring
      map_one_eq_zero' := by
        show r 1 = 0
        rw [← map_one Γ.ρ, hr, hDeltaOne2, map_zero]
      leibniz' := by
        intro x y
        obtain ⟨f, rfl⟩ := Γ.surjective_to_field x
        obtain ⟨g, rfl⟩ := Γ.surjective_to_field y
        show r (Γ.ρ f * Γ.ρ g) = Γ.ρ f • r (Γ.ρ g) + Γ.ρ g • r (Γ.ρ f)
        rw [← map_mul, hr, hr, hr, hDeltaMul5, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] }
  have hz' : z = ⟨c.2, hVAux4 hNotMem⟩ := Subtype.ext hz
  have hRhoOne4 : hDepL (Γ.ρ z) = 1 := by
    show r (Γ.ρ z) = 1
    have e : deltaV z = 1 := Subtype.ext (by simp [deltaV, hDeltaZ])
    rw [hr, e, map_one]
  have h4 : KaehlerDifferential.D M.residueField4 Γ.L (Γ.ρ z) ≠ 0 := by
    intro h
    have e := hDepL.liftKaehlerDifferential_comp_D (Γ.ρ z)
    rw [h, map_zero, hRhoOne4] at e
    exact one_ne_zero e.symm
  have hBAux7 : ∀ x (hx : x ∈ c.1), KaehlerDifferential.D M.residueField4 Γ.L (Γ.ρ ⟨x, hVAux4 hx⟩) =
      Γ.ρ (deltaV ⟨x, hVAux4 hx⟩) • KaehlerDifferential.D M.residueField4 Γ.L (Γ.ρ z) := by
    let j : c.1 →+* Γ.V :=
      { toFun := fun b => ⟨b.1, hVAux4 b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    let : Algebra c.1 Γ.L := (Γ.ρ.comp j).toAlgebra
    let : Algebra M.O Γ.L := ((algebraMap M.residueField4 Γ.L).comp (algebraMap M.O M.residueField4)).toAlgebra
    have : IsScalarTower M.O M.residueField4 Γ.L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : IsScalarTower M.O c.1 Γ.L := IsScalarTower.of_algebraMap_eq (fun a => (Γ.const a).symm)
    have : SMulCommClass M.residueField4 c.1 Γ.L := ⟨fun a b x => by simp only [Algebra.smul_def]; ring⟩
    intro x hx
    have h := congrArg (KaehlerDifferential.map M.O M.residueField4 c.1 Γ.L) (hDLeMul ⟨x, hx⟩)
    rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
      ← algebraMap_smul Γ.L] at h
    have e : Γ.ρ (deltaV ⟨x, hVAux4 hx⟩) = algebraMap c.1 Γ.L (d ⟨x, hx⟩) :=
      congrArg Γ.ρ (Subtype.ext (hDeltaAux14 x hx))
    rw [hz', e]; exact h
  have h5 : ∀ f : Γ.V, ∃ f' : Γ.V, f'.1 = δ f.1 ∧
      KaehlerDifferential.D M.residueField4 Γ.L (Γ.ρ f) = Γ.ρ f' • KaehlerDifferential.D M.residueField4 Γ.L (Γ.ρ z) := by
    intro f
    refine ⟨deltaV f, rfl, ?_⟩
    obtain ⟨s, hs, hWitness, hMulEvalBound⟩ := hGAux f.1 f.2
    have hS : Γ.ρ ⟨s, hVAux4 hs⟩ ≠ 0 := by rw [Ne, hRhoPos]; simp [hWitness]
    refine derivation_integrality_proof.derivation_coeff_of_mul (KaehlerDifferential.D M.residueField4 Γ.L)
      (fun x y => Derivation.leibniz _ x y) _ (Γ.ρ ⟨s, hVAux4 hs⟩) (Γ.ρ f) (Γ.ρ (deltaV ⟨s, hVAux4 hs⟩))
      (Γ.ρ (deltaV f)) (Γ.ρ (deltaV ⟨s * f.1, hVAux4 hMulEvalBound⟩)) hS ?_ (hBAux7 s hs) ?_
    · rw [← map_mul]; exact hBAux7 _ hMulEvalBound
    · rw [← map_mul, ← map_mul, ← map_add, ← hDeltaMul5]; rfl
  exact ⟨δ, hDeltaZ, hK, h3, h4, h5⟩

end ArithmeticCore.SmoothCurveData
