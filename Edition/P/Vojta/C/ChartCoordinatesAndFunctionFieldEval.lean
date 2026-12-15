/- Reading edition
Develops coefficient norm invariance under renaming and monomial multiplication, growth
inequalities, restriction to nonzero coordinates with height comparison, and evaluation of
function field fractions at points of a projective variety.
-/

module

public import P.Vojta.E.EffectiveAtlasAndHeightStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2.ChartHeightSupport

open ArithmeticCore.V.SchemeSetting2 MvPolynomial NumberField Module ArithmeticCore.V.Vojta StatementData

theorem bounded_mono39 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem exceptional_mono {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F}
    (h : Exceptional2 e t) (he : e ≤ e') : Exceptional2 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, bounded_mono39 hb he, hz⟩

theorem alg_of_size_mono2 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x :=
  exceptional_mono h hg

theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_one]; exact Nat.zero_le _, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ).support = {0} from support_one]
  simpa using Nat.one_le_two_pow

theorem coeff_abs_sum_rename_injective2 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab =>
    Finsupp.mapDomain_injective hf hab]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

theorem algOfSize_comp_equiv3 {τ τ' K : Type} [CommRing K] (e : τ' ≃ τ) {y : τ → K}
    {x : K} {g : ℕ} (h : AlgOfSize2 g y x) : AlgOfSize2 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hinj (by simpa using h0)),
    ⟨(totalDegree_rename_le _ _).trans hb.1, (coeff_abs_sum_rename_injective2 hinj H).le.trans hb.2⟩, ?_⟩
  rw [aeval_rename]
  convert hz using 3
  funext o
  cases o <;> simp

theorem coeff_abs_sum_mul_X {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => by simp [coeff_mul_X]

theorem coeff_abs_sum_mul_prod_X {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ} (j : Fin n → σ)
    (s : Finset (Fin n)) :
    ∑ a ∈ (P * ∏ l ∈ s, X (j l)).support, ((P * ∏ l ∈ s, X (j l)).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, show P * (X (j a) * ∏ l ∈ s, X (j l)) =
      (P * ∏ l ∈ s, X (j l)) * X (j a) by ring, coeff_abs_sum_mul_X, ih]

theorem coeff_abs_sum_mul_prod_X_pow {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ}
    (j : Fin n → σ) (m : ℕ) :
    ∑ a ∈ (P * (∏ l, X (j l)) ^ m).support, ((P * (∏ l, X (j l)) ^ m).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, coeff_abs_sum_mul_prod_X, ih]

theorem totalDegree_prod_X_le_card {σ : Type} {n : ℕ} (j : Fin n → σ) (s : Finset (Fin n)) :
    (∏ l ∈ s, (X (j l) : MvPolynomial σ ℤ)).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    omega

theorem bounded_mul_prod_X_pow {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    {n : ℕ} (j : Fin n → σ) (m : ℕ) : Bounded2 (g + m * n) (P * (∏ l, X (j l)) ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.1 ((totalDegree_pow _ _).trans ?_)), ?_⟩
  · have := totalDegree_prod_X_le_card j Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact Nat.mul_le_mul_left m this
  · rw [coeff_abs_sum_mul_prod_X_pow]
    exact h.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

theorem self_le_of_isGrowthFunction2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have h2 := hG.2 b
  omega

theorem add_le_growth2 {G : ℕ → ℕ} (hG : Good G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a + b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : 2 * c ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem mul_le_growth3 {G : ℕ → ℕ} (hG : Good G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a * b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : a * b ≤ (c + 2) ^ 2 := by
    calc a * b ≤ c * c := Nat.mul_le_mul ha hb
      _ ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem iterate_mono_in_count {G : ℕ → ℕ} (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hd : ∀ c, c ≤ G^[d] c := by
    intro c
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact (ih (Nat.le_add_right _ _)).trans (self_le_of_isGrowthFunction2 hG _)
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (hd b'))

abbrev NonzeroIndex {ι K : Type} [Zero K] (w : ι → K) : Type := {i // w i ≠ 0}

def prependOneToSelectedCoords {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L) :
    Fin (Nat.card (NonzeroIndex w) + 1) → L :=
  Fin.cons 1 fun j => w' ((Finite.equivFin (NonzeroIndex w)).symm j).1

def restrictIndex {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) (h : w i ≠ 0) :
    Fin (Nat.card (NonzeroIndex w) + 1) :=
  ((Finite.equivFin (NonzeroIndex w)) ⟨i, h⟩).succ

theorem restrictCoordinates_restrictIndex {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L)
    (i : ι) (h : w i ≠ 0) : prependOneToSelectedCoords w w' (restrictIndex w i h) = w' i := by
  simp only [prependOneToSelectedCoords, restrictIndex, Fin.cons_succ, Equiv.symm_apply_apply]

theorem prepend_one_selected_coords_ne_zero {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (j) :
    prependOneToSelectedCoords w w j ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [prependOneToSelectedCoords]
  · simp only [prependOneToSelectedCoords, Fin.cons_succ]
    exact ((Finite.equivFin (NonzeroIndex w)).symm j).2

theorem gen_restrictCoordinates_self {ι K : Type} [Fintype ι] [Field K] [CharZero K] (w : ι → K) :
    gen (prependOneToSelectedCoords w w) = gen w := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [prependOneToSelectedCoords, Fin.cons_zero]
      exact (IntermediateField.adjoin ℚ (Set.range w)).one_mem
    · simp only [prependOneToSelectedCoords, Fin.cons_succ]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    by_cases h : w i = 0
    · rw [h]
      exact zero_mem _
    · rw [← restrictCoordinates_restrictIndex w w i h]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩

def chartPairOfGenerators {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) : Pair where
  K := K
  M := Nat.card (NonzeroIndex w)
  x := prependOneToSelectedCoords w w
  x_zero := Fin.cons_zero _ _
  x_ne := prepend_one_selected_coords_ne_zero w
  auxProof := (gen_restrictCoordinates_self w).trans hw
  n := n
  shiftDerivation := shiftDerivation
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem chartPair_M_le_card {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) :
    (chartPairOfGenerators w hw shiftDerivation).M ≤ Fintype.card ι :=
  (Finite.card_subtype_le _).trans (Nat.card_eq_fintype_card).le

theorem chartPair_truncCount_eq_zero {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (w : ι → K) (hw : gen w = ⊤) {n : ℕ} (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) {F : Type}
    [Field F] [NumberField F] (y : Fin ((chartPairOfGenerators w hw shiftDerivation).M + 1) → F) :
    (chartPairOfGenerators w hw shiftDerivation).truncCount2 y = 0 := by
  unfold Pair.truncCount2
  have h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), ¬ (∀ j, ∃ b,
      v.valuation F (aeval y ((chartPairOfGenerators w hw shiftDerivation).g j)) <
        v.valuation F (y b) ^ (chartPairOfGenerators w hw shiftDerivation).deg j) := by
    intro v hWitness
    obtain ⟨b, hb⟩ := hWitness ⟨0, by simp [chartPairOfGenerators]⟩
    have h1 : aeval y ((chartPairOfGenerators w hw shiftDerivation).g ⟨0, by simp [chartPairOfGenerators]⟩) = 1 := map_one _
    rw [h1, map_one] at hb
    simp [chartPairOfGenerators] at hb
  rw [finsum_eq_zero_of_forall_eq_zero fun v => ?_, zero_div]
  have : IsEmpty _ := ⟨h v⟩
  exact finsum_of_isEmpty _

theorem specialises_restrictCoordinates {ι K F : Type} [Fintype ι] [Field K] [Field F] {w : ι → K}
    {w' : ι → F} (h : Specialises2 w w') : Specialises2 (prependOneToSelectedCoords w w) (prependOneToSelectedCoords w w') := by
  intro f hf
  have key : ∀ {R : Type} [CommRing R] (v : ι → R), prependOneToSelectedCoords w v =
      fun j => aeval v ((Fin.cons 1 fun j => X ((Finite.equivFin (NonzeroIndex w)).symm j).1 :
        Fin (Nat.card (NonzeroIndex w) + 1) → MvPolynomial ι ℤ) j) := by
    intro R _ v
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [prependOneToSelectedCoords]
  rw [key] at hf ⊢
  rw [← aeval_bind₁] at hf ⊢
  exact h _ hf

theorem logHeight_le_restrictCoordinates {ι K F κ : Type} [Fintype ι] [Finite κ] [Field K] [Field F]
    [NumberField F] (w : ι → K) (w' : ι → F) (v : κ → F)
    (hWitness : ∀ l, v l ≠ 0 → ∃ i, ∃ _ : w i ≠ 0, v l = w' i) :
    Height.logHeight v ≤ Height.logHeight (prependOneToSelectedCoords w w') := by
  rw [Height.logHeight_eq_logHeight_restrict_support v]
  have hc : ∀ l : Function.support v, ∃ j, v l.1 = prependOneToSelectedCoords w w' j := by
    intro l
    obtain ⟨i, hi, e⟩ := hWitness l.1 l.2
    exact ⟨restrictIndex w i hi, by rw [restrictCoordinates_restrictIndex, e]⟩
  choose f hf using hc
  have hvf : (fun l : Function.support v => v l.1) = prependOneToSelectedCoords w w' ∘ f := funext hf
  rw [hvf]
  exact Height.logHeight_comp_le f _

theorem coord_eq_zero_iff_X_mem_ideal {k : Type} [Field k] (V : ImportedProjVariety k) (i : Fin (V.M + 1)) :
    V.coord2 i = 0 ↔ X i ∈ V.ideal := by
  rw [ImportedProjVariety.coord2, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem gen_indeterminateValues_eq_top {k : Type} [Field k] [NumberField k] (V : ImportedProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    gen (indeterminateValues2 V θ hb) = ⊤ := by
  set w := indeterminateValues2 V θ hb with hw
  have hb' : V.coord2 b ≠ 0 := fun h => hb ((coord_eq_zero_iff_X_mem_ideal V b).1 h)
  have hk : ∀ c : k, algebraMap k V.functionField2 c ∈ gen w := by
    intro c
    have hle : IntermediateField.adjoin ℚ {θ} ≤
        (gen w).comap (algebraMap k V.functionField2).toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    rw [hθ] at hle
    exact hle IntermediateField.mem_top
  let shareChannel : IntermediateField k V.functionField2 := (gen w).toSubfield.toIntermediateField hk
  have hle : V.functionField2 ≤ shareChannel.map V.functionField2.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro y ⟨i, j, hj, rfl⟩
    have hj' : V.coord2 j ≠ 0 := fun h => hj ((coord_eq_zero_iff_X_mem_ideal V j).1 h)
    refine ⟨w (some i) / w (some j), ?_, ?_⟩
    · change _ ∈ gen w
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩)
        (IntermediateField.subset_adjoin ℚ _ ⟨some j, rfl⟩)
    · change ((w (some i) / w (some j) : V.functionField2) : V.FracField2) = _
      rw [IntermediateField.coe_div]
      change V.coord2 i / V.coord2 b / (V.coord2 j / V.coord2 b) = V.coord2 i / V.coord2 j
      field_simp
  rw [eq_top_iff]
  intro a _
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]
  exact ha'

theorem indeterminateValues_some_eq_zero_iff {k : Type} [Field k] (V : ImportedProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (i : Fin (V.M + 1)) :
    indeterminateValues2 V θ hb (some i) = 0 ↔ X i ∈ V.ideal := by
  have hb' : V.coord2 b ≠ 0 := fun h => hb ((coord_eq_zero_iff_X_mem_ideal V b).1 h)
  have key : ((indeterminateValues2 V θ hb (some i) : V.functionField2) : V.FracField2) =
      V.coord2 i / V.coord2 b := rfl
  rw [← coord_eq_zero_iff_X_mem_ideal V i, ← ZeroMemClass.coe_eq_zero, key, div_eq_zero_iff, or_iff_left hb']

theorem map_aeval_int8 {σ S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (g : σ → S)
    (p : MvPolynomial σ ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  rw [map_aeval, RingHom.ext_int (φ.comp (algebraMap ℤ S)) (algebraMap ℤ T)]
  rfl

section Evaluation

variable {k : Type} [Field k] (V : ImportedProjVariety k)

noncomputable def toFracField3 : MvPolynomial (Fin (V.M + 1)) k →+* V.FracField2 :=
  (algebraMap (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField2).comp
    (Ideal.Quotient.mk V.ideal)

theorem toFracField_eq_zero_iff (P : MvPolynomial (Fin (V.M + 1)) k) :
    toFracField3 V P = 0 ↔ P ∈ V.ideal := by
  rw [toFracField3, RingHom.comp_apply,
    map_eq_zero_iff _ (IsFractionRing.injective _ V.FracField2), Ideal.Quotient.eq_zero_iff_mem]

theorem toFracField_C (c : k) : toFracField3 V (C c) = algebraMap k V.FracField2 c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.FracField2,
    ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
  rfl

variable {F : Type} [Field F] [Algebra k F]

theorem toFracField_ne_zero_of_aeval_ne_zero {x : Fin (V.M + 1) → F} (hx : V.IsPoint2 x)
    {Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) : toFracField3 V Q ≠ 0 :=
  fun h => hQ (hx.2 Q ((toFracField_eq_zero_iff V Q).1 h))

theorem aeval_div_eq_of_fraction_eq {x : Fin (V.M + 1) → F} (hx : V.IsPoint2 x)
    {P Q P' Q' : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) (hQ' : aeval x Q' ≠ 0)
    (h : toFracField3 V P / toFracField3 V Q = toFracField3 V P' / toFracField3 V Q') :
    aeval x P / aeval x Q = aeval x P' / aeval x Q' := by
  rw [div_eq_div_iff (toFracField_ne_zero_of_aeval_ne_zero V hx hQ) (toFracField_ne_zero_of_aeval_ne_zero V hx hQ'), ← map_mul,
    ← map_mul, ← sub_eq_zero, ← map_sub, toFracField_eq_zero_iff] at h
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact hx.2 _ h

noncomputable def localRingAtPoint (x : Fin (V.M + 1) → F) (hx : V.IsPoint2 x) :
    Subring V.FracField2 where
  carrier := {f | ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
    f = toFracField3 V P / toFracField3 V Q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ (toFracField_ne_zero_of_aeval_ne_zero V hx hQ) (toFracField_ne_zero_of_aeval_ne_zero V hx hQ')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩

noncomputable def evalFracFieldAt (x : Fin (V.M + 1) → F) (f : V.FracField2) : F := by
  classical
  exact if h : ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
      f = toFracField3 V P / toFracField3 V Q then
    aeval x h.choose / aeval x h.choose_spec.choose else 0

theorem fractionValue_div {x : Fin (V.M + 1) → F} (hx : V.IsPoint2 x)
    {P Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) :
    evalFracFieldAt V x (toFracField3 V P / toFracField3 V Q) = aeval x P / aeval x Q := by
  have h : ∃ P' Q' : MvPolynomial (Fin (V.M + 1)) k, aeval x Q' ≠ 0 ∧
      toFracField3 V P / toFracField3 V Q = toFracField3 V P' / toFracField3 V Q' := ⟨P, Q, hQ, rfl⟩
  unfold evalFracFieldAt
  split_ifs with h'
  · exact aeval_div_eq_of_fraction_eq V hx h'.choose_spec.choose_spec.1 hQ h'.choose_spec.choose_spec.2.symm
  · exact absurd h h'

noncomputable def evaluationHom2 (x : Fin (V.M + 1) → F) (hx : V.IsPoint2 x) :
    localRingAtPoint V x hx →+* F where
  toFun f := evalFracFieldAt V x f
  map_one' := by
    have h := fractionValue_div V hx (P := 1) (Q := 1) (by simp)
    simpa using h
  map_zero' := by
    have h := fractionValue_div V hx (P := 0) (Q := 1) (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have hQLe3 : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change evalFracFieldAt V x (toFracField3 V P / toFracField3 V Q * (toFracField3 V P' / toFracField3 V Q'))
      = evalFracFieldAt V x (toFracField3 V P / toFracField3 V Q) *
        evalFracFieldAt V x (toFracField3 V P' / toFracField3 V Q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, fractionValue_div V hx hQLe3, fractionValue_div V hx hQ,
      fractionValue_div V hx hQ', map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have hQLe3 : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change evalFracFieldAt V x (toFracField3 V P / toFracField3 V Q + toFracField3 V P' / toFracField3 V Q')
      = evalFracFieldAt V x (toFracField3 V P / toFracField3 V Q) +
        evalFracFieldAt V x (toFracField3 V P' / toFracField3 V Q')
    rw [div_add_div _ _ (toFracField_ne_zero_of_aeval_ne_zero V hx hQ) (toFracField_ne_zero_of_aeval_ne_zero V hx hQ'), ← map_mul,
      ← map_mul, ← map_mul, ← map_add, fractionValue_div V hx hQLe3, fractionValue_div V hx hQ,
      fractionValue_div V hx hQ', div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]

theorem localEvalHom_div {x : Fin (V.M + 1) → F} (hx : V.IsPoint2 x)
    (P Q : MvPolynomial (Fin (V.M + 1)) k) (hQ : aeval x Q ≠ 0) :
    evaluationHom2 V x hx ⟨toFracField3 V P / toFracField3 V Q, P, Q, hQ, rfl⟩ = aeval x P / aeval x Q :=
  fractionValue_div V hx hQ

end Evaluation

theorem specialises_indeterminateValues_dehomogenize {k : Type} [Field k] (V : ImportedProjVariety k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {F : Type} [Field F] [Algebra k F]
    (x : Fin (V.M + 1) → F) (hx : V.IsPoint2 x) (hxb : x b ≠ 0) :
    Specialises2 (indeterminateValues2 V θ hb) (fun o => o.elim (algebraMap k F θ) fun i => x i / x b) := by
  intro f hf
  have h1 : aeval x (1 : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simp
  have hBAux2 : aeval x (X b : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simpa using hxb
  let z : Option (Fin (V.M + 1)) → localRingAtPoint V x hx := fun o => o.elim
    ⟨toFracField3 V (C θ) / toFracField3 V 1, C θ, 1, h1, rfl⟩
    fun i => ⟨toFracField3 V (X i) / toFracField3 V (X b), X i, X b, hBAux2, rfl⟩
  have hz : ∀ o, (localRingAtPoint V x hx).subtype (z o) =
      (V.functionField2.val : V.functionField2 →+* V.FracField2) (indeterminateValues2 V θ hb o) := by
    rintro (_ | i)
    · change toFracField3 V (C θ) / toFracField3 V 1 = _
      rw [toFracField_C, map_one, div_one]
      rfl
    · rfl
  have hRealization : ∀ o, evaluationHom2 V x hx (z o) = o.elim (algebraMap k F θ) fun i => x i / x b := by
    rintro (_ | i)
    · change evaluationHom2 V x hx ⟨toFracField3 V (C θ) / toFracField3 V 1, C θ, 1, h1, rfl⟩ = _
      rw [localEvalHom_div V hx _ _ h1]
      simp
    · change evaluationHom2 V x hx ⟨toFracField3 V (X i) / toFracField3 V (X b), X i, X b, hBAux2, rfl⟩ = _
      rw [localEvalHom_div V hx _ _ hBAux2]
      simp
  have h2 := map_aeval_int8 (V.functionField2.val : V.functionField2 →+* V.FracField2)
    (indeterminateValues2 V θ hb) f
  have h3 := map_aeval_int8 (localRingAtPoint V x hx).subtype z f
  rw [show (fun i => (localRingAtPoint V x hx).subtype (z i)) =
    fun i => (V.functionField2.val : V.functionField2 →+* V.FracField2) (indeterminateValues2 V θ hb i) from
      funext hz, ← h2, hf, map_zero] at h3
  have hZeroTerm : aeval z f = 0 := Subtype.ext h3
  have e3 := map_aeval_int8 (evaluationHom2 V x hx) z f
  rw [hZeroTerm, map_zero] at e3
  rw [show (fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b) =
    fun i => evaluationHom2 V x hx (z i) from funext fun o => (hRealization o).symm]
  exact e3.symm


end ArithmeticCore.V.SchemeSetting2.ChartHeightSupport
