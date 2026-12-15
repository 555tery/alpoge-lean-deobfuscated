/- Reading edition
Defines ultrafilter-eventual specializations of a ℚ̄-algebra into number fields, maps it
into the ultrapower germ ring, and shows polynomial relations, heights growth, and
projective limits transfer between sequences and generic points.
-/

import P.AdditionalResults.F.FinitePlaceHeightsAndOrbitZeros
import P.AdditionalResults.P.PlaceOrdersOfProjectivePointsAndCurves

namespace E291425
open MvPolynomial NumberField Height Filter
noncomputable section

structure UltrafilterSpecialization2 (U : Ultrafilter ℕ) (Φ : Type) [Field Φ] [Algebra Qbar Φ] where
  val : ℕ → Φ → Qbar
  add : ∀ a b, ∀ᶠ n in U, val n (a + b) = val n a + val n b
  mul : ∀ a b, ∀ᶠ n in U, val n (a * b) = val n a * val n b
  const : ∀ c, ∀ᶠ n in U, val n (algebraMap Qbar Φ c) = c
  field : ∀ G : Finset Φ, ∃ K : Subfield Qbar, NumberField K ∧ ∀ u ∈ G, ∀ᶠ n in U, val n u ∈ K

open Classical in
def toSubfieldOrZero (K : Subfield Qbar) (c : Qbar) : K := if h : c ∈ K then ⟨c, h⟩ else 0

theorem toSubfield_coe_of_mem {K : Subfield Qbar} {c : Qbar} (h : c ∈ K) : (toSubfieldOrZero K c : Qbar) = c := by simp [toSubfieldOrZero, h]
@[simp] theorem toSubfield_coe {K : Subfield Qbar} (c : K) : toSubfieldOrZero K c = c := by simp [toSubfieldOrZero]
theorem exists_number_field_containing_finset (s : Finset Qbar) : ∃ K : Subfield Qbar, NumberField K ∧ ∀ c ∈ s, c ∈ K := by
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have h : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set Qbar)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ⟨(IntermediateField.adjoin ℚ (s : Set Qbar)).toSubfield, { to_finiteDimensional := h },
    fun c hc => IntermediateField.subset_adjoin ℚ (s : Set Qbar) hc⟩
theorem numberField_sup (K K' : Subfield Qbar) [NumberField K] [NumberField K'] : NumberField ↥(K ⊔ K') := by
  let E : IntermediateField ℚ Qbar := K.toIntermediateField fun q => SubfieldClass.ratCast_mem K q
  let E' : IntermediateField ℚ Qbar := K'.toIntermediateField fun q => SubfieldClass.ratCast_mem K' q
  have h1 : FiniteDimensional ℚ E := NumberField.to_finiteDimensional (K := K)
  have h2 : FiniteDimensional ℚ E' := NumberField.to_finiteDimensional (K := K')
  have h : FiniteDimensional ℚ ↥(E ⊔ E') := IntermediateField.finiteDimensional_sup E E'
  have e : (E ⊔ E').toSubfield = K ⊔ K' := IntermediateField.sup_toSubfield E E'
  rw [← e]
  exact { to_finiteDimensional := h }
theorem exists_homogeneous_lift_of_coeff_mem {σ : Type} (K : Subfield Qbar) (A : MvPolynomial σ Qbar) (h : ∀ α, A.coeff α ∈ K) :
    ∃ A' : MvPolynomial σ K, map K.subtype A' = A ∧ ∀ m, A.IsHomogeneous m → A'.IsHomogeneous m := by
  obtain ⟨A', hA'⟩ : ∃ A' : MvPolynomial σ K, map K.subtype A' = A := by
    refine ⟨∑ α ∈ A.support, monomial α (toSubfieldOrZero K (A.coeff α)), ?_⟩
    rw [map_sum]
    conv_rhs => rw [A.as_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, Subfield.coe_subtype, toSubfield_coe_of_mem (h α)]
  refine ⟨A', hA', fun m hm d hd => hm ?_⟩
  rw [← hA', coeff_map]
  exact (map_ne_zero K.subtype).2 hd

abbrev QBarGerm (U : Ultrafilter ℕ) : Type := Germ (U : Filter ℕ) Qbar

instance germAlgebra5 (U : Ultrafilter ℕ) : Algebra Qbar (QBarGerm U) where
  algebraMap := (Germ.coeRingHom (U : Filter ℕ)).comp (Pi.constRingHom ℕ Qbar)
  commutes' _ _ := mul_comm _ _
  smul_def' _ x := Germ.inductionOn x fun _ => rfl

theorem aeval_ultrapower_eq_eval (U : Ultrafilter ℕ) {ι : Type} (w : ℕ → ι → Qbar) (A : MvPolynomial ι Qbar) :
    aeval (fun i => ((fun n => w n i : ℕ → Qbar) : QBarGerm U)) A = ((fun n => eval (w n) A : ℕ → Qbar) : QBarGerm U) := by
  induction A using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]; rfl

theorem eval_smul_homogeneous4 {ι : Type} {A : MvPolynomial ι Qbar} {m : ℕ} (h : A.IsHomogeneous m) (c : Qbar)
    (y : ι → Qbar) : eval (fun i => c * y i) A = c ^ m * eval y A := aeval_smul_of_is_homogeneous h c y

theorem adjoin_range_eq_top_of_le_adjoin_coe {L κ : Type} [Field L] [Algebra Qbar L] {F : IntermediateField Qbar L} (y : κ → F)
    (h : F ≤ IntermediateField.adjoin Qbar (Set.range fun i => (y i : L))) :
    IntermediateField.adjoin Qbar (Set.range y) = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  have e := IntermediateField.adjoin_map Qbar (Set.range y) F.val
  rw [← Set.range_comp] at e
  obtain ⟨v, hWitness, e2⟩ := (e.ge (h u.2) : (u : L) ∈ (IntermediateField.adjoin Qbar (Set.range y)).map F.val)
  exact (Subtype.ext e2 : v = u) ▸ hWitness

namespace UltrafilterSpecialization2
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra Qbar Φ] (σ : UltrafilterSpecialization2 U Φ)

theorem eventually_val_one : ∀ᶠ n in U, σ.val n 1 = 1 := by simpa using σ.const 1
theorem eventually_val_zero : ∀ᶠ n in U, σ.val n 0 = 0 := by simpa using σ.const 0

def toGerm2 : Φ →ₐ[Qbar] QBarGerm U where
  toFun u := ((fun n => σ.val n u : ℕ → Qbar) : QBarGerm U)
  map_one' := Germ.coe_eq.2 σ.eventually_val_one
  map_mul' a b := Germ.coe_eq.2 (σ.mul a b)
  map_zero' := Germ.coe_eq.2 σ.eventually_val_zero
  map_add' a b := Germ.coe_eq.2 (σ.add a b)
  commutes' c := Germ.coe_eq.2 (σ.const c)

theorem eventually_val_neg (a : Φ) : ∀ᶠ n in U, σ.val n (-a) = -σ.val n a := Germ.coe_eq.1 (map_neg σ.toGerm2 a)
theorem eventually_val_inv (a : Φ) : ∀ᶠ n in U, σ.val n a⁻¹ = (σ.val n a)⁻¹ := Germ.coe_eq.1 (map_inv₀ σ.toGerm2 a)
theorem eventually_val_pow (a : Φ) (i : ℕ) : ∀ᶠ n in U, σ.val n (a ^ i) = σ.val n a ^ i :=
  Germ.coe_eq.1 (map_pow σ.toGerm2 a i)
theorem eventually_val_sum {ι : Type} (s : Finset ι) (a : ι → Φ) :
    ∀ᶠ n in U, σ.val n (∑ i ∈ s, a i) = ∑ i ∈ s, σ.val n (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using σ.eventually_val_zero
  | insert i s hi ih =>
    filter_upwards [ih, σ.add (a i) (∑ i ∈ s, a i)] with n h1 h2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h2, h1]
theorem eventually_val_polynomial_aeval (t : Φ) (p : Polynomial Qbar) :
    ∀ᶠ n in U, σ.val n (Polynomial.aeval t p) = p.eval (σ.val n t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, σ.add (Polynomial.aeval t p) (Polynomial.aeval t q)] with n h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.eval_add]
  | monomial i c =>
    filter_upwards [σ.mul (algebraMap Qbar Φ c) (t ^ i), σ.const c, σ.eventually_val_pow t i] with n h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.eval_monomial]

def eventualPreimage (K : Subfield Qbar) : Subfield Φ where
  carrier := {u | ∀ᶠ n in U, σ.val n u ∈ K}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.mul a b] with n h1 h2 h3 using h3 ▸ mul_mem h1 h2
  one_mem' := σ.eventually_val_one.mono fun n h => h ▸ one_mem K
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.add a b] with n h1 h2 h3 using h3 ▸ add_mem h1 h2
  zero_mem' := σ.eventually_val_zero.mono fun n h => h ▸ zero_mem K
  neg_mem' {a} ha := by
    filter_upwards [ha, σ.eventually_val_neg a] with n h1 h2 using h2 ▸ neg_mem h1
  inv_mem' a ha := by
    filter_upwards [ha, σ.eventually_val_inv a] with n h1 h2 using h2 ▸ inv_mem h1

def valInSubfield (K : Subfield Qbar) (n : ℕ) (u : Φ) : K := toSubfieldOrZero K (σ.val n u)

def MatchesUpToScalar {ι : Type} (y : ι → Φ) (z : ℕ → ι → Qbar) : Prop :=
  ∀ᶠ n in U, ∃ c : Qbar, c ≠ 0 ∧ ∀ i, z n i = c * σ.val n (y i)

theorem algebraMap_mem_eventual_iff {K : Subfield Qbar} {c : Qbar} : algebraMap Qbar Φ c ∈ σ.eventualPreimage K ↔ c ∈ K := by
  refine ⟨fun h => ?_, fun h => (σ.const c).mono fun n e => by rw [e]; exact h⟩
  obtain ⟨n, h1, h2⟩ := (Eventually.and h (σ.const c)).exists
  exact h2 ▸ h1
theorem eventually_val_ne_zero {u : Φ} (hu : u ≠ 0) : ∀ᶠ n in U, σ.val n u ≠ 0 :=
  Ultrafilter.eventually_not.2 fun h => (map_ne_zero σ.toGerm2).2 hu (Germ.coe_eq.2 h)
theorem eventually_val_aeval {ι : Type} (y : ι → Φ) (A : MvPolynomial ι Qbar) :
    ∀ᶠ n in U, σ.val n (aeval y A) = eval (fun i => σ.val n (y i)) A :=
  Germ.coe_eq.1 ((comp_aeval_apply y σ.toGerm2 A).trans (aeval_ultrapower_eq_eval U (fun n i => σ.val n (y i)) A))
theorem eventually_preserves_all_polynomial_relations {ι : Type} [Finite ι] (y : ι → Φ) :
    ∀ᶠ n in U, ∀ A : MvPolynomial ι Qbar, aeval y A = 0 → eval (fun i => σ.val n (y i)) A = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (aeval y : MvPolynomial ι Qbar →ₐ[Qbar] Φ))
  filter_upwards [(eventually_all_finset s).2 fun A _ => σ.eventually_val_aeval y A, σ.eventually_val_zero] with n h1 h2 A hA
  refine (Submodule.span_le (p := RingHom.ker (eval fun i => σ.val n (y i)))).2 (fun B hB => ?_) (hs.ge hA)
  have h3 : aeval y B = 0 := hs.le (Submodule.subset_span hB)
  have h4 := h1 B hB
  rw [h3, h2] at h4
  exact h4.symm
theorem toSubfield_aeval_map {K : Subfield Qbar} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.eventualPreimage K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.valInSubfield K n (aeval y (map K.subtype A)) = eval (fun i => σ.valInSubfield K n (y i)) A := by
  have key : ∀ᶠ n in U, eval (fun i => σ.val n (y i)) (map K.subtype A) =
      K.subtype (eval (fun i => σ.valInSubfield K n (y i)) A) := by
    induction A using MvPolynomial.induction_on with
    | C c => exact Eventually.of_forall fun n => by simp
    | add p q hp hq =>
      filter_upwards [hp, hq] with n h1 h2
      simp only [map_add, h1, h2]
    | mul_X p i hp =>
      filter_upwards [hp, hy i] with n h1 h2
      simp only [map_mul, h1, map_X, eval_X]
      rw [Subfield.coe_subtype, valInSubfield, toSubfield_coe_of_mem h2]
  filter_upwards [key, σ.eventually_val_aeval y (map K.subtype A)] with n h1 h2
  rw [valInSubfield, h2, h1]
  exact toSubfield_coe _
theorem toSubfield_aeval_int {K : Subfield Qbar} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.eventualPreimage K) (A : MvPolynomial ι ℤ) :
    ∀ᶠ n in U, σ.valInSubfield K n (aeval y A) = aeval (fun i => σ.valInSubfield K n (y i)) A := by
  have h := σ.toSubfield_aeval_map y hy (map (algebraMap ℤ K) A)
  rw [MvPolynomial.map_map, RingHom.ext_int (K.subtype.comp (algebraMap ℤ K)) (algebraMap ℤ Qbar), aeval_map_algebraMap] at h
  exact h.mono fun n e => by rw [e, eval_map, aeval_def]
theorem toSubfield_eval_map {K : Subfield Qbar} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.eventualPreimage K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.valInSubfield K n (aeval y (map K.subtype A)) = eval (fun i => σ.valInSubfield K n (y i)) A := σ.toSubfield_aeval_map y hy A
theorem MatchesUpToScalar.aeval_eq_zero_iff_eventually {σ : UltrafilterSpecialization2 U Φ} {ι : Type} {y : ι → Φ} {z : ℕ → ι → Qbar} (h : σ.MatchesUpToScalar y z)
    {A : MvPolynomial ι Qbar} {r : ℕ} (hA : A.IsHomogeneous r) : aeval y A = 0 ↔ ∀ᶠ n in U, eval (z n) A = 0 := by
  have key : ∀ᶠ n in U, (eval (z n) A = 0 ↔ σ.val n (aeval y A) = 0) := by
    filter_upwards [h, σ.eventually_val_aeval y A] with n ⟨c, hc, e⟩ h2
    rw [show z n = fun i => c * σ.val n (y i) from funext e, eval_smul_homogeneous4 hA, h2, mul_eq_zero,
      or_iff_right (pow_ne_zero _ hc)]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0] at key
    filter_upwards [key, σ.eventually_val_zero] with n h1 h2 using h1.2 h2
  · by_contra hNonzero
    obtain ⟨n, h1, h2, h3⟩ := (key.and (h0.and (σ.eventually_val_ne_zero hNonzero))).exists
    exact h3 (h1.1 h2)
theorem tendsto_height_specialization {t : Φ} (ht : Transcendental Qbar t) (K : Subfield Qbar) [NumberField K] (hK : t ∈ σ.eventualPreimage K) :
    Tendsto (fun n => logHeight₁ (σ.valInSubfield K n t)) U atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have hfin : {x : K | logHeight₁ x ≤ B}.Finite := Northcott.finite_le B
  have h1 : ∀ c : K, ∀ᶠ n in U, σ.valInSubfield K n t ≠ c := fun c => by
    have h0 : t + -algebraMap Qbar Φ c ≠ 0 := fun e =>
      ht (by rw [add_neg_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    filter_upwards [hK, σ.eventually_val_ne_zero h0, σ.add t (-algebraMap Qbar Φ c), σ.eventually_val_neg (algebraMap Qbar Φ c),
      σ.const c] with n a1 a2 a3 hLeadNe9 hSumEq46 e
    rw [a3, hLeadNe9, hSumEq46, ← e, valInSubfield, toSubfield_coe_of_mem a1, add_neg_cancel] at a2
    exact a2 rfl
  filter_upwards [(eventually_all_finite hfin).2 fun c _ => h1 c] with n hn
  by_contra hlt
  exact hn _ (not_le.1 hlt).le rfl
theorem eventually_log_height_le_mul_of_transcendental [OneVariableFunctionField Qbar Φ] {t : Φ} (ht : Transcendental Qbar t) (u : Φ) : ∃ (c : ℝ) (G : Finset Φ),
    ∀ (K : Subfield Qbar) [NumberField K], (∀ g ∈ G, g ∈ σ.eventualPreimage K) →
      ∀ᶠ n in U, logHeight₁ (σ.valInSubfield K n u) ≤ c * logHeight₁ (σ.valInSubfield K n t) := by
  classical
  have := finiteDimensional_adjoin_transcendental2 ht
  obtain ⟨g, hg, hgu⟩ : IsAlgebraic (Algebra.adjoin Qbar {t}) u :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (IsAlgebraic.of_finite _ u)
  have hex : ∀ i : Fin (g.natDegree + 1), ∃ p : Polynomial Qbar, Polynomial.aeval t p = (g.coeff i : Φ) :=
    fun i => (Algebra.adjoin_singleton_eq_range_aeval Qbar t).le (g.coeff i).2
  choose p hp using hex
  have hrel : ∑ i, Polynomial.aeval t (p i) * u ^ (i : ℕ) = 0 := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range] at hgu
    rw [← hgu]
    exact Finset.sum_congr rfl fun i _ => by rw [hp]; rfl
  have hlast : Polynomial.aeval t (p (Fin.last _)) ≠ 0 := by
    rw [hp]
    exact fun e => Polynomial.leadingCoeff_ne_zero.2 hg (Subtype.ext e)
  generalize g.natDegree = d at p hrel hlast
  refine ⟨∑ i, (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) + 1, insert t (insert u
    ((Finset.univ.biUnion fun i => (p i).coeffs).image (algebraMap Qbar Φ))), fun K _ hG => ?_⟩
  have weightedDegreeBudget := hG t (Finset.mem_insert_self _ _)
  have hAdjoinAux := hG u (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hex : ∀ i, ∃ q : Polynomial K, q.map K.subtype = p i := fun i => by
    refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ?_)
    by_cases h0 : (p i).coeff j = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact ⟨⟨_, σ.algebraMap_mem_eventual_iff.1 (hG _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ _, Polynomial.coeff_mem_coeffs h0⟩)))))⟩, rfl⟩
  choose q hq using hex
  have hdeg : ∀ i, (q i).natDegree = (p i).natDegree := fun i => by
    rw [← hq i, Polynomial.natDegree_map]
  choose C hC using fun i => polynomial_eval_height_bound (q i)
  obtain ⟨C0, hCNonneg⟩ := root_height_le_coeff_height_add (K := K) (n := d)
  filter_upwards [weightedDegreeBudget, hAdjoinAux, eventually_all.2 fun i => σ.eventually_val_polynomial_aeval t (p i), σ.eventually_val_ne_zero hlast,
    σ.eventually_val_sum Finset.univ fun i => Polynomial.aeval t (p i) * u ^ (i : ℕ), σ.eventually_val_zero,
    eventually_all.2 fun i : Fin (d + 1) => σ.mul (Polynomial.aeval t (p i)) (u ^ (i : ℕ)),
    eventually_all.2 fun i : Fin (d + 1) => σ.eventually_val_pow u i,
    (σ.tendsto_height_specialization ht K weightedDegreeBudget).eventually_ge_atTop (∑ i, (C i + C (Fin.last d)) + C0)]
    with n a1 a2 a3 hLeadNe9 hSumEq46 hZeroEq3 a7 hValEq38 ground_dominates_nine_ack_iterates
  have b1 : ∀ i, K.subtype ((q i).eval (σ.valInSubfield K n t)) = σ.val n (Polynomial.aeval t (p i)) := fun i => by
    rw [a3 i, ← hq i, ← toSubfield_coe_of_mem a1]
    exact (Polynomial.eval_map_apply K.subtype _).symm
  have b2 : (q (Fin.last d)).eval (σ.valInSubfield K n t) ≠ 0 := fun e => hLeadNe9 (by rw [← b1, e, map_zero])
  have first_index_card_le_two_pow_T := hCNonneg (fun i => (q i).eval (σ.valInSubfield K n t)) (σ.valInSubfield K n u) (fun e => b2 (congrFun e _))
    (K.subtype.injective (by
      rw [hrel, hZeroEq3] at hSumEq46
      rw [map_zero, map_sum, hSumEq46]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, b1, a7, hValEq38, Subfield.coe_subtype, valInSubfield, toSubfield_coe_of_mem a2]))
  have first_construction_cost_le_size := (log_height_le_sum_ratio_heights (fun i => (q i).eval (σ.valInSubfield K n t)) b2).trans (Finset.sum_le_sum
    (g := fun i => (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) * logHeight₁ (σ.valInSubfield K n t) +
      (C i + C (Fin.last d))) fun i _ => by
    have c1 := hC i (σ.valInSubfield K n t)
    have c2 := hC (Fin.last d) (σ.valInSubfield K n t)
    have finiteness_branch_of_auxiliary_results := logHeight₁_mul_le ((q i).eval (σ.valInSubfield K n t)) ((q (Fin.last d)).eval (σ.valInSubfield K n t))⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at finiteness_branch_of_auxiliary_results
    rw [hdeg] at c1 c2
    linarith)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at first_construction_cost_le_size
  linarith
end UltrafilterSpecialization2

theorem dimAtMostOne_of_form {A : ArithmeticCompatibleForms Qbar 2} (hA : CoordDual A) : HasDimAtMostOne {A} := by
  intro L _ _ y b hb h
  by_contra hlt
  let y' : Fin 2 → IntermediateField.adjoin Qbar (Set.range y) := fun j =>
    ⟨y (b.succAbove j), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩
  have htop : IntermediateField.adjoin Qbar (Set.range y') = ⊤ := by
    refine adjoin_range_eq_top_of_le_adjoin_coe y' (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
    · rw [hb]; exact one_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin Qbar (Set.range y')) (IntermediateField.adjoin Qbar (Set.range y)) :=
    ⟨fun u => IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_algebraMap (⟨u, htop.ge trivial⟩ : IntermediateField.adjoin Qbar (Set.range y')))⟩
  have : FaithfulSMul Qbar (IntermediateField.adjoin Qbar (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have hind : AlgebraicIndependent Qbar fun j => y (b.succAbove j) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite Qbar y' (by
      rw [Cardinal.mk_fin]
      exact Cardinal.two_le_iff_one_lt.2 (not_le.1 hlt))).1.map' (f := IntermediateField.val _)
      Subtype.val_injective
  let r : Fin 3 → MvPolynomial (Fin 2) Qbar := Fin.insertNth b 1 X
  have hr : ∀ (M : Type) [Field M] [Algebra Qbar M] (x : Fin 3 → M), x b = 1 →
      aeval (fun j => x (b.succAbove j)) (aeval r A) = aeval x A := fun M _ _ x hx => by
    have e : (fun i => aeval (fun j => x (b.succAbove j)) (r i)) = x := funext fun i => by
      rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
      · simp [r, hx]
      · simp [r]
    rw [comp_aeval_apply, e]
  have h0 : aeval r A = 0 := algebraicIndependent_iff.1 hind _ ((hr L y hb).trans (h A rfl))
  refine mul_ne_zero hA.1 (X_ne_zero b) (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro hx
  have h1 := hr Qbar (fun i => (x b)⁻¹ * x i) (inv_mul_cancel₀ hx)
  rw [h0, map_zero] at h1
  exact (mul_eq_zero.1 (h1.trans (eval_smul_homogeneous4 hA.2 _ x)).symm).resolve_left (pow_ne_zero _ (inv_ne_zero hx))

theorem exists_numberField_rep_of_adjoin (U : Ultrafilter ℕ) (K : Subfield Qbar) [NumberField K] {ι : Type} (w : ℕ → ι → Qbar)
    (hw : ∀ n i, w n i ∈ K) (g : QBarGerm U)
    (hg : g ∈ IntermediateField.adjoin Qbar (Set.range fun i => ((fun n => w n i : ℕ → Qbar) : QBarGerm U))) :
    ∃ (K' : Subfield Qbar) (f : ℕ → Qbar), NumberField K' ∧ (f : QBarGerm U) = g ∧ ∀ n, f n ∈ K' := by
  induction hg using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨K, _, inferInstance, rfl, fun n => hw n i⟩
  | algebraMap c =>
    obtain ⟨K', h1, h2⟩ := exists_number_field_containing_finset {c}
    exact ⟨K', fun _ => c, h1, rfl, fun _ => h2 c (Finset.mem_singleton_self c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 + f2, numberField_sup K1 K2, rfl, fun n =>
      add_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩
  | inv x _ hx =>
    obtain ⟨K1, f1, h0, rfl, h1⟩ := hx
    exact ⟨K1, f1⁻¹, h0, rfl, fun n => inv_mem (h1 n)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 * f2, numberField_sup K1 K2, rfl, fun n =>
      mul_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩

theorem exists_witt_family_specializing_to_sequence {N : ℕ} (U : Ultrafilter ℕ) (K : Subfield Qbar) [NumberField K] (z : ℕ → Fin (N + 1) → Qbar)
    (hK : ∀ n i, z n i ∈ K) (hz : ∀ p : Fin (N + 1) → Qbar, ∀ᶠ n in U, ∀ c : Qbar, z n ≠ c • p)
    (W : Set (ArithmeticCompatibleForms Qbar N)) (hW : AllHomogeneous W) (hd : HasDimAtMostOne W) (h : ∀ᶠ n in U, ∀ A ∈ W, eval (z n) A = 0) :
    ∃ (P : CoordinateFamily Qbar N) (σ : UltrafilterSpecialization2 U P.Φ), σ.MatchesUpToScalar P.y z := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ n in U, z n b ≠ 0 := by
    by_contra hcon
    have h1 : ∀ b, ∀ᶠ n in U, z n b = 0 := fun b =>
      (Ultrafilter.eventually_not.2 fun h => hcon ⟨b, h⟩).mono fun n h => not_not.1 h
    obtain ⟨n, h2, h3⟩ := ((eventually_all.2 h1).and (hz 0)).exists
    exact h3 0 (funext fun i => by simpa using h2 i)
  let w : ℕ → Fin (N + 1) → Qbar := fun n i => (z n b)⁻¹ * z n i
  let Y : Fin (N + 1) → QBarGerm U := fun i => ((fun n => w n i : ℕ → Qbar) : QBarGerm U)
  have hY : Y b = 1 := Germ.coe_eq.2 (hb.mono fun n h => inv_mul_cancel₀ h)
  let Φ := IntermediateField.adjoin Qbar (Set.range Y)
  let y : Fin (N + 1) → Φ := fun i => ⟨Y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin Qbar (Set.range y) = ⊤ := adjoin_range_eq_top_of_le_adjoin_coe y le_rfl
  have hStepError : Algebra.trdeg Qbar Φ ≤ 1 := hd (QBarGerm U) Y b hY fun A hA => by
    obtain ⟨m, hm⟩ := hW A hA
    refine (aeval_ultrapower_eq_eval U w A).trans (Germ.coe_eq.2 (h.mono fun n hn => ?_))
    exact (eval_smul_homogeneous4 hm _ _).trans (by rw [hn A hA, mul_zero])
  obtain ⟨i0, hiBound3⟩ : ∃ i, Transcendental Qbar (y i) := by
    by_contra hcon
    have h1 : ∀ i, ∃ c : Qbar, ∀ᶠ n in U, w n i = c := fun i => by
      by_contra h2
      exact hcon ⟨i, transcendental_iff_ne_algebra_map.2 fun c e => h2 ⟨c, Germ.coe_eq.1 (congrArg Subtype.val e)⟩⟩
    choose p hp using h1
    obtain ⟨n, h2, h3, h4⟩ := ((eventually_all.2 hp).and ((hz p).and hb)).exists
    exact h3 (z n b) (funext fun i => by
      rw [Pi.smul_apply, ← h2 i, smul_eq_mul, mul_inv_cancel_left₀ h4])
  have : OneVariableFunctionField Qbar Φ := of_finite_generated_trdeg y htop hStepError hiBound3
  choose K' f hK' hf hfK using fun u : Φ =>
    exists_numberField_rep_of_adjoin U K w (fun n i => mul_mem (inv_mem (hK n b)) (hK n i)) u.1 u.2
  refine ⟨⟨Φ, y, b, Subtype.ext hY, htop⟩, ⟨fun n u => f u n, fun u v => ?_, fun u v => ?_, fun c => ?_,
    fun G => ?_⟩, ?_⟩
  · exact Germ.coe_eq.1 ((hf (u + v)).trans (congrArg₂ (· + ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 ((hf (u * v)).trans (congrArg₂ (· * ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 (hf (algebraMap Qbar Φ c))
  · induction G using Finset.induction_on with
    | empty => exact ⟨K, inferInstance, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    | insert u G _ ih =>
      obtain ⟨K1, _, h1⟩ := ih
      have := hK' u
      refine ⟨K' u ⊔ K1, numberField_sup _ _, fun v hWitness => ?_⟩
      rcases Finset.mem_insert.1 hWitness with rfl | hWitness
      · exact Eventually.of_forall fun n => le_sup_left (a := K' v) (hfK v n)
      · exact (h1 v hWitness).mono fun n hn => le_sup_right (b := K1) hn
  · filter_upwards [hb, eventually_all.2 fun i => Germ.coe_eq.1 (hf (y i))] with n h1 h2
    refine ⟨z n b, h1, fun i => ?_⟩
    have h3 : f (y i) n = (z n b)⁻¹ * z n i := h2 i
    show z n i = z n b * f (y i) n
    rw [h3, mul_inv_cancel_left₀ h1]

theorem exists_places_dvd_norm_prod_le {N : ℕ} {U : Ultrafilter ℕ} (f : HomogeneousSelfMap Qbar N) {P' P : CoordinateFamily Qbar N} (σ' : UltrafilterSpecialization2 U P'.Φ) (σ : UltrafilterSpecialization2 U P.Φ)
    {z' z : ℕ → Fin (N + 1) → Qbar} (h' : σ'.MatchesUpToScalar P'.y z') (h : σ.MatchesUpToScalar P.y z)
    (hz : ∀ᶠ n in U, z n = f.map_mem2 (z' n)) : Nonempty (Over f P' P) := by
  have key : ∀ᶠ n in U, σ'.val n (f.map_mem2 P'.y P.b) ≠ 0 ∧
      ∀ i, σ.val n (P.y i) * σ'.val n (f.map_mem2 P'.y P.b) = σ'.val n (f.map_mem2 P'.y i) := by
    filter_upwards [h', h, hz, σ.eventually_val_one, eventually_all.2 fun i => σ'.eventually_val_aeval P'.y (f.F i)]
      with n ⟨c', hc', e'⟩ ⟨c, hc, e⟩ a1 a2 a3
    have b1 : ∀ i, c * σ.val n (P.y i) = c' ^ f.d * σ'.val n (f.map_mem2 P'.y i) := fun i => by
      rw [← e i, a1, show z' n = fun i => c' * σ'.val n (P'.y i) from funext e', HomogeneousSelfMap.map_mem2, HomogeneousSelfMap.map_mem2, a3 i]
      exact eval_smul_homogeneous4 (f.hom i) c' _
    have b2 := b1 P.b
    rw [P.one, a2, mul_one] at b2
    refine ⟨fun h0 => hc (by rw [b2, h0, mul_zero]), fun i => mul_left_cancel₀ (pow_ne_zero f.d hc') ?_⟩
    rw [← b1 i, b2]
    ring
  have hNonzero : f.map_mem2 P'.y P.b ≠ 0 := fun h0 => by
    rw [h0] at key
    obtain ⟨n, h1, h2⟩ := (key.and σ'.eventually_val_zero).exists
    exact h1.1 h2
  have hy : ∀ i, σ'.toGerm2 ((f.map_mem2 P'.y P.b)⁻¹ * f.map_mem2 P'.y i) = σ.toGerm2 (P.y i) := fun i => by
    have h1 : σ.toGerm2 (P.y i) * σ'.toGerm2 (f.map_mem2 P'.y P.b) = σ'.toGerm2 (f.map_mem2 P'.y i) :=
      Germ.coe_eq.2 (key.mono fun n hn => hn.2 i)
    rw [map_mul, map_inv₀, ← h1, mul_comm, mul_inv_cancel_right₀ ((map_ne_zero σ'.toGerm2).2 hNonzero)]
  have hmem : ∀ u, σ.toGerm2 u ∈ σ'.toGerm2.range := fun u => by
    have h1 : IntermediateField.adjoin Qbar (Set.range P.y) ≤ σ'.toGerm2.fieldRange.comap σ.toGerm2 :=
      IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, hy i⟩)
    exact h1 (P.gen.ge trivial)
  choose φ hφ using fun u => (AlgHom.mem_range _).1 (hmem u)
  have inj : Function.Injective σ'.toGerm2 := σ'.toGerm2.toRingHom.injective
  exact ⟨⟨{ toFun := φ
            map_one' := inj (by rw [hφ, map_one, map_one])
            map_mul' := fun a b => inj (by rw [hφ, map_mul, map_mul, hφ, hφ])
            map_zero' := inj (by rw [hφ, map_zero, map_zero])
            map_add' := fun a b => inj (by rw [hφ, map_add, map_add, hφ, hφ])
            commutes' := fun c => inj (by rw [hφ, AlgHom.commutes, AlgHom.commutes]) },
    (f.map_mem2 P'.y P.b)⁻¹, fun i => inj ((hφ _).trans (hy i).symm)⟩⟩

end
end E291425
