/- Reading edition
Extends a polynomial system with coordinate ratios and their translates by one, verifies
the extended tangent equations and bounds the equation sizes and variable count.
-/

module
public import P.Vojta.A.ArithmeticHeightConjectureForms
public import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

abbrev RatioExtensionIndex (ι : Type) (T : Finset ι) (r : ℕ) : Type :=
  {i : ι // i ∉ T} ⊕ (Fin (r + 1) × Fin (r + 1) × Bool)

def originalVariable (T : Finset ι) (r : ℕ) (i : ι) : T ⊕ RatioExtensionIndex ι T r :=
  if h : i ∈ T then .inl ⟨i, h⟩ else .inr (.inl ⟨i, h⟩)

def ratioVariable (T : Finset ι) {r : ℕ} (b l : Fin (r + 1)) (β : Bool) : T ⊕ RatioExtensionIndex ι T r :=
  .inr (.inr (b, l, β))

open Classical in
def ratioExtensionEquations (T : Finset ι) (polys5 : ι → MvPolynomial ι ℤ) {r : ℕ} (indexedWittVariables : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) : RatioExtensionIndex ι T r → MvPolynomial (T ⊕ RatioExtensionIndex ι T r) ℤ
  | .inl i => rename (originalVariable T r) (polys5 i)
  | .inr (b, l, false) => if z b = 0 then X (ratioVariable T b l false) else
      X (originalVariable T r (indexedWittVariables b)) * X (ratioVariable T b l false) - X (originalVariable T r (indexedWittVariables l))
  | .inr (b, l, true) => X (ratioVariable T b l true) - 1 - X (ratioVariable T b l false)

def ratioExtensionPoint (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) : T ⊕ RatioExtensionIndex ι T r → F
  | .inl t => x t
  | .inr (.inl i) => x i
  | .inr (.inr (b, l, false)) => z l / z b
  | .inr (.inr (b, l, true)) => 1 + z l / z b

def ratioExtensionTangent (T : Finset ι) {r : ℕ} (v : T → ι → F) (indexedWittVariables : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (s : T) : T ⊕ RatioExtensionIndex ι T r → F
  | .inl t => if s = t then 1 else 0
  | .inr (.inl i) => v s i
  | .inr (.inr (b, l, _)) => (v s (indexedWittVariables l) - z l / z b * v s (indexedWittVariables b)) / z b

omit [Fintype ι] in
private theorem extension_point_original_variable (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F)
    (i : ι) : ratioExtensionPoint T x z (originalVariable T r i) = x i := by
  unfold originalVariable; split_ifs <;> rfl

omit [Fintype ι] in
private theorem extension_point_comp_original (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) :
    ratioExtensionPoint T x z ∘ originalVariable T r = x :=
  funext (extension_point_original_variable T x z)

omit [Fintype ι] in
private theorem original_variable_injective (T : Finset ι) (r : ℕ) : Function.Injective (originalVariable T r) := by
  intro i j h
  unfold originalVariable at h
  split_ifs at h <;> simp_all

omit [Fintype ι] in
private theorem original_variable_ne_ratio (T : Finset ι) (r : ℕ) (i : ι)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) : originalVariable T r i ≠ .inr (.inr k) := by
  unfold originalVariable; split_ifs <;> simp

omit [Fintype ι] in
private theorem original_variable_of_mem (T : Finset ι) (r : ℕ) (t : T) : originalVariable T r (t : ι) = .inl t := by
  simp [originalVariable, t.2]

omit [Fintype ι] in
private theorem original_variable_of_not_mem (T : Finset ι) (r : ℕ) (i : {i : ι // i ∉ T}) :
    originalVariable T r (i : ι) = .inr (.inl i) := by
  simp [originalVariable, i.2]

omit [Fintype ι] in
private theorem extension_tangent_original_variable (T : Finset ι) {r : ℕ} (v : T → ι → F) (indexedWittVariables : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0) (s : T) (i : ι) :
    ratioExtensionTangent T v indexedWittVariables z s (originalVariable T r i) = v s i := by
  unfold originalVariable
  split_ifs with h
  · exact (hv1 s ⟨i, h⟩).symm
  · rfl

private theorem pderiv_rename_eq_zero_of_not_mem_range {σ τ : Type} (f : σ → τ) (k : τ) (hk : ∀ i, f i ≠ k)
    (p : MvPolynomial σ ℤ) : pderiv k (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a h => simp [Derivation.leibniz, h, hk a]

private theorem aeval_pderiv_X {σ : Type} [DecidableEq σ] (y : σ → F) (j k : σ) :
    aeval y (pderiv j (X k : MvPolynomial σ ℤ)) = if k = j then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp

omit [Fintype ι] in
private theorem aeval_pderiv_rename_parameter (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (t : T) :
    aeval (ratioExtensionPoint T x z) (pderiv (.inl t) (rename (originalVariable T r) P)) =
      aeval x (pderiv (t : ι) P) := by
  rw [← original_variable_of_mem T r t, pderiv_rename (original_variable_injective T r), aeval_rename, extension_point_comp_original]

omit [Fintype ι] in
private theorem aeval_pderiv_rename_complement (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (k : {i : ι // i ∉ T}) :
    aeval (ratioExtensionPoint T x z) (pderiv (.inr (.inl k)) (rename (originalVariable T r) P)) =
      aeval x (pderiv (k : ι) P) := by
  rw [← original_variable_of_not_mem T r k, pderiv_rename (original_variable_injective T r), aeval_rename,
    extension_point_comp_original]

omit [Fintype ι] in
private theorem pderiv_rename_ratio_eq_zero (T : Finset ι) {r : ℕ} (P : MvPolynomial ι ℤ)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) :
    pderiv (.inr (.inr k)) (rename (originalVariable T r) P) = 0 :=
  pderiv_rename_eq_zero_of_not_mem_range _ _ (fun i => original_variable_ne_ratio T r i k) P

theorem ratio_extension_is_tangent (T : Finset ι) (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : IsRegularSystemAt T polys5 x) {r : ℕ} (indexedWittVariables : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (hxc : ∀ l, x (indexedWittVariables l) = z l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (hWitness : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (polys5 i)) = 0) :
    ArithmeticCore.V.Vojta.IsTangentData (ratioExtensionEquations T polys5 indexedWittVariables z) (ratioExtensionPoint T x z) (ratioExtensionTangent T v indexedWittVariables z) := by
  have hcomp := extension_point_comp_original T (r := r) x z
  refine ⟨?_, ?_, fun s t => rfl, ?_⟩
  · rintro (i | ⟨b, l, _ | _⟩)
    · simp [ratioExtensionEquations, aeval_rename, hcomp, hx.1 i i.2]
    · by_cases hb : z b = 0
      · simp [ratioExtensionEquations, hb, ratioVariable, ratioExtensionPoint]
      · simp only [ratioExtensionEquations, hb, ↓reduceIte, map_sub, map_mul, aeval_X, extension_point_original_variable, hxc,
          ratioVariable]
        change z b * (z l / z b) - z l = 0
        rw [mul_div_cancel₀ _ hb, sub_self]
    · simp [ratioExtensionEquations, ratioVariable, ratioExtensionPoint]
  · intro hDetAux4
    obtain ⟨u, hu, hMAux3⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetAux4
    apply hu
    have hAction4 : ∀ j,
        ∑ k, aeval (ratioExtensionPoint T x z) (pderiv (.inr k) (ratioExtensionEquations T polys5 indexedWittVariables z j)) * u k = 0 :=
      fun j => by simpa [Matrix.mulVec, dotProduct] using congrFun hMAux3 j
    have fiberSumTensor : ∀ i, u (.inl i) = 0 := by
      have hw := hx.2 (fun l => if h : l ∈ T then 0 else u (.inl ⟨l, h⟩))
        (fun l hl => by simp [hl])
        (fun i hi => by
          have h := hAction4 (.inl ⟨i, hi⟩)
          rw [Fintype.sum_sum_type] at h
          simp only [ratioExtensionEquations, aeval_pderiv_rename_complement, pderiv_rename_ratio_eq_zero, map_zero, zero_mul,
            Finset.sum_const_zero, add_zero] at h
          rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
            Finset.sum_eq_zero (fun k _ => by simp [k.2]), zero_add, ← h]
          exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => by simp [k.2, mul_comm])
      intro i
      simpa [i.2] using congrFun hw i
    have hquot : ∀ b l, u (.inr (b, l, false)) = 0 := by
      intro b l
      have h := hAction4 (.inr (b, l, false))
      rw [Fintype.sum_sum_type] at h
      by_cases hb : z b = 0
      · simpa [ratioExtensionEquations, hb, ratioVariable, -pderiv_X, aeval_pderiv_X, fiberSumTensor] using h
      · simpa [ratioExtensionEquations, hb, ratioVariable, -pderiv_X, aeval_pderiv_X, Derivation.leibniz, fiberSumTensor,
          original_variable_ne_ratio, extension_point_original_variable, hxc] using h
    have hshift : ∀ b l, u (.inr (b, l, true)) = 0 := by
      intro b l
      have h := hAction4 (.inr (b, l, true))
      rw [Fintype.sum_sum_type] at h
      simpa [ratioExtensionEquations, ratioVariable, -pderiv_X, aeval_pderiv_X, fiberSumTensor, hquot, Finset.sum_sub_distrib,
        sub_mul] using h
    funext j
    rcases j with i | ⟨b, l, _ | _⟩
    · exact fiberSumTensor i
    · exact hquot b l
    · exact hshift b l
  · intro s j
    rcases j with i | ⟨b, l, _ | _⟩
    · simp only [ratioExtensionEquations]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [aeval_pderiv_rename_parameter, aeval_pderiv_rename_complement, pderiv_rename_ratio_eq_zero, map_zero,
        mul_zero, Finset.sum_const_zero, add_zero]
      have h := hWitness s i i.2
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h
      rw [← h]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun t _ => ?_
        rw [hv1]
        rfl
      · exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => rfl
    · by_cases hb : z b = 0
      · simp [ratioExtensionEquations, hb, ratioVariable, -pderiv_X, aeval_pderiv_X, ratioExtensionTangent]
      · simp only [ratioExtensionEquations, hb, ↓reduceIte, ratioVariable, map_sub, Derivation.leibniz, smul_eq_mul,
          map_add, map_mul, aeval_X, extension_point_original_variable, hxc, aeval_pderiv_X, mul_ite, mul_one,
          mul_zero, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, extension_tangent_original_variable T v indexedWittVariables z hv1]
        change (v s (indexedWittVariables l) - z l / z b * v s (indexedWittVariables b)) / z b * z b + v s (indexedWittVariables b) * (z l / z b) -
          v s (indexedWittVariables l) = 0
        field_simp
        ring
    · simp [ratioExtensionEquations, ratioVariable, -pderiv_X, aeval_pderiv_X, ratioExtensionTangent, mul_sub,
        Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem ratio_extension_equation_bounded (T : Finset ι) (polys5 : ι → MvPolynomial ι ℤ) {m : ℕ}
    (hm : ∀ i ∉ T, Bounded2 m (polys5 i)) {r : ℕ} (indexedWittVariables : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (j : RatioExtensionIndex ι T r) : Bounded2 (m + 3) (ratioExtensionEquations T polys5 indexedWittVariables z j) := by
  rcases j with i | ⟨b, l, _ | _⟩
  · exact ((hm i i.2).rename _).mono (by omega)
  · by_cases hb : z b = 0
    · simp only [ratioExtensionEquations, hb, ↓reduceIte]
      exact (bounded_X _).mono (by omega)
    · simp only [ratioExtensionEquations, hb, ↓reduceIte]
      exact (((bounded_X _).mul (bounded_X _)).sub2 ((bounded_X _).mono (by norm_num))).mono
        (by omega)
  · exact (((bounded_X _).sub2 (bounded_one 1)).sub2 ((bounded_X _).mono (by norm_num))).mono
      (by omega)

theorem card_ratio_extension_variables (T : Finset ι) (r : ℕ) :
    Fintype.card (T ⊕ RatioExtensionIndex ι T r) = Fintype.card ι + 2 * (r + 1) ^ 2 := by
  have hT := Finset.card_le_univ T
  have hr : (r + 1) * ((r + 1) * 2) = 2 * (r + 1) ^ 2 := by ring
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_subtype_compl]
  omega

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
