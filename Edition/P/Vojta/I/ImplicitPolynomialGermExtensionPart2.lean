/- Reading edition
Combines bounded polynomial relations with nonvanishing derivatives and a specialized
linear system criterion to extend a germ by solutions of polynomial equations.
-/

module
public import P.Vojta.G.GermSizeAndExtensionStatements
public import P.Arithmetic.S.SmallPolynomialClosureEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Main7
open ArithmeticCore.UniformSelection.PolyNorms (coeffNatAbsSum5)
open ArithmeticCore.V.Main7.SubstMap (subst RegularSystemExtension)
open Fintype (card)

namespace GermPointExtensionReduction

private theorem small_mono12 {σ : Type} {X b b' : ℕ} (hX : 1 ≤ X) (hb : b ≤ b') {P : MvPolynomial σ ℤ}
    (hP : UniformSelection.PolyNorms.Small2 X b P) : UniformSelection.PolyNorms.Small2 X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem small_rename_of_injective {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {X b : ℕ}
    {P : MvPolynomial σ ℤ} (hP : UniformSelection.PolyNorms.Small2 X b P) : UniformSelection.PolyNorms.Small2 X b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : coeffNatAbsSum5 (rename f P) = coeffNatAbsSum5 P := by
    unfold coeffNatAbsSum5
    rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
    simp only [coeff_rename_mapDomain f hf]
  rw [h]
  exact hP.2

private theorem small_var {σ : Type} {B b : ℕ} (hB : 1 ≤ B) (hb : 1 ≤ b) (i : σ) :
    UniformSelection.PolyNorms.Small2 B b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  have h : coeffNatAbsSum5 (X i : MvPolynomial σ ℤ) = 1 := by
    rw [X, ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_monomial]
    rfl
  rw [h]
  exact Nat.one_le_pow _ _ hB

private theorem size_mono9 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem size_succ_eq_mul_self (L : ℕ) : size (L + 1) = size L * size L := by
  unfold size
  rw [pow_succ, pow_mul, sq]

private theorem sized_mono_level2 {σ K : Type} [CommRing K] {y : σ → K} {f : K} {X L L' : ℕ} (hX : 1 ≤ X) (h : L ≤ L')
    (hf : Sized2 X L y f) : Sized2 X L' y f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  exact ⟨P, hP, small_mono12 hX (size_mono9 h) hs, h0⟩

private theorem sized_of_injective_reindex {σ σ' K : Type} [CommRing K] {y : σ → K} {y' : σ' → K} {g : σ → σ'}
    (hg : Function.Injective g) (hy : ∀ i, y' (g i) = y i) {X L : ℕ} {f : K} (hf : Sized2 X L y f) :
    Sized2 X L y' f := by
  obtain ⟨P, hP, hs, h0⟩ := hf
  refine ⟨rename (Option.map g) P, fun h => hP (rename_injective _ (Option.map_injective hg)
    (h.trans (map_zero _).symm)), small_rename_of_injective (Option.map_injective hg) hs, ?_⟩
  have hc : (fun o : Option σ' => o.elim f y') ∘ Option.map g = fun o => o.elim f y := by
    funext o
    cases o <;> simp [hy]
  rw [aeval_rename, hc]
  exact h0


section Simple
variable {σ K : Type} [Field K] (y : σ → K)

private def specializeToUnivariate2 (P : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ P).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem eval_as_univariate (x : K) (P : MvPolynomial (Option σ) ℤ) :
    (specializeToUnivariate2 y P).eval x = aeval (fun o : Option σ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeToUnivariate2]
  | add p q hp hq => simp_all [specializeToUnivariate2]
  | mul_X p n hp => cases n <;> simp_all [specializeToUnivariate2]

private theorem specialize_to_univariate_pderiv_none (P : MvPolynomial (Option σ) ℤ) :
    specializeToUnivariate2 y (pderiv none P) = (specializeToUnivariate2 y P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specializeToUnivariate2]
  | add p q hp hq => simp_all [specializeToUnivariate2]
  | mul_X p n hp => cases n <;> simp_all [specializeToUnivariate2, Derivation.leibniz] <;> ring

private theorem iterate_pderiv_degree_and_coeff_l1_norm_le2 {τ : Type} (i : τ) {b : ℕ} {P : MvPolynomial τ ℤ} (hP : P.totalDegree ≤ b)
    (k : ℕ) : ((pderiv i)^[k] P).totalDegree ≤ b ∧ coeffNatAbsSum5 ((pderiv i)^[k] P) ≤ b ^ k * coeffNatAbsSum5 P := by
  induction k with
  | zero => exact ⟨hP, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.total_degree_pderiv_le _ i).trans ih.1,
      (ArithmeticCore.UniformSelection.PolyNorms.SmallPolynomialEstimates.coeff_l1_norm_pderiv_le4 _ i).trans ?_⟩
    calc _ ≤ b * (b ^ k * coeffNatAbsSum5 P) := Nat.mul_le_mul ih.1 ih.2
      _ = b ^ (k + 1) * coeffNatAbsSum5 P := by ring

private theorem pow_mul_pow_le_pow_sq2 {X b k : ℕ} (hX : 2 ≤ X) (hk : k < b) : b ^ k * X ^ b ≤ X ^ (b * b) := by
  have hb : b ≤ X ^ b := b.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hX b)
  calc b ^ k * X ^ b ≤ (X ^ b) ^ (b - 1) * X ^ b :=
        Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left hb k).trans
          (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega)))
    _ = X ^ (b * b) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring

private theorem exists_small_simple_root_relation [CharZero K] (hy : AlgebraicIndependent ℚ y) {X L : ℕ} (hX : 2 ≤ X) {f : K}
    (hf : Sized2 X L y f) : ∃ Q : MvPolynomial (Option σ) ℤ, UniformSelection.PolyNorms.Small2 X (size (L + 1)) Q ∧
      aeval (fun o : Option σ => o.elim f y) Q = 0 ∧ aeval (fun o : Option σ => o.elim f y) (pderiv none Q) ≠ 0 := by
  obtain ⟨H, hHNeZero, hHs, hHEval2⟩ := hf
  set q := specializeToUnivariate2 y H with hq
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (RingHom.injective_int (algebraMap ℤ ℚ))
  have hqNeZero : q ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr (EmbeddingLike.map_ne_zero_iff.mpr hHNeZero)
  have hqRoot : q.IsRoot f := by rw [Polynomial.IsRoot, hq, eval_as_univariate]; exact hHEval2
  set m := q.rootMultiplicity f with hmDef
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hqNeZero).mpr hqRoot
  have hDerivEvalNe : (Polynomial.derivative^[m] q).eval f ≠ 0 := by
    rw [hmDef, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero f hqNeZero)
  have hmb : m ≤ size L := by
    have hmLeDeg : m ≤ q.natDegree := by
      by_contra h
      exact hDerivEvalNe (by rw [Polynomial.iterate_derivative_eq_zero (by omega)]; simp)
    refine hmLeDeg.trans (Polynomial.natDegree_map_le.trans ?_)
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree H none).trans hHs.1
  have hDerivComm : ∀ k, specializeToUnivariate2 y ((pderiv none)^[k] H) = Polynomial.derivative^[k] q := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', specialize_to_univariate_pderiv_none, ih]
  refine ⟨(pderiv none)^[m - 1] H, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := iterate_pderiv_degree_and_coeff_l1_norm_le2 none hHs.1 (m - 1)
    rw [size_succ_eq_mul_self]
    refine ⟨h1.trans (Nat.le_mul_of_pos_right _ (by unfold size; positivity)), h2.trans ?_⟩
    exact (Nat.mul_le_mul_left _ hHs.2).trans (pow_mul_pow_le_pow_sq2 hX (by omega))
  · rw [← eval_as_univariate, hDerivComm]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have hsucc : m - 1 + 1 = m := by omega
    rw [← Function.iterate_succ_apply' (pderiv none), ← eval_as_univariate, hDerivComm, Nat.succ_eq_add_one, hsucc]
    exact hDerivEvalNe

end Simple

section Point

private theorem val_eq_phi_of_mem7 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {w : K} (hw : w ∈ z.A) :
    z.val w = z.φ ⟨w, hw⟩ := by
  simp [RationalPoint2.val, hw]

private theorem aeval_mem_and_val_aeval15 {K F ι : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : ι → K} (hy : ∀ i, y i ∈ z.A)
    (P : MvPolynomial ι ℤ) : aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  set yA : ι → z.A := fun i => ⟨y i, hy i⟩
  have h1 : ∀ P : MvPolynomial ι ℤ, aeval y P = ((aeval yA P : z.A) : K) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, yA]
  have h2 : ∀ P : MvPolynomial ι ℤ, z.φ (aeval yA P) = aeval (z.val ∘ y) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p n hp => simp [hp, yA, val_eq_phi_of_mem7 z (hy n)]
  rw [h1]
  exact ⟨(aeval yA P).2, by rw [val_eq_phi_of_mem7 z (aeval yA P).2]; exact h2 P⟩

private theorem sum_mul_eq_sum_compl_of_zero_on2 {τ R : Type} [Fintype τ] [DecidableEq τ] [CommRing R] (U : Finset τ) (v B : τ → R)
    (hWitness : ∀ l ∈ U, v l = 0) : ∑ l, v l * B l = ∑ l : {l // l ∉ U}, B l * v l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ U)]
  rw [Finset.sum_eq_zero (fun l _ => by simp [hWitness l l.2]), zero_add]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem eq_zero_of_specialized_kernel_trivial {K F τ : Type} [Field K] [Field F] [Fintype τ] (z : RationalPoint2 K F) (U : Finset τ)
    (A : τ → τ → K) (hA : ∀ i l, A i l ∈ z.A)
    (hF : ∀ v : τ → F, (∀ l ∈ U, v l = 0) → (∀ i ∉ U, ∑ l, v l * z.val (A i l) = 0) → v = 0)
    (w : τ → K) (hw : ∀ l ∈ U, w l = 0) (hs : ∀ i ∉ U, ∑ l, w l * A i l = 0) : w = 0 := by
  classical
  let subMatrix : Matrix {l // l ∉ U} {l // l ∉ U} z.A := fun i l => ⟨A i l, hA i l⟩
  have hDetNeZero : subMatrix.det ≠ 0 := by
    intro h0
    have hF0 : (z.φ.mapMatrix subMatrix).det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hF0
    set v : τ → F := fun l => if h : l ∈ U then 0 else u ⟨l, h⟩
    have hvZeroOnU : ∀ l ∈ U, v l = 0 := fun l hl => by simp [v, hl]
    have hWitness : v = 0 := by
      refine hF v hvZeroOnU (fun i hi => ?_)
      rw [sum_mul_eq_sum_compl_of_zero_on2 U v _ hvZeroOnU]
      have hComponent := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at hComponent
      rw [← hComponent]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, val_eq_phi_of_mem7 z (hA i l), subMatrix]
    exact hu0 (funext fun l => by simpa [v, l.2] using congrFun hWitness l)
  have hK : ((z.A.subtype).mapMatrix subMatrix).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h
    exact hDetNeZero (Subtype.ext (by simpa using h))
  have hw' : (fun l : {l // l ∉ U} => w l) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero hK (funext fun i => ?_)
    have h := hs i i.2
    rw [sum_mul_eq_sum_compl_of_zero_on2 U w _ hw] at h
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    exact h
  funext l
  by_cases hl : l ∈ U
  · exact hw l hl
  · exact congrFun hw' ⟨l, hl⟩

end Point

private theorem sum_mul_aeval_pderiv_rename3 {α ι F : Type} [Fintype α] [Fintype ι] [Field F] {f : α → ι}
    (hf : Function.Injective f) (v w : ι → F) (p : MvPolynomial α ℤ) :
    ∑ l, v l * aeval w (pderiv l (rename f p)) = ∑ a, v (f a) * aeval (w ∘ f) (pderiv a p) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun a => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (vars_rename f p h)
    exact hl ⟨a, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

private theorem aeval_subst {π ι F : Type} [Field F] (p : π → F) (x : ι → F) (q : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p q) = aeval (Sum.elim p x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

private theorem pderiv_subst {π ι F : Type} [Field F] (p : π → F) (l : ι) (q : MvPolynomial (π ⊕ ι) ℤ) :
    pderiv l (subst p q) = subst p (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q r hq hr => simp only [subst, map_add] at hq hr ⊢; rw [hq, hr]
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

private theorem is_algebraic_adjoin_of_sized {σ K : Type} [Field K] [CharZero K] {y : σ → K} {X L : ℕ} {f : K}
    (hy : AlgebraicIndependent ℚ y) (hf : Sized2 X L y f) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) f := by
  obtain ⟨H, hH, -, hHEval⟩ := hf
  by_contra hna
  have hTransc : Transcendental (Algebra.adjoin ℚ (Set.range y)) f := fun halg =>
    hna (IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range y)) halg)
  have hind := (AlgebraicIndependent.option_iff_transcendental hy f).2 hTransc
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind.eq_zero_of_aeval_eq_zero _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hHEval)
  exact hH (MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h0, map_zero]))

private theorem is_algebraic_map_of_maps_to {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B)
    {E : IntermediateField ℚ A} {E' : IntermediateField ℚ B} (h : ∀ y ∈ E, φ y ∈ E') {x : A}
    (hx : IsAlgebraic E x) : IsAlgebraic E' (φ x) := by
  obtain ⟨q, hq, hqSpec⟩ := hx
  let ψ : E →+* E' :=
    { toFun := fun y => ⟨φ y, h y y.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : A) b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ (a : A) b) }
  refine ⟨q.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hq, ?_⟩
  have hcomp : (algebraMap E' B).comp ψ = φ.comp (algebraMap E A) := by ext y; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hqSpec,
    map_zero]

private def comapIntermediateField {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B) (M : Subfield B) :
    IntermediateField ℚ A :=
  (Subfield.comap φ M).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ A) q]
    show φ q ∈ M
    rw [map_ratCast]
    exact SubfieldClass.ratCast_mem M q

end GermPointExtensionReduction

open GermPointExtensionReduction in
theorem implicit_germ_extension_assembly : GermPointExtensionReduction := by
  intro hSizeAu hDE hDX hES F₀ F _ _ _ _ 𝒢 a X L π τ _ _ p U ρ ω hsa hLimitEq hX hcard hp hρ het
  classical
  let z₀ : RationalPoint2 𝒢.K F := ⟨𝒢.z.A, (algebraMap F₀ F).comp 𝒢.z.φ⟩
  have hz₀ : ∀ x, z₀.val x = algebraMap F₀ F (𝒢.z.val x) := by
    intro x
    by_cases hx : x ∈ 𝒢.z.A
    · rw [val_eq_phi_of_mem7 z₀ hx, val_eq_phi_of_mem7 𝒢.z hx]
      rfl
    · simp [RationalPoint2.val, hx, z₀]
  have hSmallSubst : IsRegularSystemAt U (fun i => subst (z₀.val ∘ p) (ρ i)) ω := by
    have hc : z₀.val ∘ p = fun k => algebraMap F₀ F (𝒢.z.val (p k)) := funext fun k => hz₀ (p k)
    rw [hc]
    exact het
  obtain ⟨K', hK', hA', x', z', hloc, hzSpec, hx', heq, hind, htop⟩ :=
    hSizeAu 𝒢.K F π τ z₀ p U ρ ω (fun k => (hp k).1) 𝒢.bound28 hSmallSubst
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap 𝒢.K K').injective
  have hxA : ∀ t, x' t ∈ z'.A := fun t => (hx' t).1
  have hpMem : ∀ k, algebraMap 𝒢.K K' (p k) ∈ z'.A := fun k => (hzSpec _ (hp k).1).1
  let eq : Fin 𝒢.s ⊕ U ≃ Fin (𝒢.s + U.card) := (Equiv.sumCongr (Equiv.refl _) U.equivFin).trans finSumFinEquiv
  let y₀ : Fin 𝒢.s ⊕ U → K' := Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) fun u => x' u
  let T' : Fin (𝒢.s + U.card) → K' := fun k => y₀ (eq.symm k)
  have hTEq : ∀ w, T' (eq w) = y₀ w := fun w => by simp [T']
  have hTMem : ∀ k, T' k ∈ z'.A := by
    intro k
    show y₀ (eq.symm k) ∈ z'.A
    generalize eq.symm k = w
    rcases w with i | u
    · exact (hzSpec _ (𝒢.mem i)).1
    · exact hxA u
  let A : τ → τ → K' := fun i l => aeval (Sum.elim (algebraMap 𝒢.K K' ∘ p) x') (pderiv (Sum.inr l) (ρ i))
  have hyA : ∀ l, Sum.elim (algebraMap 𝒢.K K' ∘ p) x' l ∈ z'.A := by
    rintro (k | t)
    · exact hpMem k
    · exact hxA t
  have hyV : z'.val ∘ Sum.elim (algebraMap 𝒢.K K' ∘ p) x' = Sum.elim (z₀.val ∘ p) ω := by
    funext l
    rcases l with k | t
    · exact (hzSpec _ (hp k).1).2
    · exact (hx' t).2
  have hKerTrivial : ∀ w : τ → K', (∀ l ∈ U, w l = 0) → (∀ i ∉ U, ∑ l, w l * A i l = 0) → w = 0 := by
    refine eq_zero_of_specialized_kernel_trivial z' U A (fun i l => (aeval_mem_and_val_aeval15 z' hyA _).1) fun v hWitness hs => hSmallSubst.2 v hWitness fun i hi => ?_
    refine (Finset.sum_congr rfl fun l _ => ?_).trans (hs i hi)
    show v l * aeval ω (pderiv l (subst (z₀.val ∘ p) (ρ i))) = v l * z'.val (A i l)
    rw [pderiv_subst, aeval_subst, (aeval_mem_and_val_aeval15 z' hyA _).2, hyV]
  have hQ : ∀ k, ∃ Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ, UniformSelection.PolyNorms.Small2 X (size (L + 1)) Q ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) Q = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T) (pderiv none Q) ≠ 0 :=
    fun k => exists_small_simple_root_relation 𝒢.T 𝒢.basis.1 hX (hp k).2
  choose Q hQs hQNonneg hQLower using hQ
  let T₀ : Finset (Fin 𝒢.s ⊕ (π ⊕ τ)) := (Finset.univ : Finset (Fin 𝒢.s)).disjSum ((∅ : Finset π).disjSum U)
  let indexMap : π → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ (π ⊕ τ) := fun k o => o.elim (Sum.inr (Sum.inl k)) Sum.inl
  have hIndexInj : ∀ k, Function.Injective (indexMap k) := by
    intro k o o' h
    cases o <;> cases o' <;> simp_all [indexMap]
  let ρ' : Fin 𝒢.s ⊕ (π ⊕ τ) → MvPolynomial (Fin 𝒢.s ⊕ (π ⊕ τ)) ℤ :=
    Sum.elim (fun _ => 0) (Sum.elim (fun k => rename (indexMap k) (Q k)) fun t => rename Sum.inr (ρ t))
  let coordVals : Fin 𝒢.s ⊕ (π ⊕ τ) → K' :=
    Sum.elim (fun i => algebraMap 𝒢.K K' (𝒢.T i)) (Sum.elim (fun k => algebraMap 𝒢.K K' (p k)) x')
  have hCoordComp : ∀ k, coordVals ∘ indexMap k = algebraMap 𝒢.K K' ∘ fun o : Option (Fin 𝒢.s) => o.elim (p k) 𝒢.T := by
    intro k
    funext o
    cases o <;> rfl
  have hCoordInr : coordVals ∘ Sum.inr = Sum.elim (algebraMap 𝒢.K K' ∘ p) x' := by
    funext l
    cases l <;> rfl
  have hInlMem : ∀ i, (Sum.inl i : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ := fun i => by simp [T₀]
  have hInrNotMem2 : ∀ k, (Sum.inr (Sum.inl k) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∉ T₀ := fun k => by simp [T₀]
  have hMemT0 : ∀ t, (Sum.inr (Sum.inr t) : Fin 𝒢.s ⊕ (π ⊕ τ)) ∈ T₀ ↔ t ∈ U := fun t => by simp [T₀]
  have hSmallRho : IsRegularSystemAt T₀ ρ' coordVals := by
    refine ⟨?_, fun v hWitness hs => ?_⟩
    · rintro (i | k | t) hi
      · exact absurd (hInlMem i) hi
      · show aeval coordVals (rename (indexMap k) (Q k)) = 0
        rw [aeval_rename, hCoordComp, MvPolynomial.aeval_algebraMap_apply, hQNonneg, map_zero]
      · show aeval coordVals (rename Sum.inr (ρ t)) = 0
        rw [aeval_rename, hCoordInr]
        exact heq t fun h => hi ((hMemT0 t).2 h)
    · have hk : ∀ k, v (Sum.inr (Sum.inl k)) = 0 := by
        intro k
        have h := hs _ (hInrNotMem2 k)
        change ∑ l, v l * aeval coordVals (pderiv l (rename (indexMap k) (Q k))) = 0 at h
        rw [sum_mul_aeval_pderiv_rename3 (hIndexInj k), hCoordComp, Fintype.sum_option] at h
        simp only [MvPolynomial.aeval_algebraMap_apply] at h
        rw [Finset.sum_eq_zero (fun i _ => by simp [indexMap, hWitness _ (hInlMem i)]), add_zero] at h
        exact (mul_eq_zero.1 h).resolve_right ((map_ne_zero _).2 (hQLower k))
      have ht : (fun t => v (Sum.inr (Sum.inr t))) = 0 := by
        refine hKerTrivial _ (fun l hl => hWitness _ ((hMemT0 l).2 hl)) fun i hi => ?_
        have h := hs _ fun h => hi ((hMemT0 i).1 h)
        change ∑ l, v l * aeval coordVals (pderiv l (rename Sum.inr (ρ i))) = 0 at h
        rw [sum_mul_aeval_pderiv_rename3 Sum.inr_injective, hCoordInr, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun k _ => by simp [hk k]), zero_add] at h
        exact h
      funext l
      rcases l with i | k | t
      · exact hWitness _ (hInlMem i)
      · exact hk k
      · exact congrFun ht t
  have hCardLe : card (Fin 𝒢.s ⊕ (π ⊕ τ)) ≤ 2 ^ (a + 2) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h1 := a.lt_two_pow_self
    rw [show 2 ^ (a + 2) = 4 * 2 ^ a by ring]
    generalize 2 ^ a = N at h1 hcard ⊢
    omega
  have hRhoSmall : ∀ i, UniformSelection.PolyNorms.Small2 X (size (L + 1)) (ρ' i) := by
    rintro (i | k | t)
    · exact ⟨by simp [ρ'], by simp [ρ', coeffNatAbsSum5]⟩
    · exact small_rename_of_injective (hIndexInj k) (hQs k)
    · exact small_rename_of_injective Sum.inr_injective (small_mono12 (by omega) (size_mono9 (by omega)) (hρ t))
  let φ : Fin 𝒢.s ⊕ U → T₀ :=
    Sum.elim (fun i => ⟨Sum.inl i, hInlMem i⟩) fun u => ⟨Sum.inr (Sum.inr u.1), (hMemT0 u).2 u.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (i | u) (i' | u') h <;> simp [φ] at h ⊢
      · exact h
      · exact h
    · rintro ⟨i | k | t, hm⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact absurd hm (hInrNotMem2 k)
      · exact ⟨Sum.inr ⟨t, (hMemT0 t).1 hm⟩, rfl⟩
  let e₀ := Equiv.ofBijective φ hφ
  have hsize : ∀ t, Sized2 X (L + endpointCutWeight a 1) T' (x' t) := by
    intro t
    have h := hES a X (L + 1) K' (Fin 𝒢.s ⊕ (π ⊕ τ)) T₀ ρ' (MvPolynomial.X (Sum.inr (Sum.inr t))) coordVals hCardLe
      (by omega) hX hRhoSmall (small_var (by omega) (by unfold size; exact Nat.one_le_two_pow) _) hSmallRho
    rw [aeval_X] at h
    refine sized_mono_level2 (by omega) (by simp only [endpointCutWeight, pow_one]; omega)
      (sized_of_injective_reindex (g := fun t => eq (e₀.symm t)) (fun t t' h => e₀.symm.injective (eq.injective h))
        (fun t => ?_) h)
    rw [hTEq]
    conv_rhs => rw [← e₀.apply_symm_apply t]
    generalize e₀.symm t = w
    rcases w with i | u <;> rfl
  have hAlgIndep : AlgebraicIndependent ℚ T' := by
    have hs := AlgebraicIndependent.sumElim_comp 𝒢.basis.1 hind
    convert hs.comp (fun k => (eq.symm k).swap) (fun k k' h => eq.symm.injective (by simpa using congrArg Sum.swap h))
      using 1
    funext k
    simp only [T', Function.comp_apply]
    generalize eq.symm k = w
    rcases w with i | u <;> rfl
  have hbasis : IsTranscendenceBasis ℚ T' := by
    refine hAlgIndep.isTranscendenceBasis_iff_isAlgebraic.2
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun f => ?_⟩)
    let M : Subfield K' := (algebraicClosure (IntermediateField.adjoin ℚ (Set.range T')) K').toSubfield
    have hK : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ M := by
      intro f
      have hf : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range 𝒢.T)) f :=
        (IntermediateField.isAlgebraic_adjoin_iff_top.mpr 𝒢.basis.isAlgebraic).isAlgebraic f
      refine mem_algebraicClosure_iff.2 (is_algebraic_map_of_maps_to (algebraMap 𝒢.K K') (fun y hy => ?_) hf)
      have hle : IntermediateField.adjoin ℚ (Set.range 𝒢.T) ≤
          comapIntermediateField (algebraMap 𝒢.K K') (IntermediateField.adjoin ℚ (Set.range T')).toSubfield := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨eq (Sum.inl i), hTEq _⟩
      exact hle hy
    have hN : IntermediateField.adjoin 𝒢.K (Set.range x') ≤ M.toIntermediateField hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨t, rfl⟩
      exact mem_algebraicClosure_iff.2 (is_algebraic_adjoin_of_sized hAlgIndep (hsize t))
    exact mem_algebraicClosure_iff.1 (hN (htop ▸ IntermediateField.mem_top : f ∈ _))
  obtain ⟨D', -, hD'⟩ := hDE K' ⊥ (𝒢.s + U.card) T'
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K')).mp hbasis)
  have hClosureTop : Subfield.closure (z'.A : Set K') = ⊤ := by
    have hMapInClosure : ∀ f : 𝒢.K, algebraMap 𝒢.K K' f ∈ Subfield.closure (z'.A : Set K') := by
      have hle : Subfield.closure (𝒢.z.A : Set 𝒢.K) ≤
          (Subfield.closure (z'.A : Set K')).comap (algebraMap 𝒢.K K') := by
        rw [Subfield.closure_le]
        intro f hf
        exact Subfield.subset_closure (hzSpec f hf).1
      intro f
      have hf : f ∈ Subfield.closure (𝒢.z.A : Set 𝒢.K) := by rw [𝒢.bound28]; exact Subfield.mem_top f
      exact hle hf
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin 𝒢.K (Set.range x') := htop ▸ IntermediateField.mem_top
    have hle : (IntermediateField.adjoin 𝒢.K (Set.range x')).toSubfield ≤ Subfield.closure (z'.A : Set K') := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨g, rfl⟩ | ⟨t, rfl⟩)
      · exact hMapInClosure g
      · exact Subfield.subset_closure (hxA t)
    exact hle hf
  let 𝒢' : Germ F :=
    { K := K', s := 𝒢.s + U.card, T := T', basis := hbasis, D := D', dual := hD', z := z', isLocal := hloc,
      bound28 := hClosureTop, mem := hTMem }
  have hderiv : ∀ (k : Fin (𝒢.s + U.card)) (δ : Derivation ℚ 𝒢.K 𝒢.K),
      (∀ l, D' k (T' (eq (Sum.inl l))) = algebraMap 𝒢.K K' (δ (𝒢.T l))) →
      ∀ x, D' k (algebraMap 𝒢.K K' x) = algebraMap 𝒢.K K' (δ x) := by
    intro k δ hT x
    let d : Derivation ℚ 𝒢.K K' := (D' k).compAlgebraMap 𝒢.K - (Algebra.linearMap 𝒢.K K').compDer δ
    have hd : d = 0 := hDX 𝒢.K ⊥ K' (Fin 𝒢.s) 𝒢.T
      ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ 𝒢.K)).mp 𝒢.basis) d
      (fun y hy => by
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hy
        exact d.map_algebraMap q)
      (fun l => by
        have h := hT l
        simp only [hTEq, y₀, Sum.elim_inl] at h
        simp [d, h])
    have h := congrArg (fun d' : Derivation ℚ 𝒢.K K' => d' x) hd
    simp only [d, Derivation.zero_apply] at h
    simpa [sub_eq_zero] using h
  let ε : 𝒢.Extension3 𝒢' :=
    { j := algebraMap 𝒢.K K'
      e := ⟨fun i => eq (Sum.inl i), fun i i' h => Sum.inl_injective (eq.injective h)⟩
      coord := fun i => hTEq (Sum.inl i)
      val := fun x hx => ⟨(hzSpec x hx).1, (hzSpec x hx).2.trans (hz₀ x)⟩
      deriv := fun x => ⟨fun i => hderiv (eq (Sum.inl i)) (𝒢.D i) (fun l => by
          rw [hD', 𝒢.dual]
          by_cases h : i = l
          · subst h
            simp
          · have h' : eq (Sum.inl i) ≠ eq (Sum.inl l) := fun h' => h (Sum.inl_injective (eq.injective h'))
            simp [h, h']) x,
        fun k hk => by
          have h := hderiv k 0 (fun l => by
            have hkNe : k ≠ eq (Sum.inl l) := fun h' => hk ⟨l, h'.symm⟩
            simp [hD', hkNe]) x
          simpa using h⟩ }
  exact ⟨𝒢', ε, x', eq, fun t => ⟨⟨hxA t, hsize t⟩, (hx' t).2⟩, fun i => rfl, fun u => hTEq (Sum.inr u),
    fun t ht => heq t ht⟩

end ArithmeticCore.V.AtlasAssembly
