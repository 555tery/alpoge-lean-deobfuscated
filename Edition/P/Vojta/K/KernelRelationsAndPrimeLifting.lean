/- Reading edition
Develops determinant constructions for kernel vectors and polynomial dependence, proves
restricted Jacobian nonvanishing, and reduces regular system lifting to two prime ideal
statements.
-/

import P.Vojta.L.LocalSpecializationAndRegularLifts
import P.Vojta.M.MultivariatePolynomialSizeBounds
import P.Vojta.M.MaximalMinorsAndLowestDegreeVanishing
import P.Vojta.G.GrowthIterateAndLiftBounds
import P.Arithmetic.M.MinimalDegreeCoefficientVanishing

section

noncomputable section
namespace ArithmeticCore.V.HeightBounds3.SubstMap
open StatementData MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

namespace KernelBoundOfHeightEstimate

def cramerVector {ι R : Type} {r : ℕ} [DecidableEq ι] [AddCommMonoid R] (e : Fin r → ι) (l₀ : ι)
    (v : Fin r → R) (d : R) :
    ι → R :=
  Function.extend e v 0 + (Pi.single l₀ d : ι → R)

theorem map_cramerVector {ι R S : Type} {r : ℕ} [DecidableEq ι] [CommRing R] [CommRing S] (φ : R →+* S)
    (e : Fin r → ι) (l₀ : ι) (v : Fin r → R) (d : R) (l : ι) :
    φ (cramerVector e l₀ v d l) = cramerVector e l₀ (φ ∘ v) (φ d) l := by
  unfold cramerVector
  rw [Pi.add_apply, Pi.add_apply, map_add, Function.apply_extend φ]
  congr 1
  · congr 1
    funext x
    simp
  · by_cases h : l = l₀
    · subst h
      simp
    · simp [h]

theorem sum_mul_cramerVector {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] {r : ℕ}
    {e : Fin r → ι}
    (he : Function.Injective e) (l₀ : ι) (v : Fin r → K) (d : K) (w : ι → K) :
    ∑ l, w l * cramerVector e l₀ v d l = ∑ k, w (e k) * v k + w l₀ * d := by
  unfold cramerVector
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · symm
    refine Fintype.sum_of_injective e he _ _ (fun l hl => ?_) (fun k => ?_)
    · simp [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩)]
    · rw [he.extend_apply]
  · simp [Pi.single_apply]

theorem sum_mul_cramerVector_eq_zero {μ ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ} {e : Fin r → ι} (he : Function.Injective e) (l₀ : ι)
    (hSpan : ∀ m, M m ∈ Submodule.span K (Set.range (M ∘ f))) (m : μ) :
    ∑ l, M m l * cramerVector e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l = 0 := by
  set N : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => M (f i) (e j)
  set a := cramerVector e l₀ (fun k => (N.updateCol k fun i => M (f i) l₀).det) (-N.det)
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun w => ∑ l, w l * a l
      map_add' := fun w w' => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [mul_assoc, Finset.mul_sum] }
  have hAction4 : ∀ i, φ (M (f i)) = 0 := fun i => by
    change ∑ l, M (f i) l * a l = 0
    rw [sum_mul_cramerVector he]
    have hWitness : ∀ k, (N.updateCol k fun i => M (f i) l₀).det = N.cramer (fun i => M (f i) l₀) k :=
      fun k => (Matrix.cramer_apply _ _ k).symm
    have h : ∑ k, M (f i) (e k) * (N.cramer fun i => M (f i) l₀) k = N.det * M (f i) l₀ := by
      have h' := congrFun (Matrix.mulVec_cramer N fun i => M (f i) l₀) i
      simpa [Matrix.mulVec, dotProduct, N] using h'
    simp only [hWitness]
    rw [h]
    ring
  have hle : Submodule.span K (Set.range (M ∘ f)) ≤ LinearMap.ker φ :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ hAction4 i
  exact hle (hSpan m)

theorem injective_of_det_ne_zero {μ ι K : Type} [Field K] (M : μ → ι → K) {r : ℕ} {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0) : Function.Injective e := by
  intro k k' hIndexRelation
  by_contra hNonzero
  exact h (Matrix.det_zero_of_column_eq hNonzero fun i => by simp [hIndexRelation])

theorem exists_not_mem_range_of_kernel_nonzero {μ ι K : Type} [Fintype ι] [Field K] (M : μ → ι → K) {r : ℕ}
    {f : Fin r → μ}
    {e : Fin r → ι} (h : (Matrix.of fun i j => M (f i) (e j)).det ≠ 0)
    (hKernel3 : ∃ a : ι → K, a ≠ 0 ∧ ∀ m, ∑ l, M m l * a l = 0) : ∃ l₀, l₀ ∉ Set.range e := by
  obtain ⟨a, ha, hm⟩ := hKernel3
  by_contra imported_bound_spec
  push Not at imported_bound_spec
  have he := injective_of_det_ne_zero M h
  have hmul : (Matrix.of fun i j => M (f i) (e j)).mulVec (a ∘ e) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_of_injective e he _ (fun l => M (f i) l * a l) (fun l hl => absurd (imported_bound_spec l) hl)
      (fun k => rfl)]
    exact hm (f i)
  have hz := Matrix.eq_zero_of_mulVec_eq_zero h hmul
  exact ha (funext fun l => by
    obtain ⟨k, rfl⟩ := imported_bound_spec l
    exact congrFun hz k)

end KernelBoundOfHeightEstimate

end ArithmeticCore.V.HeightBounds3.SubstMap

end

end

section

noncomputable section
namespace ArithmeticCore.V.HeightBounds3.SubstMap
open StatementData MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

namespace CoordinateRelationOfKernelBound

def splitVariables2 {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial π ℤ) :=
  sumAlgEquiv ℤ ι π (rename Sum.swap Q)

theorem subst_eq_map_splitVariables {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ) :
    subst p Q = map (aeval p).toRingHom (splitVariables2 Q) := by
  unfold subst splitVariables2
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    simp only [map_mul, hP]
    congr 1
    rcases k with k | i <;> simp

theorem coeff_subst_eq_aeval_coeff {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial (π ⊕ ι) ℤ)
    (m : ι →₀ ℕ) :
    (subst p Q).coeff m = aeval p ((splitVariables2 Q).coeff m) := by
  rw [subst_eq_map_splitVariables, coeff_map]
  rfl

theorem coeff_splitVariables_eq_zero_of_degree_lt {π ι : Type} (Q : MvPolynomial (π ⊕ ι) ℤ) (m : ι →₀ ℕ) (i : ι)
    (hm : Q.totalDegree < m i) : (splitVariables2 Q).coeff m = 0 := by
  ext γ
  have key : (rename Sum.swap Q).coeff (Finsupp.sumElim m γ) = 0 := by
    by_contra h
    have h1 : (Finsupp.sumElim m γ).degree ≤ (rename Sum.swap Q).totalDegree :=
        le_totalDegree (mem_support_iff.2 h)
    have h2 := totalDegree_rename_le Sum.swap Q
    have h3 := Finsupp.le_degree (Sum.inl i) (Finsupp.sumElim m γ)
    simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h3
    omega
  simpa [splitVariables2, PolynomialBoundProperties.coeff_coeff_sum_alg_equiv9] using key

theorem bounded_coeff_splitVariables {π ι : Type} {g : ℕ} {Q : MvPolynomial (π ⊕ ι) ℤ}
    (hQ : Bounded2 g Q)
    (m : ι →₀ ℕ) : Bounded2 g ((splitVariables2 Q).coeff m) :=
  PolynomialBoundProperties.bounded_coeff_sum_alg_equiv7 (PolynomialBoundProperties.bounded_rename20 hQ _) m

theorem sum_eq_sum_compl_of_eq_zero2 {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid F] (T : Finset ι)
    (f : ι → F) (hf : ∀ l ∈ T, f l = 0) : ∑ l, f l = ∑ j : {i // i ∉ T}, f j := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) f]
  simp [hf]

def exponentFinsupp {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} (β : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (β j : ℕ)

theorem exponentFinsupp_injective {κ : Type} [Fintype κ] [DecidableEq κ] {D : ℕ} :
    Function.Injective (exponentFinsupp : (κ → Fin (D + 1)) → κ →₀ ℕ) := fun β β' h =>
  funext fun j => Fin.ext (by simpa [exponentFinsupp] using DFunLike.congr_fun h j)

def boxPolynomial {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) :
    MvPolynomial κ F :=
  ∑ β, monomial (exponentFinsupp β) (a β)

theorem coeff_boxPolynomial_exponentFinsupp {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F)
    (β : κ → Fin (D + 1)) : (boxPolynomial a).coeff (exponentFinsupp β) = a β := by
  classical
  rw [boxPolynomial, coeff_sum, Finset.sum_eq_single β]
  · simp
  · intro β' _ hβ'
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => absurd (exponentFinsupp_injective h) hβ'
  · simp

theorem aeval_boxPolynomial {κ F A : Type} [Fintype κ] [DecidableEq κ] [CommRing F] [CommRing A]
    [Algebra F A] {D : ℕ}
    (a : (κ → Fin (D + 1)) → F) (v : κ → A) :
    aeval v (boxPolynomial a) = ∑ β, a β • ∏ j, v j ^ (β j : ℕ) := by
  simp [boxPolynomial, aeval_monomial, Finsupp.prod_fintype, exponentFinsupp, Algebra.smul_def]

theorem boxPolynomial_ne_zero2 {κ F : Type} [Fintype κ] [DecidableEq κ] [CommSemiring F] {D : ℕ}
    {a : (κ → Fin (D + 1)) → F}
    (ha : a ≠ 0) : boxPolynomial a ≠ 0 := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 ha
  intro h
  have hc := coeff_boxPolynomial_exponentFinsupp a β
  rw [h] at hc
  exact hβ (by simpa using hc.symm)

def auxGenerator {π ι : Type} (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (l : ι) :
    {i // i ∉ T} ⊕ Option T → MvPolynomial (π ⊕ ι) ℤ
  | .inl i => ρ i
  | .inr o => X (.inr (o.elim l Subtype.val))

theorem exists_nonzero_solution_of_mass_lt {ι E F : Type} [Fintype ι] [DecidableEq ι] [Fintype E] [Field F]
    (ε : E → MvPolynomial ι F)
    (n : ℕ) (hε : ∀ β (m : ι →₀ ℕ) i, n < m i → (ε β).coeff m = 0)
    (hcard : card (ι → Fin (n + 1)) < card E) :
    ∃ a : E → F, a ≠ 0 ∧ ∑ β, a β • ε β = 0 := by
  classical
  set M : Matrix (ι → Fin (n + 1)) E F := Matrix.of fun m β => (ε β).coeff (exponentFinsupp m)
  have hKerNeBot : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using hcard)
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKerNeBot
  refine ⟨a, ha0, ?_⟩
  ext m
  rw [coeff_sum]
  refine (?_ : _ = (0 : F)).trans (by simp)
  by_cases hm : ∀ i, m i ≤ n
  · have hmEqFinEncoding : m = exponentFinsupp fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (n + 1)) := by
      ext i; simp [exponentFinsupp]
    have := congrFun (LinearMap.mem_ker.1 ha) fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    rw [hmEqFinEncoding]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
  · simp only [not_forall, not_le] at hm
    obtain ⟨i, hi⟩ := hm
    exact Finset.sum_eq_zero fun β _ => by rw [coeff_smul, hε β m i hi, smul_zero]

end CoordinateRelationOfKernelBound

end ArithmeticCore.V.HeightBounds3.SubstMap

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.HeightBounds3

def complementJacobianDet {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) :
    MvPolynomial ι R :=
  Matrix.det fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)

def JacobianNonvanishingAtRegular : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F), IsRegularSystemAt T ρ x → aeval x (complementJacobianDet T ρ) ≠ 0

def JacobianPrimeDescent : Prop := ∀ (ι A : Type) [Fintype ι] [DecidableEq ι] [CommRing A] [IsDomain A]
    (T : Finset ι)
  (ρ : ι → MvPolynomial ι A) (P : Ideal (MvPolynomial ι A)), P.IsPrime → (∀ i ∉ T, ρ i ∈ P) →
      complementJacobianDet T ρ ∉ P →
    ∃ q : Ideal (MvPolynomial ι A), q.IsPrime ∧ q ≤ P ∧ (∀ i ∉ T, ρ i ∈ q) ∧
      ∀ f : MvPolynomial T A, rename Subtype.val f ∈ q → f = 0

def PrimePointSpecialization : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] [Fintype ι]
    (z : RationalPoint2 K F)
  (T : Finset ι) (x : ι → F) (q : Ideal (MvPolynomial ι z.A)), q.IsPrime →
  Subfield.closure (z.A : Set K) = ⊤ → q ≤ RingHom.ker (eval₂Hom z.φ x) →
  (∀ f : MvPolynomial T z.A, rename Subtype.val f ∈ q → f = 0) →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : RationalPoint2 K' F), InvMemOfValNeZero z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ r ∈ q, eval₂ ((algebraMap K K').comp z.A.subtype) x' r = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def RegularSystemLiftReduction : Prop := JacobianNonvanishingAtRegular → JacobianPrimeDescent → PrimePointSpecialization →
    SubstMap.RegularSystemExtension

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

theorem jacobian_eval_ne_zero_of_regular : JacobianNonvanishingAtRegular := by
  intro ι R F _ _ _ _ _ T ρ x hx hDetAux4
  classical
  set M : Matrix {l // l ∉ T} {l // l ∉ T} F := fun i j => aeval x (pderiv (j : ι) (ρ i))
  have hM : M.det = 0 :=
    (AlgHom.map_det (aeval x) (Matrix.of fun i j : {l // l ∉ T} =>
        pderiv (j : ι) (ρ i))).symm.trans hDetAux4
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  set v : ι → F := fun l => if h : l ∈ T then 0 else w ⟨l, h⟩
  have hWitness : v = 0 := by
    refine hx.2 v (fun l hl => by simp [v, hl]) (fun i hi => ?_)
    have hAction4 := congrFun hw ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M] at hAction4
    rw [← hAction4]
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    simp [v, mul_comm]
    exact Finset.sum_congr rfl fun l _ => by simp [l.2]
  apply hw0
  funext j
  have hj := congrFun hWitness j
  simpa [v, j.2] using hj

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting

end

end

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.HeightBounds3

namespace RegularSystemLiftReduction

theorem eval2_aeval_sumElim_C {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem map_aeval_sumElim_C {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) =
        aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem complementJacobianDet_map {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    complementJacobianDet T (fun i => map ψ (ρ i)) = map ψ (complementJacobianDet T ρ) := by
  unfold complementJacobianDet
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end RegularSystemLiftReduction

open RegularSystemLiftReduction in
theorem regular_system_lift_reduction : RegularSystemLiftReduction := by
  intro hDetAux4 hCompare hlift K F π ι _ _ _ _ _ z p T ρ x hp hRangeAux het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let quotientMap : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have hMapConstants : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, RationalPoint2.val, hp k]
  have hMapSubst : (fun i => map z.φ (quotientMap i)) = fun i => SubstMap.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [quotientMap, map_aeval_sumElim_C, hMapConstants, SubstMap.subst]
  have hAevalMap : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (quotientMap i) = aeval x (SubstMap.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun hMapSubst i, hAevalMap]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, quotientMap i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have hJacNotMem : complementJacobianDet T quotientMap ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← hAevalMap, ← complementJacobianDet_map, hMapSubst] at h
    exact hDetAux4 ι F F T _ x het h
  obtain ⟨q, hq, hqAux, hqRho, hqLeT⟩ := hCompare ι z.A T quotientMap P hPprime hmem hJacNotMem
  obtain ⟨K', _, _, x', z', hloc, hA, hx, hzLift, hind, hadj⟩ := hlift K F ι z T x q hq hRangeAux hqAux hqLeT
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := hzLift (quotientMap i) (hqRho i hi)
  rwa [eval2_aeval_sumElim_C] at h

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.RegularSystemPrimeLifting

end

end
