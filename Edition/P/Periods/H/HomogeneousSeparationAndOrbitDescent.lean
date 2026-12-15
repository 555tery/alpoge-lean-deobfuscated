/- Reading edition
Develops linear normalization and homogeneous polynomial separation, then constructs
bounded orbit generators and invariant spanning sums for semilinear actions.
-/

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.SimpleRing.Principal

namespace Reduction24

open MvPolynomial

section AuxiliaryPolynomials
variable {σ R : Type} [CommRing R] [Algebra ℂ R]

private theorem natDegree_coeff_prod_le {S : Type} [CommRing S] (s : Finset σ) (f : σ →
    Polynomial S) (n : σ → ℕ)
    (h : ∀ i, (f i).natDegree ≤ n i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, n i) = ∏ i ∈ s, (f i).coeff (n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (add_le_add (h i) ih.1),
      by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (h i) ih.1, ih.2]⟩

private theorem eval_homogeneousComponent_monomial (z : σ → ℂ) (m : σ →₀ ℕ) (c : ℂ) (n : ℕ) :
    eval z (homogeneousComponent n (monomial m c)) =
      if n = m.degree then c * ∏ i ∈ m.support, z i ^ m i else 0 := by
  rw [homogeneousComponent_of_mem (n := m.degree) (isHomogeneous_monomial c rfl)]
  split_ifs
  · rw [eval_monomial]; rfl
  · simp

private theorem line_restriction_leading_coeff (a : σ → R) (z : σ → ℂ) (P : MvPolynomial σ ℂ) {d : ℕ}
    (hd : P.totalDegree ≤ d) :
    (aeval (fun i => Polynomial.C (a i) + Polynomial.C (algebraMap ℂ R (z i)) * Polynomial.X)
      P).natDegree ≤ d ∧
      (aeval (fun i => Polynomial.C (a i) + Polynomial.C (algebraMap ℂ R (z i)) * Polynomial.X)
        P).coeff d =
        algebraMap ℂ R (eval z (homogeneousComponent d P)) := by
  set g : σ → Polynomial R :=
    fun i => Polynomial.C (a i) + Polynomial.C (algebraMap ℂ R (z i)) * Polynomial.X with hg
  have one : ∀ i, (g i).natDegree ≤ 1 := fun i =>
    Polynomial.natDegree_add_le_of_degree_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
  have top : ∀ i, (g i).coeff 1 = algebraMap ℂ R (z i) := fun i => by
    simp [hg, Polynomial.coeff_C]
  have mono : ∀ m ∈ P.support, (aeval g (monomial m (P.coeff m))).natDegree ≤ d ∧
      (aeval g (monomial m (P.coeff m))).coeff d =
        algebraMap ℂ R (eval z (homogeneousComponent d (monomial m (P.coeff m)))) := by
    intro m hm
    have le : m.degree ≤ d := (le_totalDegree hm).trans hd
    obtain ⟨h1, h2⟩ := natDegree_coeff_prod_le m.support (fun i => g i ^ m i) (fun i => m i)
      fun i => by simpa using Polynomial.natDegree_pow_le_of_le (m i) (one i)
    have h3 : ∀ i, (g i ^ m i).coeff (m i) = algebraMap ℂ R (z i) ^ m i := fun i => by
      simpa [top] using Polynomial.coeff_pow_of_natDegree_le (m := m i) (one i)
    have deg : m.degree = ∑ i ∈ m.support, m i := rfl
    rw [aeval_monomial, Finsupp.prod, Polynomial.algebraMap_apply, eval_homogeneousComponent_monomial,
      Polynomial.coeff_C_mul]
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (h1.trans (deg ▸ le)), ?_⟩
    split_ifs with h
    · rw [h, deg, h2]
      simp [h3]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (h1.trans_lt (deg ▸ lt_of_le_of_ne le (Ne.symm h)))]
      simp
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
  exact ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (mono m hm).1,
    Finset.sum_congr rfl fun m hm => (mono m hm).2⟩

private theorem integral_after_linear_shift (x : σ → R) (t : R) (z : σ → ℂ) {P : MvPolynomial σ ℂ}
    {d : ℕ}
    (hd : P.totalDegree ≤ d) (zero : aeval x P = 0) (ne : eval z (homogeneousComponent d P) ≠ 0) :
    IsIntegral (Algebra.adjoin ℂ (Set.range fun i => x i - z i • t)) t := by
  set S := Algebra.adjoin ℂ (Set.range fun i => x i - z i • t)
  let a : σ → S := fun i => ⟨x i - z i • t, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  obtain ⟨h1, h2⟩ := line_restriction_leading_coeff a z P hd
  set F := aeval (fun i => Polynomial.C (a i) + Polynomial.C (algebraMap ℂ S (z i)) * Polynomial.X)
    P with hF
  have root : Polynomial.aeval t F = 0 := by
    rw [← zero, hF]
    refine AlgHom.congr_fun (φ₁ := ((Polynomial.aeval t).restrictScalars ℂ).comp (aeval _))
      (φ₂ := aeval x) ?_ P
    ext i
    simp [a, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  refine ⟨Polynomial.C (algebraMap ℂ S (eval z (homogeneousComponent d P))⁻¹) * F,
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
      ((Polynomial.natDegree_C_mul_le _ _).trans h1) ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, h2, ← map_mul, inv_mul_cancel₀ ne, map_one]
  · rw [← Polynomial.aeval_def, map_mul, root, mul_zero]

private theorem isIntegral_trans_adjoin2 {B : Type} [CommRing B] [Algebra ℂ B] [Algebra B R]
    [IsScalarTower ℂ B R]
    {s : Set R} (hs : ∀ x ∈ s, IsIntegral B x) {t : R} (ht : IsIntegral (Algebra.adjoin ℂ s) t) :
    IsIntegral B t := by
  have le : Algebra.adjoin ℂ s ≤ (integralClosure B R).restrictScalars ℂ := Algebra.adjoin_le hs
  refine isIntegral_trans (A := integralClosure B R) t ?_
  exact IsIntegral.map_of_comp_eq (T := integralClosure B R) (Subalgebra.inclusion le).toRingHom
    (RingHom.id R) rfl ht

private theorem top_homogeneousComponent_ne_zero {P : MvPolynomial σ ℂ} (h : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  obtain ⟨m, hm, eq⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 h)
    fun m => m.sum fun _ e => e
  rw [← support_nonempty, support_homogeneousComponent]
  exact ⟨m, Finset.mem_filter.2 ⟨hm, eq.symm⟩⟩

private theorem coeff_ray_eq_homogeneousComponent (v : σ → ℂ) (Q : MvPolynomial σ ℂ) (n : ℕ) :
    (aeval (fun i => Polynomial.C (v i) * Polynomial.X) Q).coeff n = eval v
      (homogeneousComponent n Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    have deg : m.degree = ∑ i ∈ m.support, m i := rfl
    rw [eval_homogeneousComponent_monomial, aeval_monomial, Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_pow,
      ← map_prod,
      Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, deg]
    split_ifs <;> simp
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]

private theorem eval_ray_eq_smul (v : σ → ℂ) (Q : MvPolynomial σ ℂ) (c : ℂ) :
    (aeval (fun i => Polynomial.C (v i) * Polynomial.X) Q).eval c = eval (c • v) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, Polynomial.eval_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.eval_mul, hP, aeval_X, eval_X, Polynomial.eval_C,
      Polynomial.eval_X,
      Pi.smul_apply, smul_eq_mul, mul_comm c]

private theorem homogeneousComponent_eq_coeff_of_ray {v : σ → ℂ} {Q : MvPolynomial σ ℂ} {F : Polynomial ℂ}
    (h : ∀ c : ℂ, eval (c • v) Q = F.eval c) (n : ℕ) :
      eval v (homogeneousComponent n Q) = F.coeff n := by
  rw [← coeff_ray_eq_homogeneousComponent, Polynomial.funext (q := F) fun c => (eval_ray_eq_smul v Q c).trans (h c)]

private theorem eval_smul_of_isHomogeneous15 {Q : MvPolynomial σ ℂ} {n : ℕ} (h : Q.IsHomogeneous n)
    (v : σ → ℂ) (c : ℂ) :
    eval (c • v) Q = c ^ n * eval v Q := by
  have : aeval (fun i => Polynomial.C (v i) * Polynomial.X) Q = Polynomial.monomial n
    (eval v Q) := by
    ext k
    rw [coeff_ray_eq_homogeneousComponent, homogeneousComponent_of_mem (n := n) h, Polynomial.coeff_monomial]
    by_cases e : k = n
    · simp [e]
    · simp [e, Ne.symm e]
  rw [← eval_ray_eq_smul, this, Polynomial.eval_monomial, mul_comm]

private theorem exists_monic_relation_bounded [IsDomain R] {w : σ → R} (hw : AlgebraicIndependent ℂ w)
    {t : R}
    (ht : IsIntegral (Algebra.adjoin ℂ (Set.range w)) t) {Q : MvPolynomial (Option σ) ℂ}
      (ne : Q ≠ 0) {r : ℕ}
    (deg : Q.totalDegree ≤ r) (zero : aeval (fun o => o.elim t w) Q = 0) :
    ∃ G : Polynomial (MvPolynomial σ ℂ), G.Monic ∧ G.natDegree ≤ r ∧
      G.eval₂ (aeval w : MvPolynomial σ ℂ →ₐ[ℂ] R).toRingHom t = 0 := by
  let : Algebra (MvPolynomial σ ℂ) R := (aeval w : MvPolynomial σ ℂ →ₐ[ℂ] R).toRingHom.toAlgebra
  have eq : ∀ b, algebraMap (MvPolynomial σ ℂ) R b = aeval w b := fun _ => rfl
  have : IsScalarTower ℂ (MvPolynomial σ ℂ) R := IsScalarTower.of_algebraMap_eq fun c => by
    simp [eq]
  have : FaithfulSMul (MvPolynomial σ ℂ) R := (faithfulSMul_iff_algebraMap_injective _ _).2 hw
  have int : IsIntegral (MvPolynomial σ ℂ) t := by
    refine isIntegral_trans_adjoin2 ?_ ht
    rintro _ ⟨j, rfl⟩
    have := isIntegral_algebraMap (R := MvPolynomial σ ℂ) (A := R) (x := X j)
    rwa [eq, aeval_X] at this
  have root : Polynomial.aeval t (optionEquivLeft ℂ σ Q) = 0 := by
    rw [← zero]
    refine AlgHom.congr_fun (φ₁ := ((Polynomial.aeval t).restrictScalars ℂ).comp
      (optionEquivLeft ℂ σ).toAlgHom)
      (φ₂ := aeval fun o => o.elim t w) ?_ Q
    ext o
    cases o <;> simp [eq]
  refine ⟨minpoly _ t, minpoly.monic int, ?_, minpoly.aeval _ t⟩
  refine (Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd int root) (by
    simpa using ne)).trans ?_
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree _ _).trans deg

private theorem card_le_of_integral_over [IsDomain R] [Fintype σ] {m : ℕ} {w : Fin m → R}
    (hw : ∀ x : R, IsIntegral (Algebra.adjoin ℂ (Set.range w)) x) {v : σ →
      R} (hWitness : AlgebraicIndependent ℂ v) :
    Fintype.card σ ≤ m := by
  have : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range w)) R := ⟨hw⟩
  have := hWitness.cardinalMk_le_trdeg.trans
    ((Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w)).trans Cardinal.mk_range_le)
  simpa using this

private theorem exists_linear_map_of_forms {κ : Type} (l : κ → MvPolynomial σ ℂ)
    (h : ∀ k, (l k).IsHomogeneous 1) :
      ∃ L : (σ → ℂ) →ₗ[ℂ] (κ → ℂ), ∀ v k, L v k = eval v (l k) := by
  have one : ∀ k, ∃ f : (σ → ℂ) →ₗ[ℂ] ℂ, ∀ v, f v = eval v (l k) := by
    intro k
    have mem : l k ∈ Submodule.span ℂ (Set.range (X : σ → MvPolynomial σ ℂ)) :=
      homogeneousSubmodule_one_eq_span_X (σ := σ) (R := ℂ) ▸ h k
    generalize l k = x at mem
    induction mem using Submodule.span_induction with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact ⟨LinearMap.proj i, fun v => by simp⟩
    | zero => exact ⟨0, fun v => by simp⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨f, hf⟩ := hx
      obtain ⟨g, hg⟩ := hy
      exact ⟨f + g, fun v => by simp [hf, hg]⟩
    | smul c _ _ hx =>
      obtain ⟨f, hf⟩ := hx
      exact ⟨c • f, fun v => by simp [hf]⟩
  choose f hf using one
  exact ⟨LinearMap.pi f, fun v k => hf k v⟩

end AuxiliaryPolynomials

variable {A ι τ : Type} [Fintype ι] [Fintype τ] {p : A → ι → ℂ} {r : ℕ}

theorem noether_normalization_in_span {R : Type} [CommRing R] [Nontrivial R] [Algebra ℂ R] (n : ℕ)
    (u : Fin n → R) :
    ∃ (m : ℕ) (w : Fin m → R), (∀ j, w j ∈ Submodule.span ℂ (Set.range u)) ∧
      AlgebraicIndependent ℂ w ∧ ∀ i, IsIntegral (Algebra.adjoin ℂ (Set.range w)) (u i) := by
  induction n with
  | zero => exact ⟨0, u, fun j => j.elim0, algebraicIndependent_empty_type, fun i => i.elim0⟩
  | succ n ih =>
    by_cases h : AlgebraicIndependent ℂ u
    · exact ⟨n + 1, u, fun j => Submodule.subset_span ⟨j, rfl⟩, h, fun i =>
        isIntegral_algebraMap (x := (⟨u i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ
          (Set.range u)))⟩
    rw [algebraicIndependent_iff] at h
    push Not at h
    obtain ⟨P, zero, ne⟩ := h
    obtain ⟨z, hz⟩ :
      ∃ z : Fin (n + 1) → ℂ, eval z (X 0 * homogeneousComponent P.totalDegree P) ≠ 0 := by
      by_contra all
      push Not at all
      exact mul_ne_zero (X_ne_zero 0) (top_homogeneousComponent_ne_zero ne)
        (MvPolynomial.funext fun z => by rw [all z, map_zero])
    rw [map_mul, eval_X, mul_ne_zero_iff] at hz
    set t := (z 0)⁻¹ • u 0 with ht
    obtain ⟨m, w, span, free, int⟩ := ih fun i => u i.succ - z i.succ • t
    have all : ∀ x ∈ Set.range fun i => u i - z i • t,
      IsIntegral (Algebra.adjoin ℂ (Set.range w)) x := by
      rintro _ ⟨i, rfl⟩
      refine Fin.cases ?_ int i
      simp only [ht, smul_smul, mul_inv_cancel₀ hz.1, one_smul, sub_self]
      exact isIntegral_zero
    have hAll5 := isIntegral_trans_adjoin2 all (integral_after_linear_shift u t z le_rfl zero hz.2)
    refine ⟨m, w, fun j => Submodule.span_le.2 ?_ (span j), free, fun i => ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
    · have := (all _ ⟨i, rfl⟩).add (hAll5.smul (algebraMap ℂ (Algebra.adjoin ℂ (Set.range w)) (z i)))
      simpa using this

theorem exists_homogeneous_degree_witness (a₀ : A)
    (prime : ∀ Q Q' : MvPolynomial ι ℂ, (∀ a (c : ℂ), eval (c • p a) (Q * Q') = 0) →
      (∀ a (c : ℂ), eval (c • p a) Q = 0) ∨ ∀ a (c : ℂ), eval (c • p a) Q' = 0)
    {e : τ → ι} (free : ∀ (Q : MvPolynomial τ ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (p a ∘ e) Q = 0) → Q = 0)
    (dependent : ∀ L : (ι → ℂ) →ₗ[ℂ] (Option τ → ℂ), ∃ Q : MvPolynomial (Option τ) ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous r ∧
      ∀ a, eval (L (p a)) Q = 0)
    {y : ι → ℂ} {P : MvPolynomial ι ℂ} {d : ℕ} (hP : P.IsHomogeneous d) (zero : ∀ a,
      eval (p a) P = 0)
    (ne : eval y P ≠ 0) : ∃ Q : MvPolynomial ι ℂ, Q.IsHomogeneous r ∧ (∀ a, eval (p a) Q = 0) ∧
      eval y Q ≠ 0 := by
  classical
  let I : Ideal (MvPolynomial ι ℂ) := ⨅ (a : A) (c : ℂ), RingHom.ker (eval (c • p a))
  have mem : ∀ Q, Q ∈ I ↔ ∀ a (c : ℂ), eval (c • p a) Q = 0 := fun Q => by
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  have : I.IsPrime :=
    ⟨fun h => one_ne_zero ((map_one _).symm.trans ((mem 1).1 (h ▸ Submodule.mem_top) a₀ 1)),
    fun h => by simpa only [mem] using prime _ _ ((mem _).1 h)⟩
  let π := Ideal.Quotient.mkₐ ℂ I
  have ker : ∀ Q, π Q = 0 ↔ ∀ a (c : ℂ), eval (c • p a) Q = 0 := fun Q =>
    Ideal.Quotient.eq_zero_iff_mem.trans (mem Q)
  have form : ∀ {Q n}, Q.IsHomogeneous n → (∀ a, eval (p a) Q = 0) → π Q = 0 := fun h h0 =>
    (ker _).2 fun a c => by rw [eval_smul_of_isHomogeneous15 h, h0, mul_zero]
  have comp : ∀ {κ : Type} (l : κ → MvPolynomial ι ℂ) Q,
    aeval (fun k => π (l k)) Q = π (aeval l Q) :=
    fun l Q => (AlgHom.congr_fun (comp_aeval l π) Q).symm
  have value : ∀ {κ : Type} (l : κ → MvPolynomial ι ℂ) Q v,
      eval v (aeval l Q) = eval (fun k => eval v (l k)) Q :=
    fun l Q v => AlgHom.congr_fun (comp_aeval l (aeval v)) Q
  obtain ⟨i₀, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra all
    push Not at all
    have : y = (0 : ℂ) • p a₀ := funext fun i => by simp [all]
    rw [this, eval_smul_of_isHomogeneous15 hP, zero, mul_zero] at ne
    exact ne rfl
  let T : MvPolynomial ι ℂ := (y i₀)⁻¹ • X i₀
  have hT : T.IsHomogeneous 1 := (homogeneousSubmodule ι ℂ 1).smul_mem _ (isHomogeneous_X ℂ i₀)
  have scaledProfile : eval y T = 1 := by simp [T, hi]
  have base : IsIntegral (Algebra.adjoin ℂ (Set.range fun i => π (X i) - y i • π T)) (π T) :=
    integral_after_linear_shift _ _ y hP.totalDegree_le (by
      rw [comp, aeval_X_left_apply]; exact form hP zero)
      (by rwa [homogeneousComponent_eq_self hP])
  obtain ⟨m, w, span, ind, int⟩ := noether_normalization_in_span (Fintype.card ι)
    fun k => π (X ((Fintype.equivFin ι).symm k)) - y ((Fintype.equivFin ι).symm k) • π T
  have hIntGen : ∀ i, IsIntegral (Algebra.adjoin ℂ (Set.range w)) (π (X i) - y i • π T) := fun i => by
    simpa using int (Fintype.equivFin ι i)
  have hIntegral3 : IsIntegral (Algebra.adjoin ℂ (Set.range w)) (π T) :=
    isIntegral_trans_adjoin2 (by rintro _ ⟨i, rfl⟩; exact hIntGen i) base
  have hIntAll : ∀ x : MvPolynomial ι ℂ ⧸ I, IsIntegral (Algebra.adjoin ℂ (Set.range w)) x := by
    intro x
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I x
    induction Q using MvPolynomial.induction_on with
    | C c =>
      exact isIntegral_algebraMap (x := algebraMap ℂ (Algebra.adjoin ℂ (Set.range w)) c)
    | add Q Q' h h' => rw [map_add]; exact IsIntegral.add h h'
    | mul_X Q i h =>
      rw [map_mul]
      refine IsIntegral.mul h ?_
      have := (hIntGen i).add (hIntegral3.smul (algebraMap ℂ (Algebra.adjoin ℂ (Set.range w)) (y i)))
      rwa [algebraMap_smul, sub_add_cancel] at this
  have lift : ∀ j, ∃ W : MvPolynomial ι ℂ, W.IsHomogeneous 1 ∧ eval y W = 0 ∧ π W = w j := by
    intro j
    have hj := span j
    generalize w j = x at hj
    induction hj using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨X ((Fintype.equivFin ι).symm k) - y ((Fintype.equivFin ι).symm k) • T,
        (isHomogeneous_X ℂ _).sub ((homogeneousSubmodule ι ℂ 1).smul_mem _ hT),
        by rw [map_sub, smul_eval, scaledProfile, eval_X, mul_one, sub_self], by rw [map_sub, map_smul]⟩
    | zero => exact ⟨0, isHomogeneous_zero _ _ _, map_zero _, map_zero _⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨U, h1, h2, h3⟩ := hx
      obtain ⟨V, h4, h5, h6⟩ := hy
      exact ⟨U + V, h1.add h4, by rw [map_add, h2, h5, add_zero], by rw [map_add, h3, h6]⟩
    | smul c _ _ hx =>
      obtain ⟨U, h1, h2, h3⟩ := hx
      exact ⟨c • U, (homogeneousSubmodule ι ℂ 1).smul_mem _ h1, by rw [smul_eval, h2, mul_zero],
        by rw [map_smul, h3]⟩
  choose W hW isType_fin_arrow hComp34 using lift
  have rel : ∀ l : Option τ → MvPolynomial ι ℂ, (∀ o, (l o).IsHomogeneous 1) →
      ∃ Q : MvPolynomial (Option τ) ℂ, Q ≠ 0 ∧ Q.IsHomogeneous r ∧
        aeval (fun o => π (l o)) Q = 0 := by
    intro l hl
    obtain ⟨L, hL⟩ := exists_linear_map_of_forms l hl
    obtain ⟨Q, h1, h2, h3⟩ := dependent L
    refine ⟨Q, h1, h2, (comp l Q).trans (form (h2.aeval l hl) fun a => ?_)⟩
    rw [value, ← h3 a]
    exact congrArg (fun v => eval v Q) (funext fun o => (hL _ o).symm)
  have le : m ≤ Fintype.card τ := by
    by_contra lt
    obtain ⟨f⟩ : Nonempty (Option τ ↪ Fin m) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨Q, h1, -, h3⟩ := rel (fun o => W (f o)) fun o => hW _
    simp only [hComp34] at h3
    exact h1 (algebraicIndependent_iff.1 (ind.comp f f.injective) Q h3)
  have ge : Fintype.card τ ≤ m := by
    refine card_le_of_integral_over hIntAll (v := fun k =>
      π (X (e k))) (algebraicIndependent_iff.2 fun Q h => ?_)
    rw [comp, ker] at h
    rw [← sum_homogeneousComponent Q]
    refine Finset.sum_eq_zero fun n _ => free _ n (homogeneousComponent_isHomogeneous n Q) fun a =>
      ?_
    refine homogeneousComponent_eq_coeff_of_ray (F := 0) (fun c => ?_) n
    have := h a c
    rw [value] at this
    simp only [eval_X] at this
    exact this.trans Polynomial.eval_zero.symm
  let g : τ ≃ Fin m := Fintype.equivFinOfCardEq (le_antisymm ge le)
  obtain ⟨Q, h1, h2, h3⟩ := rel (fun o => o.elim T fun k => W (g k)) fun o => by
    cases o
    exacts [hT, hW _]
  obtain ⟨G, monic, deg, root⟩ := exists_monic_relation_bounded (ind.comp g g.injective) (t := π T)
    (by rwa [g.surjective.range_comp]) h1 h2.totalDegree_le (by
      rw [← h3]
      congr 2
      funext o
      cases o
      exacts [rfl, (hComp34 _).symm])
  let F : MvPolynomial ι ℂ :=
    G.eval₂ (aeval fun k => W (g k) : MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial ι ℂ).toRingHom T
  have hF : π F = 0 := by
    rw [← root]
    refine (Polynomial.hom_eval₂ G _ π.toRingHom T).trans ?_
    congr 1
    exact RingHom.ext fun b => ((comp _ b).symm.trans (by simp only [hComp34]; rfl))
  have upperRay : ∀ c : ℂ, eval (c • y) F = (G.map (eval 0)).eval c := by
    intro c
    rw [Polynomial.hom_eval₂, Polynomial.eval_map, eval_smul_of_isHomogeneous15 hT, scaledProfile, pow_one,
      mul_one]
    congr 1
    refine RingHom.ext fun b => (value _ b _).trans ?_
    simp only [eval_smul_of_isHomogeneous15 (hW _), isType_fin_arrow, mul_zero]
    rfl
  refine ⟨homogeneousComponent G.natDegree F * X i₀ ^ (r - G.natDegree), ?_, fun a => ?_, ?_⟩
  · have := (homogeneousComponent_isHomogeneous G.natDegree F).mul (isHomogeneous_X_pow i₀
      (r - G.natDegree))
    rwa [Nat.add_sub_cancel' deg] at this
  · rw [map_mul, homogeneousComponent_eq_coeff_of_ray (F := 0) fun c =>
      ((ker F).1 hF a c).trans Polynomial.eval_zero.symm,
      Polynomial.coeff_zero, zero_mul]
  · rw [map_mul, homogeneousComponent_eq_coeff_of_ray upperRay, Polynomial.coeff_map, monic.coeff_natDegree, map_one,
      one_mul,
      map_pow, eval_X]
    exact pow_ne_zero _ hi

end Reduction24

namespace Reduction24

open Function

theorem exists_bounded_orbit_separator {ω ω' : ℂ} {B : ℕ} (h : (Set.range fun σ : RingAut ℂ =>
    σ ω).encard ≤ B)
    (h' : (Set.range fun σ : RingAut ℂ => σ ω').encard ≤ B) : ∃ t ≤ B * B,
      (Set.range fun σ : RingAut ℂ => σ (ω + t * ω')).encard ≤ (B * B : ℕ) ∧
        ∀ σ : RingAut ℂ, σ (ω + t * ω') = ω + t * ω' → σ ω = ω ∧ σ ω' = ω' := by
  have hP : ((Set.range fun σ : RingAut ℂ => σ ω) ×ˢ Set.range fun σ : RingAut ℂ =>
    σ ω').encard ≤ (B * B : ℕ) := by
    rw [Set.encard_prod, Nat.cast_mul]
    exact mul_le_mul' h h'
  have key : ∃ t ≤ B * B, ∀ σ : RingAut ℂ, σ (ω + t * ω') = ω + t * ω' → σ ω = ω ∧ σ ω' = ω' := by
    by_contra hn
    push Not at hn
    choose! f hf hf' using hn
    have hc : (Set.Iic (B * B)).encard ≤ (B * B : ℕ) := by
      refine (Set.encard_le_encard_of_injOn (f := fun t => (f t ω, f t ω')) (fun t _ => ?_)
        fun t ht u hu e => ?_).trans hP
      · exact ⟨⟨f t, rfl⟩, ⟨f t, rfl⟩⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have h1 := hf t ht
        have h2 := hf u hu
        rw [map_add, map_mul, map_natCast] at h1 h2
        have h3 : f t ω' ≠ ω' := fun hFix => hf' t ht (by rw [hFix] at h1; exact add_right_cancel h1) hFix
        have h4 : ((t : ℂ) - u) * (f t ω' - ω') = 0 := by
          rw [← e1, ← e2] at h2
          linear_combination h1 - h2
        exact Nat.cast_injective (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right
          (sub_ne_zero.2 h3)))
    rw [← Finset.coe_Iic, Set.encard_coe_eq_coe_finsetCard, Nat.card_Iic, Nat.cast_le] at hc
    omega
  obtain ⟨t, ht, key⟩ := key
  refine ⟨t, ht, (Set.encard_le_encard ?_).trans
    ((Set.encard_image_le (fun p : ℂ × ℂ => p.1 + t * p.2) _).trans hP), key⟩
  rintro _ ⟨σ, rfl⟩
  exact ⟨(σ ω, σ ω'), ⟨⟨σ, rfl⟩, ⟨σ, rfl⟩⟩, by simp⟩

theorem exists_invariant_orbit_sums_spanning {Γ : Subgroup (RingAut ℂ)} {ω : ℂ} {B : ℕ} (h : (Set.range fun σ : Γ =>
    σ.1 ω).encard ≤ B) :
    ∃ r ≤ B, ∃ s : Fin r → Γ, ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (a : Γ → W →+ W),
      (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) → (∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w) →
      ∀ w, (∀ σ : Γ, σ.1 ω = ω → a σ w = w) →
        (∀ (i : ℕ) τ, a τ (∑ j, (s j).1 ω ^ i • a (s j) w) = ∑ j, (s j).1 ω ^ i • a (s j) w) ∧
          w ∈ Submodule.span ℂ (Set.range fun i : Fin r => ∑ j,
            (s j).1 ω ^ (i : ℕ) • a (s j) w) := by
  have hfin := Set.finite_of_encard_le_coe h
  have := hfin.fintype
  let e := Fintype.equivFin (Set.range fun σ : Γ => σ.1 ω)
  choose s hs using fun j => (e.symm j).2
  have hinj : Injective fun j => (s j).1 ω := fun j k hValEq40 =>
    e.symm.injective (Subtype.ext ((hs j).symm.trans (hValEq40.trans (hs k))))
  have hsurj : ∀ σ : Γ, ∃ j, (s j).1 ω = σ.1 ω :=
    fun σ => ⟨e ⟨_, σ, rfl⟩, by simpa using hs (e ⟨_, σ, rfl⟩)⟩
  refine ⟨_, ?_, s, fun W _ _ a hmul hSupp w hw => ⟨fun i τ => ?_, ?_⟩⟩
  · rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h
  · choose p hp using fun j => hsurj (τ * s j)
    have hb : Bijective p := Finite.injective_iff_bijective.1 fun j k hValEq40 =>
      hinj (τ.1.injective (show (τ * s j).1 ω = (τ * s k).1 ω by rw [← hp, ← hp, hValEq40]))
    rw [map_sum, ← hb.sum_comp fun j => (s j).1 ω ^ i • a (s j) w]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : a (s (p j)) w = a (τ * s j) w := by
      have h2 := hw ((τ * s j)⁻¹ * s (p j)) (show (τ * s j).1.symm ((s (p j)).1 ω) = ω by
        rw [hp, RingEquiv.symm_apply_apply])
      rw [← mul_inv_cancel_left (τ * s j) (s (p j)), hmul, h2]
    rw [hSupp, map_pow, hp, h1, hmul]
    rfl
  · obtain ⟨k, hk⟩ := hsurj 1
    have hV : IsUnit (Matrix.vandermonde fun j => (s j).1 ω).det :=
      (Matrix.det_vandermonde_ne_zero_iff.2 hinj).isUnit
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2
      ⟨(Matrix.vandermonde fun j => (s j).1 ω)⁻¹.mulVec (Pi.single k 1), ?_⟩
    have h1 := Matrix.mulVec_mulVec (Pi.single k 1) (Matrix.vandermonde fun j => (s j).1 ω)
      (Matrix.vandermonde fun j => (s j).1 ω)⁻¹
    rw [Matrix.mul_nonsing_inv _ hV, Matrix.one_mulVec] at h1
    generalize (Matrix.vandermonde fun j => (s j).1 ω)⁻¹.mulVec (Pi.single k 1) = c at h1
    have h2 : ∀ j, ∑ i, c i * (s j).1 ω ^ (i : ℕ) = (Pi.single k 1 : _ → ℂ) j := fun j => by
      rw [← h1]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h2]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, one_smul]
    exact hw _ hk

end Reduction24
