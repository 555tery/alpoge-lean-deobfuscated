/- Reading edition
Constructs higher Witt coordinates recursively from partial derivatives and proves that
evaluating these polynomials recovers the coordinates of solutions through the prescribed
truncation.
-/

import P.ExplicitBounds.F.FilteredChartWeightsAndWindows
import P.ExplicitBounds.W.WittPolynomialEvaluationLinearization

noncomputable section

namespace ArithBounds.WeightedMonomials

open MvPolynomial WittAuxiliary

theorem totalDegree_pderiv_le2 {σ R : Type} [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R]
  [Algebra K R] {s H : ℕ}

omit [CharP K p] in
theorem coeff_zero_evalWitt {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (z : σ → WittVector p A) (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i))
    (Q : MvPolynomial σ (WittVector p K)) :
    (Construction6.evalWittLift p K z Q).coeff 0 = f (Construction6.evalConstantCoeff p K w Q) := by
  change WittVector.constantCoeff (Construction6.evalWittLift p K z Q) = f.toRingHom
      (Construction6.evalConstantCoeff p K w Q)
  rw [Construction6.evalWittLift, eval₂_comp_left, Construction6.evalConstantCoeff, eval₂_comp_left]
  congr 1
  · ext c
    simp [constantLift, WittVector.map_coeff]
  · funext i
    simp [hz]

omit [CharP K p] in
private theorem map_evalWitt {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →+* B) (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (Construction6.evalWittLift p K z Q) = Construction6.evalWittLift p K
        (fun i => WittVector.map φ (z i)) Q := by
  rw [Construction6.evalWittLift, eval₂_comp_left, Construction6.evalWittLift]
  congr 1
  ext c n
  simp [constantLift, WittVector.map_coeff, hφ]

variable (p) (m : ℕ)

def wittOfHeadTail {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def truncateSeq {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def chartVariable (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : Construction6.WittChartPoly R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : Construction6.PolynomialGrowthFiltration K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def solutionWittVectors (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → Construction6.WittChartPoly R s m) :
    Option (Fin s) → WittVector p (Construction6.WittChartPoly R s m) :=
  fun o => o.elim (wittOfHeadTail p (C y) (truncateSeq n v)) fun i =>
    wittOfHeadTail p (C (ξ i)) (truncateSeq n (chartVariable m R i))

def evalPartialDeriv (E : Construction6.CoordinateExchange p K Φ g y ξ) (o : Option (Fin s)) : R :=
  Construction6.evalConstantCoeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def solutionStep (E : Construction6.CoordinateExchange p K Φ g y ξ) (n : ℕ) (v : ℕ → Construction6.WittChartPoly R s m) :
    Construction6.WittChartPoly R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (evalPartialDeriv p E (some i) ^ p ^ (n + 1)) * chartVariable m R i n +
    (Construction6.evalWittLift p K (solutionWittVectors p m y ξ n v) E.P).coeff (n + 1))

def solutionApprox (E : Construction6.CoordinateExchange p K Φ g y ξ) : ℕ → ℕ → Construction6.WittChartPoly R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then solutionStep p m E n (solutionApprox E n) else solutionApprox E n k

def solutionCoeff (E : Construction6.CoordinateExchange p K Φ g y ξ) (k : ℕ) : Construction6.WittChartPoly R s m :=
  solutionApprox p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem wittOfHeadTail_coeff_zero {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) :
    (wittOfHeadTail p x₀ v).coeff 0 = x₀ :=
  rfl

omit [Fact p.Prime] in
theorem wittOfHeadTail_coeff_succ {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (wittOfHeadTail p x₀ v).coeff (k + 1) = v k :=
  rfl

private theorem truncateSeq_idem {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) :
    truncateSeq n (truncateSeq n v) = truncateSeq n v := by
  funext k
  simp only [truncateSeq]
  split_ifs <;> rfl

omit [CharP K p] in
private theorem solutionStep_truncate (E : Construction6.CoordinateExchange p K Φ g y ξ) (n : ℕ)
    (v : ℕ → Construction6.WittChartPoly R s m) :
    solutionStep p m E n (truncateSeq n v) = solutionStep p m E n v := by
  have e : solutionWittVectors p m y ξ n (truncateSeq n v) = solutionWittVectors p m y ξ n v := by
    funext o
    simp only [solutionWittVectors, truncateSeq_idem]
  simp only [solutionStep, e]

omit [CharP K p] in
private theorem solutionApprox_eq_truncate (E : Construction6.CoordinateExchange p K Φ g y ξ) (n : ℕ) :
    solutionApprox p m E n = truncateSeq n (solutionCoeff p m E) := by
  induction n with
  | zero => funext k; simp [solutionApprox, truncateSeq]
  | succ n ih =>
    funext k
    rcases lt_trichotomy k n with h | rfl | h
    · simp [solutionApprox, ih, truncateSeq, h, h.ne, h.trans n.lt_succ_self]
    · simp [solutionApprox, truncateSeq, solutionCoeff]
    · simp [solutionApprox, ih, truncateSeq, h.ne', show ¬k < n by omega, show ¬k < n + 1 by omega]

omit [CharP K p] in
theorem solutionCoeff_eq_step (E : Construction6.CoordinateExchange p K Φ g y ξ) (n : ℕ) :
    solutionCoeff p m E n = solutionStep p m E n (solutionCoeff p m E) := by
  rw [← solutionStep_truncate, ← solutionApprox_eq_truncate]
  simp [solutionCoeff, solutionApprox]

theorem coeff_succ_eq_eval_solutionCoeff (E : Construction6.CoordinateExchange p K Φ g y ξ) {A : Type} [CommRing A]
    [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m,
      (Construction6.evalWittLift p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (solutionCoeff p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros
    exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set z : Option (Fin s) → WittVector p A := fun o => o.elim Y x
  set φ : Construction6.WittChartPoly R s m →+* A :=
    eval₂Hom f.toRingHom fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)
  have hPhiConst : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have hPhiAlgebraMap : ∀ c, φ (algebraMap K (Construction6.WittChartPoly R s m) c) = algebraMap K A c := by
    intro c
    rw [MvPolynomial.algebraMap_apply, hPhiConst]
    exact f.commutes c
  have hPhiSuccCoeff : ∀ i n, n < m → φ (chartVariable m R i n) = (x i).coeff (n + 1) := by
    intro i n h
    simp [chartVariable, h, φ]
  have hPderivConstCoeff : ∀ o, (Construction6.evalWittLift p K z (pderiv o E.P)).coeff 0 = f (evalPartialDeriv p E o) :=
    fun o => coeff_zero_evalWitt f _ _ (by rintro (_ | i) <;> simp [z, hY, hx]) _
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih (by omega) k hk
    have hWittMapEq : ∀ o, EquivariantBasisChanges.translateWitt k (z o) =
        WittVector.map φ (solutionWittVectors p m y ξ k (solutionCoeff p m E) o) := by
      rintro (_ | i) <;> ext (_ | j)
      · simp [z, EquivariantBasisChanges.translateWitt, WittVector.map_coeff, solutionWittVectors,
          wittOfHeadTail_coeff_zero, hY, hPhiConst]
      · simp only [z, EquivariantBasisChanges.translateWitt, WittVector.coeff_mk, WittVector.map_coeff, solutionWittVectors, Option.elim,
          wittOfHeadTail_coeff_succ, truncateSeq]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih (by omega) j h]
          rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [z, EquivariantBasisChanges.translateWitt, WittVector.map_coeff, solutionWittVectors,
          wittOfHeadTail_coeff_zero, hx, hPhiConst]
      · simp only [z, EquivariantBasisChanges.translateWitt, WittVector.coeff_mk, WittVector.map_coeff, solutionWittVectors, Option.elim,
          wittOfHeadTail_coeff_succ, truncateSeq]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, hPhiSuccCoeff i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := ArithBounds.witt_eval_coeff_succ_expansion p (constantLift p K A) z E.P k
    change (Construction6.evalWittLift p K z E.P).coeff (k + 1) =
      ∑ o, (Construction6.evalWittLift p K z (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * (z o).coeff (k + 1) +
        (Construction6.evalWittLift p K (fun o => EquivariantBasisChanges.translateWitt k (z o)) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext hWittMapEq, ← map_evalWitt φ hPhiAlgebraMap, WittVector.map_coeff, Fintype.sum_option] at hT
    simp only [hPderivConstCoeff, z, Option.elim_none, Option.elim_some] at hT
    have hu : (f E.u * f (evalPartialDeriv p E none)) ^ p ^ (k + 1) = 1 := by
      rw [← map_mul, evalPartialDeriv, E.invPartialY, map_one, one_pow]
    change Y.coeff (k + 1) = φ (solutionCoeff p m E k)
    rw [solutionCoeff_eq_step, solutionStep]
    simp only [map_mul, map_neg, map_add, map_sum, map_pow, hPhiConst, hPhiSuccCoeff _ _ (show k < m by omega)]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hu

end ArithBounds.WeightedMonomials
