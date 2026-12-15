/- Reading edition
Recursively constructs polynomials for successive Witt coordinates of an implicit relation
and derives their evaluation identities and filtration bounds from Taylor and Witt
coefficient estimates.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar
open MvPolynomial WittAuxiliary

namespace ImplicitExpansionOfFiltrationInputs

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem totalDegree_pderiv_le14 {σ R : Type} [CommRing R] [DecidableEq σ] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem pow_mem_space (Φ : filtrationScore K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) : x ^ n ∈ Φ.F (a * n) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul ih hx

theorem witt_eval_mem_space {σ : Type} [Fintype σ] (Φ : filtrationScore K R s H) {x : σ → R} (hx : ∀ i, x i ∈ Φ.F 1)
    (Q : MvPolynomial σ (WittVector p K)) : evalConstantCoeff2 p K x Q ∈ Φ.F Q.totalDegree := by
  classical
  rw [evalConstantCoeff2, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : ((algebraMap K R).comp WittVector.constantCoeff) (Q.coeff d) ∈ Φ.F 0 := by
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have hProdMem : ∀ t : Finset σ, ∏ i ∈ t, x i ^ d i ∈ Φ.F (∑ i ∈ t, d i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact Φ.mul (by simpa using pow_mem_space Φ (hx j) (d j)) ih
  have hd' : ∑ i, d i ≤ Q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  exact Φ.mono hd' (by simpa using Φ.mul hc (hProdMem Finset.univ))

theorem eval_witt_coeff_zero {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (z : σ → WittVector p A)
    (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i)) (Q : MvPolynomial σ (WittVector p K)) :
    (evalWittPolynomial2 p K z Q).coeff 0 = f (evalConstantCoeff2 p K w Q) := by
  change WittVector.constantCoeff (evalWittPolynomial2 p K z Q) = f.toRingHom (evalConstantCoeff2 p K w Q)
  rw [evalWittPolynomial2, eval₂_comp_left, evalConstantCoeff2, eval₂_comp_left]
  congr 1
  · ext c
    simp [constantLift, WittVector.map_coeff]
  · funext i; simp [hz]

theorem map_aeval_compat {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →+* B)
    (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (evalWittPolynomial2 p K z Q) = evalWittPolynomial2 p K (fun i => WittVector.map φ (z i)) Q := by
  rw [evalWittPolynomial2, eval₂_comp_left, evalWittPolynomial2]
  congr 1
  ext c n
  simp [constantLift, WittVector.map_coeff, hφ]


section Construction
variable (p) (m : ℕ)

def wittCons {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def truncSeq {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def tailVariable (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : ChartPolynomial R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : filtrationScore K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def liftedCoords (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → ChartPolynomial R s m) :
    Option (Fin s) → WittVector p (ChartPolynomial R s m) :=
  fun o => o.elim (wittCons p (C y) (truncSeq n v)) fun i => wittCons p (C (ξ i)) (truncSeq n (tailVariable m R i))

def partialDerivValue (E : ImplicitChartRelation p K Φ g y ξ) (o : Option (Fin s)) : R :=
  evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def rootCoeffStep (E : ImplicitChartRelation p K Φ g y ξ) (n : ℕ) (v : ℕ → ChartPolynomial R s m) : ChartPolynomial R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (partialDerivValue p E (some i) ^ p ^ (n + 1)) * tailVariable m R i n +
    (evalWittPolynomial2 p K (liftedCoords p m y ξ n v) E.P).coeff (n + 1))

def rootCoeffApprox (E : ImplicitChartRelation p K Φ g y ξ) : ℕ → ℕ → ChartPolynomial R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then rootCoeffStep p m E n (rootCoeffApprox E n) else rootCoeffApprox E n k

def rootCoeff (E : ImplicitChartRelation p K Φ g y ξ) (k : ℕ) : ChartPolynomial R s m := rootCoeffApprox p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem coeff_cons_zero {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : (wittCons p x₀ v).coeff 0 = x₀ := rfl

omit [Fact p.Prime] in
theorem coeff_cons_succ {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (wittCons p x₀ v).coeff (k + 1) = v k := rfl

theorem truncSeq_idem {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : truncSeq n (truncSeq n v) = truncSeq n v := by
  funext k; simp only [truncSeq]; split_ifs <;> rfl

theorem truncate_eval_eq (E : ImplicitChartRelation p K Φ g y ξ) (n : ℕ) (v : ℕ → ChartPolynomial R s m) :
    rootCoeffStep p m E n (truncSeq n v) = rootCoeffStep p m E n v := by
  have e : liftedCoords p m y ξ n (truncSeq n v) = liftedCoords p m y ξ n v := by
    funext o; simp only [liftedCoords, truncSeq_idem]
  simp only [rootCoeffStep, e]

theorem stage_eq_iterated_value (E : ImplicitChartRelation p K Φ g y ξ) (n : ℕ) : rootCoeffApprox p m E n = truncSeq n (rootCoeff p m E) := by
  induction n with
  | zero => funext k; simp [rootCoeffApprox, truncSeq]
  | succ n ih =>
    funext k
    by_cases hk : k = n
    · subst hk; simp [rootCoeffApprox, truncSeq, rootCoeff]
    · have e : rootCoeffApprox p m E (n + 1) k = rootCoeffApprox p m E n k := by simp [rootCoeffApprox, hk]
      rw [e, ih]; simp only [truncSeq]
      by_cases h : k < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem root_coeff_recursion (E : ImplicitChartRelation p K Φ g y ξ) (n : ℕ) : rootCoeff p m E n = rootCoeffStep p m E n (rootCoeff p m E) := by
  have e : rootCoeff p m E n = rootCoeffStep p m E n (rootCoeffApprox p m E n) := by simp [rootCoeff, rootCoeffApprox]
  rw [e, stage_eq_iterated_value, truncate_eval_eq]

theorem witt_component_eval_eq [CharP K p] (hTop : WittSuccessorCoeffFormula p) (E : ImplicitChartRelation p K Φ g y ξ) {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m, (evalWittPolynomial2 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (rootCoeff p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros; exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set φ : ChartPolynomial R s m →+* A := eval₂Hom f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) with hφ
  have hPhiC : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have hPhiAlg : ∀ c, φ (algebraMap K (ChartPolynomial R s m) c) = algebraMap K A c := fun c => by
    rw [MvPolynomial.algebraMap_apply, hPhiC]; exact f.commutes c
  have hPhiSuccCoeff : ∀ i n, n < m → φ (tailVariable m R i n) = (x i).coeff (n + 1) := by
    intro i n h; simp [tailVariable, h, φ]
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih' k hk
    have hEvalO : ∀ o, EquivariantBasisChanges.translateWitt k ((fun o : Option (Fin s) => o.elim Y x) o) =
        WittVector.map φ (liftedCoords p m y ξ k (rootCoeff p m E) o) := by
      intro o
      ext j
      rcases o with _ | i <;> rcases j with _ | j
      · simp [EquivariantBasisChanges.translateWitt, WittVector.map_coeff, liftedCoords, coeff_cons_zero, hY, hPhiC]
      · simp only [EquivariantBasisChanges.translateWitt, WittVector.coeff_mk, WittVector.map_coeff, liftedCoords, Option.elim, coeff_cons_succ, truncSeq]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih' j h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [EquivariantBasisChanges.translateWitt, WittVector.map_coeff, liftedCoords, coeff_cons_zero, hx, hPhiC]
      · simp only [EquivariantBasisChanges.translateWitt, WittVector.coeff_mk, WittVector.map_coeff, liftedCoords, Option.elim, coeff_cons_succ, truncSeq]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, hPhiSuccCoeff i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := hTop (WittVector p K) A (Option (Fin s)) (constantLift p K A) (fun o => o.elim Y x) E.P k
    change (evalWittPolynomial2 p K _ E.P).coeff (k + 1) = ∑ o, (evalWittPolynomial2 p K _ (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * _ +
      (evalWittPolynomial2 p K (fun o => EquivariantBasisChanges.translateWitt k _) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext hEvalO, ← map_aeval_compat φ hPhiAlg, WittVector.map_coeff, Fintype.sum_option] at hT
    have hCoeffZero : ∀ o, (evalWittPolynomial2 p K (fun o : Option (Fin s) => o.elim Y x) (pderiv o E.P)).coeff 0 = f (partialDerivValue p E o) :=
      fun o => eval_witt_coeff_zero f _ _ (by rintro (_ | i) <;> simp [hY, hx]) _
    simp only [hCoeffZero, Option.elim_none, Option.elim_some] at hT
    have hu : f E.u * f (partialDerivValue p E none) = 1 := by rw [← map_mul, partialDerivValue, E.hu, map_one]
    change Y.coeff (k + 1) = φ (rootCoeff p m E k)
    rw [root_coeff_recursion, rootCoeffStep, map_mul, map_neg, hPhiC, map_add, map_sum]
    simp only [map_mul, hPhiC, map_pow, hPhiSuccCoeff _ _ (show k < m by omega)]
    have hq : f E.u ^ p ^ (k + 1) * f (partialDerivValue p E none) ^ p ^ (k + 1) = 1 := by rw [← mul_pow, hu, one_pow]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hq

end Construction

section Ball
variable {S : Type} [CommRing S] {Φ : Filtration2 S}

omit [Fact p.Prime] in
theorem sloped_bound_mono_intercept (hΦ : Monotone Φ.F) {α m : ℕ} {γ γ' : ℤ} (h : γ ≤ γ') {a : WittVector p S}
    (ha : WittCoeffFiltrationBound2 p Φ α γ m a) : WittCoeffFiltrationBound2 p Φ α γ' m a := fun j hj =>
  hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem teichmuller_add_tail (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + wittCons p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [coeff_cons_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (by omega), coeff_cons_succ, zero_add]
  · rintro (_ | n)
    · right; rfl
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)

variable [CharP S p]

theorem sloped_bound_mul (hW : SlopedWittFiltrationProperties p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ δ : ℤ} {a b : WittVector p S}
    (ha : WittCoeffFiltrationBound2 p Φ α γ m a) (hb : WittCoeffFiltrationBound2 p Φ α δ m b) : WittCoeffFiltrationBound2 p Φ α (γ + δ) m (a * b) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (B.mul ((hB _ _).2 ha) ((hB _ _).2 hb))

theorem sloped_bound_sum (hW : SlopedWittFiltrationProperties p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ : ℤ} {ι : Type} (t : Finset ι)
    {a : ι → WittVector p S} (ha : ∀ i ∈ t, WittCoeffFiltrationBound2 p Φ α γ m (a i)) : WittCoeffFiltrationBound2 p Φ α γ m (∑ i ∈ t, a i) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (AddSubgroup.sum_mem _ fun i hi => (hB _ _).2 (ha i hi))

theorem witt_sum_coeff_mem (hW : SlopedWittFiltrationProperties p) (hΦ : Monotone Φ.F) {α m : ℕ} {ι : Type} (t : Finset ι)
    (a : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (ha : ∀ i ∈ t, WittCoeffFiltrationBound2 p Φ α γ m (a i)) (hc : ∀ i ∈ t, (a i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, a i).coeff j ∈ Φ.F τ := by
  have h1 := hΦ hτ ((hW S Φ α m hΦ).2.2 γ ι t a ha j hj1 hjm)
  have h2 : ∑ i ∈ t, (a i).coeff j ∈ Φ.F τ := AddSubgroup.sum_mem _ hc
  simpa using add_mem h1 h2

theorem weight_eval_subst (hW : SlopedWittFiltrationProperties p) (hT : FilteredTaylorEstimate) (hΦ : Monotone Φ.F) {α m : ℕ}
    {Λ σ : Type} [CommRing Λ] [Fintype σ] [DecidableEq σ] (c : Λ →+* WittVector p S)
    (hc : ∀ x, WittCoeffFiltrationBound2 p Φ α 0 m (c x)) {κ δ g : ℕ} {a h : σ → WittVector p S}
    (ha : ∀ i, WittCoeffFiltrationBound2 p Φ α κ m (a i)) (hh : ∀ i, WittCoeffFiltrationBound2 p Φ α (-(δ : ℤ)) m (h i))
    (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    WittCoeffFiltrationBound2 p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      WittCoeffFiltrationBound2 p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  obtain ⟨B, hBMem, hB⟩ := (hW S Φ α m hΦ).1
  have := hT Λ (WittVector p S) σ c B κ δ g a h P hBMem (fun x => (hB _ _).2 (hc x))
    (fun i => ⟨(hB _ _).2 (ha i), (hB _ _).2 (hh i)⟩) hP
  exact ⟨(hB _ _).1 this.1, (hB _ _).1 this.2⟩

end Ball

section FiltrationLemmas
variable {m g : ℕ} {Φ : filtrationScore K R s H} {y : R} {ξ : Fin s → R}

theorem frobenius_step_mem [CharP (ChartPolynomial R s m) p] (hW : SlopedWittFiltrationProperties p) (hTaylor : FilteredTaylorEstimate)
    (E : ImplicitChartRelation p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : Filtration2 (ChartPolynomial R s m)} (hΨ : Monotone Ψ.F)
    (hMapF2 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hChartVar : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - chartRowPenalty g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, rootCoeff p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (evalWittPolynomial2 p K (liftedCoords p m y ξ j (rootCoeff p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := liftedCoords p m y ξ j (rootCoeff p m E) with hzDef
  set a : Option (Fin s) → WittVector p (ChartPolynomial R s m) := fun o => WittVector.teichmuller p ((z o).coeff 0)
    with hTeich2
  set h : Option (Fin s) → WittVector p (ChartPolynomial R s m) := fun o => wittCons p 0 (fun k => (z o).coeff (k + 1))
    with hDef2
  have hz : z = a + h := funext fun o => (teichmuller_add_tail (z o)).symm
  have hzCoeffZero : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1) with hTauDef2
  have hle : ∀ X : ℤ, X ≤ α * (j + 1) - 5 * g → X * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun X hX => mul_le_mul_of_nonneg_right hX hq
  have hj1 : 1 ≤ j + 1 := by omega
  have hjm : j + 1 ≤ m := by omega
  have hc : ∀ α' x, WittCoeffFiltrationBound2 p Ψ α' 0 m (constantLift p K (ChartPolynomial R s m) x) := by
    intro α' x k _
    rw [constantLift, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    refine hΨ (by positivity) (hMapF2 0 _ ?_)
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have ha : ∀ α' o, WittCoeffFiltrationBound2 p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    intro α' o k _
    rcases k with _ | k
    · simp only [hTeich2, WittVector.teichmuller_coeff_zero, hzCoeffZero]
      have : o.elim y ξ ∈ Φ.F 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using hMapF2 1 _ this
    · rw [hTeich2, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hh : ∀ o, WittCoeffFiltrationBound2 p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    intro o k hk
    rcases k with _ | k
    · exact zero_mem _
    rw [hDef2, coeff_cons_succ]
    rcases o with _ | i
    · change truncSeq j (rootCoeff p m E) k ∈ _
      simp only [truncSeq]
      split_ifs with hkj
      · exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · exact zero_mem _
    · change truncSeq j (tailVariable m R i) k ∈ _
      simp only [truncSeq]
      split_ifs with hkj
      · have hX := hChartVar (i, ⟨k, by omega⟩)
        rw [show tailVariable m R i k = X (i, ⟨k, by omega⟩) by simp [tailVariable, show k < m by omega]]
        refine hΨ ?_ hX
        have : (3 * g : ℤ) ≤ chartRowPenalty g E.i₀ i := by
          unfold chartRowPenalty; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact zero_mem _
  have hCoeffSucc : ∀ o, (h o).coeff (j + 1) = 0 := by
    intro o
    rw [hDef2, coeff_cons_succ]
    rcases o with _ | i
    · change truncSeq j (rootCoeff p m E) j = 0; simp [truncSeq]
    · change truncSeq j (tailVariable m R i) j = 0; simp [truncSeq]
  have hDegLe : E.P.totalDegree ≤ g := E.deg.le
  have hPderivDegLe : ∀ o, (pderiv o E.P).totalDegree ≤ g := fun o => (totalDegree_pderiv_le14 o E.P).trans hDegLe
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      HasWittDegreeBound Ψ (g : ℤ) m (evalWittPolynomial2 p K a Q) := by
    intro Q hQ k hk
    have := (weight_eval_subst hW hTaylor hΨ (α := 0) (constantLift p K (ChartPolynomial R s m)) (hc 0) (κ := 1) (δ := 0)
      (h := 0) (ha 0) (fun _ k _ => by simp) Q hQ).1 k hk
    simpa [evalWittPolynomial2] using this
  have hball := (hW (ChartPolynomial R s m) Ψ α m hΨ).2.1
  have hEvalCoeff : (evalWittPolynomial2 p K a E.P).coeff 0 = 0 := by
    rw [eval_witt_coeff_zero (IsScalarTower.toAlgHom K R (ChartPolynomial R s m)) a (fun o => o.elim y ξ)
      (fun o => by simp [hTeich2, hzCoeffZero, MvPolynomial.algebraMap_eq]) E.P, E.zero, map_zero]
  have hPa : WittCoeffFiltrationBound2 p Ψ α ((g : ℤ) - α) m (evalWittPolynomial2 p K a E.P) := (hball _ _ (hI _ hDegLe)).2 hEvalCoeff
  set b : Option (Fin s) → WittVector p (ChartPolynomial R s m) := fun o => evalWittPolynomial2 p K a (pderiv o E.P) with hbDef
  set tb : Option (Fin s) → WittVector p (ChartPolynomial R s m) := fun o => WittVector.teichmuller p ((b o).coeff 0)
    with hEvalEq19
  set vb : Option (Fin s) → WittVector p (ChartPolynomial R s m) := fun o => wittCons p 0 (fun k => (b o).coeff (k + 1))
    with hStepEq7
  have htbProp : ∀ o, WittCoeffFiltrationBound2 p Ψ α (g : ℤ) m (tb o) := by
    intro o
    refine (hball _ _ fun k hk => ?_).1
    rcases k with _ | k
    · simpa [hEvalEq19] using hI _ (hPderivDegLe o) 0 (Nat.zero_le _)
    · rw [hEvalEq19, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hvb : ∀ o, WittCoeffFiltrationBound2 p Ψ α ((g : ℤ) - α) m (vb o) := by
    intro o
    refine (hball _ _ (fun k hk => ?_)).2 rfl
    rcases k with _ | k
    · exact zero_mem _
    · rw [hStepEq7, coeff_cons_succ]; exact hI _ (hPderivDegLe o) (k + 1) hk
  have hR := (weight_eval_subst hW hTaylor hΨ (α := α) (constantLift p K (ChartPolynomial R s m)) (hc α) (κ := 1) (δ := 3 * g)
    (ha α) hh E.P hDegLe).2
  have hsplit : evalWittPolynomial2 p K z E.P = evalWittPolynomial2 p K a E.P + ∑ o, tb o * h o + ∑ o, vb o * h o +
      (eval₂ (constantLift p K (ChartPolynomial R s m)) (a + h) E.P - eval₂ (constantLift p K (ChartPolynomial R s m)) a E.P -
        ∑ o, eval₂ (constantLift p K (ChartPolynomial R s m)) a (pderiv o E.P) * h o) := by
    have e : ∀ o, eval₂ (constantLift p K (ChartPolynomial R s m)) a (pderiv o E.P) * h o = tb o * h o + vb o * h o := by
      intro o; rw [← add_mul]; exact congrArg (· * h o) (teichmuller_add_tail (b o)).symm
    rw [Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, hz]
    simp only [evalWittPolynomial2]
    abel
  rw [hsplit]
  have hPaBound : WittCoeffFiltrationBound2 p Ψ α (g : ℤ) m (evalWittPolynomial2 p K a E.P) := sloped_bound_mono_intercept hΨ (by linarith) hPa
  have hTbBound : WittCoeffFiltrationBound2 p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    sloped_bound_sum hW hΨ _ fun o _ => sloped_bound_mul hW hΨ (htbProp o) (hh o)
  have hVbBound : WittCoeffFiltrationBound2 p Ψ α (((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    sloped_bound_sum hW hΨ _ fun o _ => sloped_bound_mul hW hΨ (hvb o) (hh o)
  have c1 : (evalWittPolynomial2 p K a E.P).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine witt_sum_coeff_mem hW hΨ _ _ (γ := (g : ℤ) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => sloped_bound_mul hW hΨ (htbProp o) (hh o)) (fun o _ => ?_) (hle _ (by push_cast; linarith))
    rw [hEvalEq19, teichmuller_mul_coeff2, hCoeffSucc, mul_zero]; exact zero_mem _
  have hSumCoeffMem : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    witt_sum_coeff_mem hW hΨ _ _ (γ := ((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => sloped_bound_mul hW hΨ (hvb o) (hh o))
      (fun o _ => hΨ (hle _ (by push_cast; linarith)) (sloped_bound_mul hW hΨ (hvb o) (hh o) (j + 1) hjm))
      (hle _ (by push_cast; linarith))
  have hRBound := hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm)
  have hRBoundG := sloped_bound_mono_intercept hΨ (γ' := (g : ℤ)) (by push_cast; linarith) hR
  have := witt_sum_coeff_mem hW hΨ (Finset.univ : Finset (Fin 4)) ![evalWittPolynomial2 p K a E.P, ∑ o, tb o * h o,
      ∑ o, vb o * h o, eval₂ (constantLift p K (ChartPolynomial R s m)) (a + h) E.P - eval₂ (constantLift p K (ChartPolynomial R s m)) a E.P -
        ∑ o, eval₂ (constantLift p K (ChartPolynomial R s m)) a (pderiv o E.P) * h o] (γ := (g : ℤ)) hj1 hjm
    (by intro i _; fin_cases i
        · exact hPaBound
        · exact sloped_bound_mono_intercept hΨ (by push_cast; linarith) hTbBound
        · exact sloped_bound_mono_intercept hΨ (by push_cast; linarith) hVbBound
        · exact hRBoundG)
    (by intro i _; fin_cases i
        · exact c1
        · exact c2
        · exact hSumCoeffMem
        · exact hRBound)
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

theorem weight_extension_bound [CharP (ChartPolynomial R s m) p] (hW : SlopedWittFiltrationProperties p) (hTaylor : FilteredTaylorEstimate)
    (E : ImplicitChartRelation p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : Filtration2 (ChartPolynomial R s m)} (hΨ : Monotone Ψ.F)
    (hMapF2 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hChartVar : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - chartRowPenalty g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * rootCoeff p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      rootCoeff p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := frobenius_step_mem hW hTaylor E hα hΨ hMapF2 hChartVar hj fun k hk => (IH k hk (by omega)).2
  have hx1 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]
  have hDerivMem : ∀ o, partialDerivValue p E o ∈ Φ.F (g - 1) := fun o =>
    Φ.mono (by have := totalDegree_pderiv_le14 o E.P; have := E.deg; omega) (witt_eval_mem_space Φ hx1 _)
  have hM : E.M ∈ Φ.F g := neg_mem (Φ.mono (by omega) (Φ.mul E.mem.2.2.1 (hDerivMem (some E.i₀))))
  have hw : -E.u' ∈ Φ.F 1 := neg_mem E.mem.2.2.2
  have hMPrimeU : E.M' * E.u = -E.u' := by
    have := E.hu; simp only [ImplicitChartRelation.M']; linear_combination (-E.u') * this
  have hMInv : E.M * E.M' = 1 := by
    have h1 := E.hu; have h2 := E.hu'; simp only [ImplicitChartRelation.M, ImplicitChartRelation.M']
    linear_combination (E.u' * evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * h1 + h2
  set q := p ^ (j + 1) with hqDef2
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set S := ∑ i, C (partialDerivValue p E (some i) ^ q) * tailVariable m R i j
  set T := (evalWittPolynomial2 p K (liftedCoords p m y ξ j (rootCoeff p m E)) E.P).coeff (j + 1)
  have key : C (E.M' ^ q) * rootCoeff p m E j = -(C ((-E.u') ^ q) * (S + T)) := by
    rw [root_coeff_recursion, rootCoeffStep, ← hMPrimeU, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow]
    have hX := hChartVar (i, ⟨j, hj⟩)
    rw [show tailVariable m R i j = X (i, ⟨j, hj⟩) by simp [tailVariable, hj]]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * partialDerivValue p E (some E.i₀) = -1 := by
        have := E.hu'; simp only [partialDerivValue]; linear_combination -this
      rw [h1]
      have hC := hMapF2 _ _ (pow_mem_space Φ (neg_mem Φ.one) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp [chartRowPenalty]
    · have hC := hMapF2 _ _ (pow_mem_space Φ (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul hw (hDerivMem (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp only [chartRowPenalty, ite_eq_right hi, hqDef2]; push_cast; ring
  have hScaledTMem : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have hC := hMapF2 _ _ (pow_mem_space Φ hw q)
    refine hΨ ?_ (Ψ.mul hC hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    rw [hqDef2]; push_cast; nlinarith
  have h1 : C (E.M' ^ q) * rootCoeff p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have := add_mem hS hScaledTMem
    rw [← mul_add] at this
    rw [key]; exact neg_mem this
  refine ⟨h1, ?_⟩
  have e : rootCoeff p m E j = C (E.M ^ q) * (C (E.M' ^ q) * rootCoeff p m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, hMInv, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (hMapF2 _ _ (pow_mem_space Φ hM q)) h1)
  rw [hqDef2]; push_cast; ring

end FiltrationLemmas

end ImplicitExpansionOfFiltrationInputs

open ImplicitExpansionOfFiltrationInputs in
theorem implicit_expansion_of_filtration (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : ImplicitExpansionOfFiltrationInputs p K := by
  intro hW hTaylor hTop exists_aux_polynomial s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => rootCoeff p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    witt_component_eval_eq hTop E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  obtain ⟨Ψ, hPsiProp, hΨ, hMapF2, hChartVar⟩ := exists_aux_polynomial s H m g α R Φ E.i₀
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (ChartPolynomial R s m) := ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    exact (hΨ _ _).1 (by rw [Subsingleton.elim (C _ * _) 0]; exact zero_mem _)
  have : CharP (ChartPolynomial R s m) p := charP_of_injective_algebraMap (algebraMap K (ChartPolynomial R s m)).injective p
  exact (hΨ _ _).1 (weight_extension_bound hW hTaylor E hα hPsiProp hMapF2 hChartVar hg j j.isLt).1

end ArithmeticCore.UniformSelection.AuxVar
