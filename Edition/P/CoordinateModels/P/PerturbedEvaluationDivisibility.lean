/- Reading edition
Shows that renaming commutes with Witt evaluation and that, for polynomials meeting the
auxiliary vanishing predicate, evaluations at suitably perturbed sector points and their
derivatives are divisible by explicit powers of X.
-/

module
public import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
public import Q.AdditionalResults.P.PoleOrderFiltrationEstimate

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.SectorVanishing
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

omit [Fact p.Prime] [CharP K p] in
theorem ev_rename_fst {d : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : CoordinateFamily p (Fin d) S)
    (Q : CoordPolynomial K (fun _ : Fin d => m + 1)) :
    WittAuxiliary.ev K z (rename (fun v : CoordIndex (fun _ : Fin d => m + 1) => v.1) Q) = ev K _ z Q := by
  rw [WittAuxiliary.ev, aeval_rename]
  rfl

theorem exists_rename_eq_of_supported {d : ℕ} {P : MvPolynomial (WittAuxiliary.V d) K} (hP : P ∈ supported K {v :
    WittAuxiliary.V d | v.2 ≤ m}) :
    ∃ Q : CoordPolynomial K (fun _ : Fin d => m + 1), rename (fun v : CoordIndex (fun _ : Fin d => m + 1) => v.1) Q = P := by
  refine exists_rename_eq_of_vars_subset_range P _ Subtype.val_injective fun v hVMem => ?_
  have hvm : v.2 ≤ m := mem_supported.1 hP hVMem
  exact ⟨⟨v, Nat.lt_succ_of_le hvm⟩, rfl⟩

variable {k : Type} [Field k] [Algebra K k] {β : Type} {B' : β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T : ℕ}

theorem X_pow_dvd_ev_perturbed {P : MvPolynomial (WittAuxiliary.V 2) K} (hP : WittAuxiliary.AuxVar B' m μ₁ μ₂ T P) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) {ε : Fin 2 → WittVector p k[X]}
    (hε : ∀ i j, Polynomial.X ^ ((e + m + 1) * p ^ j) ∣ (ε i).coeff j) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e)) ∣ WittAuxiliary.ev K (WittAuxiliary.act2 (B' b) ![u ^ e * u', l] + ε) P := by
  by_cases hM : μ₂ + 2 * T * e ≤ μ₁ * e
  swap
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]; exact one_dvd _
  obtain ⟨Φ, hΦ, hPhiCoeff, hunit, hdvd⟩ := WittAuxiliary.exists_local_filtration_at (0 : k)
  simp only [map_zero, sub_zero] at hΦ hdvd
  apply hdvd
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap K (RatFunc k)).injective p
  have hk : ∀ x : K, algebraMap K (RatFunc k) x ∈ Φ.F 0 := fun x => by
    rw [IsScalarTower.algebraMap_apply K k[X] (RatFunc k)]; exact hPhiCoeff _
  set φ : k[X] →ₐ[K] RatFunc k := IsScalarTower.toAlgHom K k[X] (RatFunc k) with hφ
  set W : WittVector p k[X] →+* WittVector p (RatFunc k) := WittVector.map (φ : k[X] →+* RatFunc k) with hW
  have hCoeffEq : ∀ a j, (W a).coeff j = algebraMap k[X] (RatFunc k) (a.coeff j) := fun a j => rfl
  have hFiltrationZero : ∀ a, WittAuxiliary.HasWittDegreeBound Φ 0 m (W a) := fun a j _ => by rw [hCoeffEq, zero_mul]; exact hPhiCoeff _
  have hsum : ∑ i, (![e, 0] : Fin 2 → ℕ) i = e := by simp
  have hActionEq : (fun i => W ((WittAuxiliary.act2 (B' b) ![u ^ e * u', l] + ε) i)) = WittAuxiliary.act2 (B' b)
      (fun i => W u ^ (![e, 0] : Fin 2 → ℕ) i * ![W u', W l] i + WittAuxiliary.act2 B (fun i => W (ε i)) i) := by
    rw [WittAuxiliary.arithmeticAction_add_apply, WittAuxiliary.arithmeticAction_comp_apply, hB, WittAuxiliary.arithmeticAction_one_apply]
    funext i
    rw [Pi.add_apply, map_add, hW, WittAuxiliary.map_arithmeticAction]
    congr 2
    funext i
    fin_cases i <;> simp
  have key := WittAuxiliary.PoleOrderEstimate.change_support_weight_bound (Z := W u) (S := ![W u', W l]) (η :=
      WittAuxiliary.act2 B fun i => W (ε i)) hΦ hk hP b
    (e := ![e, 0]) (i0 := 0) he (E := e + m + 1) (fun i => by fin_cases i <;> simp) (hFiltrationZero u) (by rw [hCoeffEq, hu])
    (fun i => by fin_cases i <;> exact hFiltrationZero _)
    (fun i => by
      fin_cases i
      · exact hunit _ hu'
      · exact hunit _ hl)
    (fun i => WittAuxiliary.HasWittDegreeBound.act2 hk B (fun i j _ => ?_) i) (by rwa [hsum])
  · rw [hsum, ← hActionEq] at key
    have := WittAuxiliary.ev_map_eq φ (WittAuxiliary.act2 (B' b) ![u ^ e * u', l] + ε) P
    rw [← this] at key
    exact key
  · obtain ⟨c, hc⟩ := hε i j
    rw [hCoeffEq, hc, map_mul, map_pow]
    have h := Φ.mul (Φ.pow hΦ.mem ((e + m + 1) * p ^ j)) (hPhiCoeff c)
    convert h using 2
    push_cast; ring

def wt (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : WittMultiIndex dep) : ℕ := Finsupp.weight (fun v : CoordIndex dep => p ^ v.1.2) I

theorem X_pow_dvd_ev_deriv [Infinite k] {Q : CoordPolynomial K (fun _ : Fin 2 => m + 1)}
    (hP : WittAuxiliary.AuxVar B' m μ₁ μ₂ T (rename (fun v : CoordIndex (fun _ : Fin 2 => m + 1) => v.1) Q)) (b : β)
    {B : Matrix (Fin 2) (Fin 2) (WittVector p K)} (hB : B' b * B = 1) {e : ℕ} (he : ¬ p ∣ e)
    {u u' l : WittVector p k[X]} (hu : u.coeff 0 = Polynomial.X) (hu' : (u'.coeff 0).eval 0 ≠ 0)
    (hl : (l.coeff 0).eval 0 ≠ 0) (I : WittMultiIndex (fun _ : Fin 2 => m + 1)) :
    Polynomial.X ^ (μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I) ∣
      ev K _ (WittAuxiliary.act2 (B' b) ![u ^ e * u', l]) (D p K I Q) := by
  set x : CoordinateFamily p (Fin 2) k[X] := WittAuxiliary.act2 (B' b) ![u ^ e * u', l] with hx
  set w : CoordIndex (fun _ : Fin 2 => m + 1) → ℕ := fun v => (e + m + 1) * p ^ v.1.2 with hw
  have hwt : Finsupp.weight w I = (e + m + 1) * wt p I := by
    simp [hw, wt, Finsupp.weight_apply, Finsupp.mul_sum, mul_left_comm]
  rw [← hwt]
  have hG : ev K _ x (D p K I Q) =
      (MvPolynomial.map (ev K (fun _ : Fin 2 => m + 1) x).toRingHom (wittAdditionPullback p _ K Q)).coeff I := by
    rw [coeff_map, diff_eq_coeff_addition_pullback]; rfl
  rw [hG]
  refine WittAuxiliary.coeff_dvd_of_weighted_eval_dvd w Polynomial.X_ne_zero _ _ (fun ξ => ?_) I
  set ε : CoordinateFamily p (Fin 2) k[X] := fun i => WittVector.mk p fun j =>
    if h : j < m + 1 then Polynomial.X ^ ((e + m + 1) * p ^ j) * Polynomial.C (ξ ⟨(i, j), h⟩) else 0 with hε
  have hCoeffMonomial : ∀ v : CoordIndex (fun _ : Fin 2 => m + 1),
      (ε v.1.1).coeff v.1.2 = Polynomial.X ^ w v * Polynomial.C (ξ v) := fun v => by
    rw [hε, WittVector.coeff_mk, dite_eq_left v.2]
    rfl
  have hdvd := X_pow_dvd_ev_perturbed hP b hB he hu hu' hl (ε := ε) fun i j => by
    rw [hε, WittVector.coeff_mk]
    split_ifs
    · exact dvd_mul_right _ _
    · exact dvd_zero _
  rw [ev_rename_fst, ev_add_taylor x ε Q (subset_refl _)] at hdvd
  rw [eval_map, eval₂_eq]
  convert hdvd using 2 with J _
  congr 1
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl fun v _ => by rw [hCoeffMonomial]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.SectorVanishing
