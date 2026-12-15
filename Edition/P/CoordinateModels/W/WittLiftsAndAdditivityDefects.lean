/- Reading edition
Relates powers of the additivity defect ideal in the integral monoid algebra to Witt
vector divisibility and constructs lifts preserving addition and integers modulo those
powers.
-/

module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
variable {A : Type} [CommRing A]

abbrev MulGroupRing (A : Type) [CommRing A] := MonoidAlgebra ℤ A
def monoElt (t : A) : MulGroupRing A := MonoidAlgebra.single t 1
def additivityDefect (s t : A) : MulGroupRing A := monoElt s + monoElt t - monoElt (s + t)
def defectIdeal (A : Type) [CommRing A] : Ideal (MulGroupRing A) := Ideal.span {x | ∃ s t, x = additivityDefect s t}
def doubleLowerThreshold (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : MulGroupRing A →ₐ[ℤ] WittVector p A :=
  MonoidAlgebra.lift ℤ (WittVector p A) A (WittVector.teichmuller p)

theorem monoElt_one : monoElt (1 : A) = 1 := rfl

theorem monoElt_mul (s t : A) : monoElt (s * t) = monoElt s * monoElt t := by
  simp [monoElt, MonoidAlgebra.single_mul_single]

theorem monoElt_pow (t : A) (k : ℕ) : monoElt (t ^ k) = monoElt t ^ k := by
  simp [monoElt, MonoidAlgebra.single_pow]

theorem monoElt_mul_splice (r s t : A) : monoElt r * additivityDefect s t = additivityDefect (r * s) (r * t) := by
  simp only [additivityDefect, mul_sub, mul_add, ← monoElt_mul]

theorem splice_mem_defectIdeal (s t : A) : additivityDefect s t ∈ defectIdeal A :=
  Ideal.subset_span ⟨s, t, rfl⟩

theorem witt_monoElt (p : ℕ) [Fact p.Prime] (t : A) :
    doubleLowerThreshold p A (monoElt t) = WittVector.teichmuller p t := by
  simp [doubleLowerThreshold, monoElt, MonoidAlgebra.lift_single]

private theorem mem_of_monoElt_mem (H : AddSubgroup (MulGroupRing A)) (h : ∀ t, monoElt t ∈ H) (χ : MulGroupRing A) : χ ∈ H :=
  MonoidAlgebra.induction_on χ h (fun _ _ => H.add_mem) fun r _ hf => H.zsmul_mem hf r

private theorem mem_closure_of_mem_ideal {χ : MulGroupRing A} (h : χ ∈ defectIdeal A) :
    χ ∈ AddSubgroup.closure {x : MulGroupRing A | ∃ s t, x = additivityDefect s t} := by
  have hb : ∀ x ∈ AddSubgroup.closure {x : MulGroupRing A | ∃ s t, x = additivityDefect s t}, ∀ r,
      monoElt r * x ∈ AddSubgroup.closure {x : MulGroupRing A | ∃ s t, x = additivityDefect s t} := fun x hx r => by
    induction hx using AddSubgroup.closure_induction with
    | mem _ h => obtain ⟨s, t, rfl⟩ := h; exact AddSubgroup.subset_closure ⟨_, _, monoElt_mul_splice r s t⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | neg _ _ h1 => rw [mul_neg]; exact neg_mem h1
  induction h using Submodule.span_induction with
  | mem x h => exact AddSubgroup.subset_closure h
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul a x _ hx =>
    exact mem_of_monoElt_mem (.comap (AddMonoidHom.mulRight x) (.closure {x | ∃ s t, x = additivityDefect s t}))
      (hb x hx) a

private def ev (A : Type) [CommRing A] : MulGroupRing A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem ev_monoElt (t : A) : ev A (monoElt t) = t := by
  simp [ev, monoElt, MonoidAlgebra.lift_single]

private def quotHom (A : Type) [CommRing A] : A →+ MulGroupRing A ⧸ defectIdeal A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (monoElt t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact splice_mem_defectIdeal s t

private theorem mem_defectIdeal_of_ev_zero {χ : MulGroupRing A} (h : ev A χ = 0) : χ ∈ defectIdeal A := by
  have e : Ideal.Quotient.mk (defectIdeal A) χ = quotHom A (ev A χ) :=
    mem_of_monoElt_mem (AddMonoidHom.eqLocus (Ideal.Quotient.mk (defectIdeal A)).toAddMonoidHom
      ((quotHom A).comp (ev A).toAddMonoidHom)) (fun t => congrArg (quotHom A) (ev_monoElt t).symm) χ
  rwa [h, map_zero, Ideal.Quotient.eq_zero_iff_mem] at e

private theorem splice_cocycle (s t b : A) : additivityDefect s t = additivityDefect s b + additivityDefect (s + b) t - additivityDefect (s + t) b := by
  simp only [additivityDefect, add_right_comm s b t]; abel

private theorem mem_closure_nonzero_sums {ι K : Type} [Field K] [Infinite K] {χ : MulGroupRing (ι → K)}
    (h : χ ∈ defectIdeal (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = additivityDefect s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (mem_closure_of_mem_ideal h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have g (u v : ι → K) (huv : ∀ i, u i + v i ≠ 0) :
      additivityDefect u v ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = additivityDefect s t} :=
    AddSubgroup.subset_closure ⟨u, v, huv, rfl⟩
  rw [splice_cocycle s t b]
  refine sub_mem (add_mem (g _ _ fun i e => (hb i).1 ?_) (g _ _ fun i e => (hb i).2 ?_))
    (g _ _ fun i e => (hb i).2 ?_) <;>
    (try simp only [Pi.add_apply] at e) <;> linear_combination e

theorem pow_mem_closure_products {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : MulGroupRing (ι → K)}
    (h : χ ∈ defectIdeal (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, additivityDefect (s j) (t j)} := by
  have h1 : (defectIdeal (ι → K)).restrictScalars ℤ ≤
      Submodule.span ℤ {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = additivityDefect s t} :=
    fun x hx => (Submodule.span_int_eq_addSubgroupClosure _).ge (mem_closure_nonzero_sums hx)
  have h2 : χ ∈ Submodule.span ℤ _ ^ (n + 1) := pow_le_pow_left' h1 (n + 1)
    (by rw [← Submodule.restrictScalars_pow n.succ_ne_zero]; exact h)
  rw [Submodule.span_pow] at h2
  refine AddSubgroup.closure_mono ?_ ((Submodule.span_int_eq_addSubgroupClosure _).le h2)
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 hx
  simp only [Set.mem_ofPred_eq] at hf
  choose s t hst hf using hf
  exact ⟨s, t, hst, Finset.prod_congr rfl fun i _ => hf i⟩

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

private theorem defectIdeal_le_sq_sup_p : defectIdeal A ≤ defectIdeal A * defectIdeal A ⊔ Ideal.span {(p : MulGroupRing A)} := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  have hp := (Fact.out : p.Prime)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (monoElt a) (monoElt b)
  obtain ⟨r', hr'⟩ := exists_add_pow_prime_eq hp (additivityDefect a b) (monoElt (a + b))
  rw [show additivityDefect a b + monoElt (a + b) = monoElt a + monoElt b from sub_add_cancel _ _] at hr'
  have e : additivityDefect (frobenius A p a) (frobenius A p b) = additivityDefect a b * additivityDefect a b * additivityDefect a b ^ (p - 2) +
      p * (additivityDefect a b * monoElt (a + b) * r' - monoElt a * monoElt b * r) := by
    rw [← sq, ← pow_add, Nat.add_sub_cancel' hp.two_le]
    show monoElt _ + monoElt _ - monoElt _ = _
    rw [frobenius_def, frobenius_def, ← add_pow_char, monoElt_pow, monoElt_pow, monoElt_pow]
    linear_combination hr' - hr
  rw [e]
  exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (splice_mem_defectIdeal a b)
    (splice_mem_defectIdeal a b)))) (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)))

private theorem defectIdeal_le_pow_sup_p (n : ℕ) : defectIdeal A ≤ defectIdeal A ^ n ⊔ Ideal.span {(p : MulGroupRing A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (defectIdeal_le_sq_sup_p p).trans (sup_le ((Ideal.mul_mono_right ih).trans ?_) le_sup_right)
    rw [Ideal.mul_sup, pow_succ']
    exact sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _

omit [CharP A p] [PerfectRing A p] in
private theorem witt_coeff_zero_eq_ev (χ : MulGroupRing A) : (doubleLowerThreshold p A χ).coeff 0 = ev A χ := by
  have : WittVector.constantCoeff.toIntAlgHom.comp (doubleLowerThreshold p A) = ev A :=
    MonoidAlgebra.algHom_ext (fun t => by
      simp [doubleLowerThreshold, ev, MonoidAlgebra.lift_single, WittVector.teichmuller_coeff_zero])
      (Subsingleton.elim _ _)
  exact AlgHom.congr_fun this χ

private theorem p_pow_dvd_of_mem_pow {n : ℕ} {χ : MulGroupRing A} (h : χ ∈ defectIdeal A ^ n) :
    (p : WittVector p A) ^ n ∣ doubleLowerThreshold p A χ := by
  have hle : (defectIdeal A).map (doubleLowerThreshold p A) ≤ Ideal.span {(p : WittVector p A)} :=
    Ideal.map_le_of_le_comap <| Ideal.span_le.2 fun _ ⟨s, t, e⟩ => by
      rw [e, SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        witt_coeff_zero_eq_ev]
      simp [additivityDefect, ev_monoElt]
  have := Ideal.pow_right_mono hle n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h :
    doubleLowerThreshold p A χ ∈ (defectIdeal A).map (doubleLowerThreshold p A) ^ n)
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this

private theorem mem_pow_of_p_pow_dvd {n : ℕ} {χ : MulGroupRing A} (h : (p : WittVector p A) ^ n ∣ doubleLowerThreshold p A χ) :
    χ ∈ defectIdeal A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hP : (p : MulGroupRing A) ∈ defectIdeal A := mem_defectIdeal_of_ev_zero (by simp)
    have h1 : χ ∈ defectIdeal A := mem_defectIdeal_of_ev_zero <| by
      rw [← witt_coeff_zero_eq_ev p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, _, hb, rfl⟩ := Submodule.mem_sup.1 (defectIdeal_le_pow_sup_p p (n + 1) h1)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    refine add_mem ha ?_
    rw [pow_succ]
    refine Ideal.mul_mem_mul (ih ?_) hP
    rw [map_add] at h
    obtain ⟨c, hc⟩ := (dvd_add_right (p_pow_dvd_of_mem_pow p ha)).1 h
    rw [map_mul, map_natCast, pow_succ] at hc
    exact ⟨c, sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ (by linear_combination hc))⟩

variable {p}

private theorem teichmuller_neg_one (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp
  have h1 : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub,
      map_neg WittVector.constantCoeff, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  ext k
  have h2 := dvd_sub_pow_of_dvd_sub h1 k
  rw [← map_pow, hodd.pow.neg_one_pow, hodd.pow.neg_one_pow, ← Ideal.mem_span_singleton,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h2
  exact h2 k k.lt_succ_self

def wittLift (n : ℕ) (h : ℤ) (ξ : WittVector p A) : MulGroupRing A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) •
    (monoElt (ξ.coeff j ^ p ^ (n - 1 - j)) - monoElt (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh

private theorem wittLift_sub_frobenius_dvd (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    doubleLowerThreshold p A (wittLift n h ξ) -
      (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  have h3 : (p : WittVector p A) ^ n ∣ ∑ j : Fin n, WittVector.teichmuller p
      (ξ.coeff j ^ p ^ (n - 1 - j)) * (p : WittVector p A) ^ (j : ℕ) -
      (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
    rcases n with _ | m
    · simp
    rw [← dvd_neg, neg_sub, Nat.add_sub_cancel]
    convert WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff (p := p) (R := A)
      ((WittVector.frobenius ^ m : WittVector p A →+* WittVector p A) ξ) m using 2
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [RingHom.coe_pow, WittVector.iterate_frobenius_coeff, ← iterateFrobeniusEquiv_symm,
      RingEquiv.eq_symm_apply, iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)]
  have hneg (x : A) : WittVector.teichmuller p (-x) = -WittVector.teichmuller p x := by
    rw [neg_eq_neg_one_mul, map_mul, teichmuller_neg_one hp, neg_one_mul]
  have h2 : (p : WittVector p A) ^ n ∣ 2 * h - 1 := by
    simpa using map_dvd (Int.castRingHom (WittVector p A)) hh.symm.dvd
  have h1 : doubleLowerThreshold p A (wittLift n h ξ) = 2 * h * ∑ j : Fin n, WittVector.teichmuller p
      (ξ.coeff j ^ p ^ (n - 1 - j)) * (p : WittVector p A) ^ (j : ℕ) := by
    simp only [wittLift, map_sum, zsmul_eq_mul, map_sub, map_mul, map_intCast, witt_monoElt, hneg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [h1, show ∀ S x : WittVector p A, 2 * (h : WittVector p A) * S - x = (2 * h - 1) * S + (S - x)
    from fun _ _ => by ring]
  exact (h2.mul_right _).add h3

theorem wittLift_add_mem_pow (ξ ε : WittVector p A) :
    wittLift n h (ξ + ε) - (wittLift n h ξ + wittLift n h ε) ∈ defectIdeal A ^ n := by
  refine mem_pow_of_p_pow_dvd p ?_
  have := (wittLift_sub_frobenius_dvd hp hh (ξ + ε)).sub
    ((wittLift_sub_frobenius_dvd hp hh ξ).add (wittLift_sub_frobenius_dvd hp hh ε))
  rw [map_add] at this
  convert this using 1
  simp only [map_sub, map_add]
  ring

theorem wittLift_intCast_mem_pow (z : ℤ) : wittLift n h (z : WittVector p A) - z • monoElt 1 ∈ defectIdeal A ^ n := by
  refine mem_pow_of_p_pow_dvd p ?_
  rw [map_sub, map_zsmul, witt_monoElt, map_one, zsmul_one]
  simpa using wittLift_sub_frobenius_dvd hp hh (z : WittVector p A)

end AuxiliaryTheory.CoordinateModels
