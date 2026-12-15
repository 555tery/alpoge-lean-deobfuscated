/- Reading edition
Characterizes divisibility and congruence modulo powers of p by initial Witt coordinates,
proves adic completeness and lifts simple residue roots.
-/

module
public import P.Arithmetic.W.WittSubstitutionAndScalarRestriction

@[expose] public section

noncomputable section
namespace ArithmeticCore
namespace WittAdicLifting
open AuxiliaryTheory Polynomial

section Witt
variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]

theorem witt_coeff_mul_p_pow (y : WittVector p k) : ∀ n : ℕ,
    (∀ i < n, (y * (p : WittVector p k) ^ n).coeff i = 0) ∧
      ∀ i, (y * (p : WittVector p k) ^ n).coeff (i + n) = y.coeff i ^ p ^ n := by
  intro n
  induction n with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i => by simp⟩
  | succ n ih =>
    have e : y * (p : WittVector p k) ^ (n + 1) =
        WittVector.verschiebung (WittVector.frobenius (y * (p : WittVector p k) ^ n)) := by
      rw [WittVector.verschiebung_frobenius, pow_succ, mul_assoc]
    rw [e]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · cases i with
      | zero => exact WittVector.verschiebung_coeff_zero _
      | succ j =>
        rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, ih.1 j (by omega),
          zero_pow hp.out.ne_zero]
    · rw [show i + (n + 1) = (i + n) + 1 by omega, WittVector.verschiebung_coeff_succ,
        WittVector.coeff_frobenius_charP, ih.2 i, ← pow_mul, ← pow_succ]

variable [PerfectRing k p]

theorem p_pow_dvd_iff_coeff_zero2 (n : ℕ) (x : WittVector p k) :
    (p : WittVector p k) ^ n ∣ x ↔ ∀ i < n, x.coeff i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [mul_comm]
    exact (witt_coeff_mul_p_pow p y n).1 i hi
  · intro h
    by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
    by_cases hmn : n ≤ m
    · exact (pow_dvd_pow _ hmn).mul_right _
    · exfalso
      have h1 := h m (by omega)
      have h2 := (witt_coeff_mul_p_pow p b m).2 0
      rw [zero_add, mul_comm] at h2
      rw [h2] at h1
      exact hb (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp h1)

omit [PerfectRing k p] in
theorem truncate_eq_iff_coeff_eq3 (n : ℕ) (x y : WittVector p k) :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  constructor
  · intro h i hi
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨i, hi⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]

omit [PerfectRing k p] in
theorem sub_coeff_zero_iff_coeff_eq (n : ℕ) (x y : WittVector p k) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  have h0 : ∀ i < n, (x - y).coeff i = 0 ↔ (x - y).coeff i = (0 : WittVector p k).coeff i := by
    intro i _; simp
  rw [← truncate_eq_iff_coeff_eq3 p n x y, ← sub_eq_zero, ← map_sub, ← (WittVector.truncate n).map_zero,
    truncate_eq_iff_coeff_eq3 p n (x - y) 0]
  simp

theorem mem_p_pow_smul_top_iff_coeff_zero2 (n : ℕ) (x : WittVector p k) :
    x ∈ ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k)) ↔
      ∀ i < n, x.coeff i = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact p_pow_dvd_iff_coeff_zero2 p n x

theorem smod_p_pow_iff_coeff_eq (n : ℕ) (x y : WittVector p k) :
    x ≡ y [SMOD ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k))] ↔
      ∀ i < n, x.coeff i = y.coeff i := by
  rw [SModEq.sub_mem, mem_p_pow_smul_top_iff_coeff_zero2, sub_coeff_zero_iff_coeff_eq]

theorem importedComplete : IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) where
  haus' x hx := by
    ext i
    have := (smod_p_pow_iff_coeff_eq p (i + 1) x 0).1 (hx (i + 1)) i (Nat.lt_succ_self i)
    simpa using this
  prec' f hf := by
    refine ⟨WittVector.mk p (fun i => (f (i + 1)).coeff i), fun n => ?_⟩
    rw [smod_p_pow_iff_coeff_eq]
    intro i hi
    exact ((smod_p_pow_iff_coeff_eq p (i + 1) _ _).1 (hf (Nat.succ_le_of_lt hi)) i (Nat.lt_succ_self i)).symm

end Witt

end WittAdicLifting

open AuxiliaryTheory WittAdicLifting in
theorem exists_witt_lift_of_simple_root2 : HenselWittLift := by
  intro p _ f a hMonic hPolyRoot hPolyCond
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p := inferInstance
  haveI : PerfectRing (PrimeCoordinates.PrimeFieldClosure p) p := inferInstance
  haveI := importedComplete p (k := PrimeCoordinates.PrimeFieldClosure p)
  haveI := IsAdicComplete.henselianRing (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (Ideal.span {(p : WittVector p (PrimeCoordinates.PrimeFieldClosure p))})
  have c0 : ∀ x : WittVector p (PrimeCoordinates.PrimeFieldClosure p), ∀ g : Polynomial ℤ,
      (Polynomial.aeval x g).coeff 0 = Polynomial.aeval (x.coeff 0) g := by
    intro x g
    have := Polynomial.hom_eval₂ g (algebraMap ℤ (WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
      (WittVector.constantCoeff (p := p) (R := PrimeCoordinates.PrimeFieldClosure p)) x
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    convert this using 2
    all_goals first | rfl | exact RingHom.ext_int _ _
  have h1 : ∀ z : WittVector p (PrimeCoordinates.PrimeFieldClosure p), z ∈ Ideal.span {(p : WittVector p (PrimeCoordinates.PrimeFieldClosure p))} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p (PrimeCoordinates.PrimeFieldClosure p)), p_pow_dvd_iff_coeff_zero2]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  set F := f.map (algebraMap ℤ (WittVector p (PrimeCoordinates.PrimeFieldClosure p))) with hF
  obtain ⟨α, hAlphaRoot, hα⟩ := HenselianRing.is_henselian F (hMonic.map _) (WittVector.teichmuller p a) (by
      rw [h1, hF, Polynomial.eval_map_algebraMap, c0, WittVector.teichmuller_coeff_zero]
      exact hPolyRoot) (by
      rw [hF, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero]
      exact hPolyCond)
  refine ⟨α, ?_, ?_⟩
  · have := hAlphaRoot
    rwa [Polynomial.IsRoot, hF, Polynomial.eval_map_algebraMap] at this
  · have := (sub_coeff_zero_iff_coeff_eq p 1 α (WittVector.teichmuller p a)).1 (fun i hi => by
      rw [Nat.lt_one_iff.mp hi]; exact (h1 _).1 hα) 0 Nat.one_pos
    rw [this, WittVector.teichmuller_coeff_zero]

end ArithmeticCore
