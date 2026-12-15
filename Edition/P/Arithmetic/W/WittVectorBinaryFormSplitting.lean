/- Reading edition
Lifts simple residue roots of the dehomogenized polynomial and recovers a linear
factorization of the Witt vector form with pairwise distinct root residues.
-/

module
public import P.Arithmetic.S.SquarefreeFormFactorizationStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget

open AuxiliaryTheory Polynomial

namespace WittFormSplitting

section Approximation3

variable {R : Type} [CommRing R] {q : ℕ}

theorem exponents_add_eq_of_coeff_ne_zero {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h

theorem binary_exponents_eq_of_sum_and_snd {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) : d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1

theorem dehomogenize_first_eq_sum (G : MvPolynomial (Fin 2) R) :
    dehomogenizeAtFirstOne G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [dehomogenizeAtFirstOne, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]

theorem dehomogenize_first_coeff_eq {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (dehomogenizeAtFirstOne G).coeff (d 1) = G.coeff d := by
  rw [dehomogenize_first_eq_sum, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb hContra6
    by_cases h1 : d 1 = b 1
    · exact absurd (binary_exponents_eq_of_sum_and_snd (by rw [exponents_add_eq_of_coeff_ne_zero hG
        (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) hContra6
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem dehomogenize_coeff_zero_above_degree {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (dehomogenizeAtFirstOne G).coeff j = 0 := by
  rw [dehomogenize_first_eq_sum, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := exponents_add_eq_of_coeff_ne_zero hG (MvPolynomial.mem_support_iff.1 hb)
  have hJNeB : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, hJNeB]

theorem dehomogenize_top_coeff_eq_eval {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (dehomogenizeAtFirstOne G).coeff q = evalBinaryForm G 0 1 := by
  have h := dehomogenize_first_coeff_eq hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, evalBinaryForm, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb hContra6
    have hsum := exponents_add_eq_of_coeff_ne_zero hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => hContra6 (binary_exponents_eq_of_sum_and_snd (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem homogeneous_eq_of_dehomogenize_eq {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : dehomogenizeAtFirstOne G = dehomogenizeAtFirstOne H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← dehomogenize_first_coeff_eq hG d hd, ← dehomogenize_first_coeff_eq hH d hd, h]
  · have hGCoeffZero : G.coeff d = 0 := by
      by_contra h'; exact hd (exponents_add_eq_of_coeff_ne_zero hG h')
    have hHCoeffZero : H.coeff d = 0 := by
      by_contra h'; exact hd (exponents_add_eq_of_coeff_ne_zero hH h')
    rw [hGCoeffZero, hHCoeffZero]

theorem dehomogenize_nat_degree_eq {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : evalBinaryForm G 0 1 ≠ 0) : (dehomogenizeAtFirstOne G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [dehomogenize_top_coeff_eq_eval hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => dehomogenize_coeff_zero_above_degree hG hN

theorem linear_factor_prod_homogeneous (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp

theorem dehomogenize_linear_factor_prod (c : R) (θ : Fin q → R) :
    dehomogenizeAtFirstOne (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [dehomogenizeAtFirstOne, map_prod, Polynomial.algebraMap_eq]

end Approximation3

section Witt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem witt_mem_span_p_iff_coeff_zero (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _

theorem exists_witt_root_of_simple_residue_root (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have hScaledMonic : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, hRhoCongruence⟩ := HenselianRing.is_henselian _ hScaledMonic (WittVector.teichmuller p a) (by
      rw [witt_mem_span_p_iff_coeff_zero, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha, mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (witt_mem_span_p_iff_coeff_zero p _).1 hRhoCongruence
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e

end Witt

end WittFormSplitting

open WittFormSplitting

theorem witt_form_splitting : WittFormSplitting := by
  intro p _ q G _ hG hg hgAux u w hΔ hrel
  classical
  set f := dehomogenizeAtFirstOne G with hF4
  set φ : WittVector p (PrimeCoordinates.PrimeFieldClosure p) →+* PrimeCoordinates.PrimeFieldClosure p := WittVector.constantCoeff
  have hg0 : evalBinaryForm G 0 1 ≠ 0 := hg.ne_zero
  have hNatDeg : f.natDegree = q := dehomogenize_nat_degree_eq hG hg0
  have hlead : f.leadingCoeff = evalBinaryForm G 0 1 := by
    rw [leadingCoeff, hNatDeg, hF4, dehomogenize_top_coeff_eq_eval hG]
  have hfNeZero : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (evalBinaryForm G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have hfbNatDeg : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), hNatDeg]
  have hc : φ hgAux ≠ 0 := (hΔ.map φ).ne_zero
  have hBezout : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ hgAux) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ hgAux)⁻¹ * u.map φ, Polynomial.C (φ hgAux)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ hgAux)⁻¹ * u.map φ * fb + Polynomial.C (φ hgAux)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ hgAux)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [hBezout, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := PrimeCoordinates.PrimeFieldClosure p) (B := PrimeCoordinates.PrimeFieldClosure p) (p := fb)
    simpa [aroots, hfbNatDeg] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → PrimeCoordinates.PrimeFieldClosure p := fun v => (e.symm v : PrimeCoordinates.PrimeFieldClosure p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have hfbNeZero : fb ≠ 0 := fun h => by simp [h] at hfbNatDeg; omega
  have hRoots : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots hfbNeZero).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have hDerivNeZero : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) hBezout
    simp only [eval_add, eval_mul, hRoots v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (PrimeCoordinates.PrimeFieldClosure p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    exists_witt_root_of_simple_residue_root p f (by rw [hlead]; exact hg) (a v) (hRoots v) (hDerivNeZero v)
  choose θ hThetaCoe hCoeffZero30 using hL
  have hCoeffEq : (fun v => (θ v).coeff 0) = a := funext hCoeffZero30
  have hThetaInj : Function.Injective θ := fun v v' h => ha (by rw [← hCoeffZero30, ← hCoeffZero30, h])
  refine ⟨θ, by rw [hCoeffEq]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map hThetaInj Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots hfNeZero).2 (hThetaCoe v)
  have hCardMap : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hCardMap, ← hNatDeg]; exact card_roots' f)
  have hfac : f = Polynomial.C (evalBinaryForm G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, hCardMap, hNatDeg])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine homogeneous_eq_of_dehomogenize_eq hG (linear_factor_prod_homogeneous _ θ) ?_
  rw [dehomogenize_linear_factor_prod, ← hF4]
  exact hfac

end ArithmeticCore.Gadget
