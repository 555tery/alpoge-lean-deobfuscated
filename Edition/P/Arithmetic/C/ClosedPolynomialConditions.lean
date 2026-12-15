/- Reading edition
Defines closed conditions by vanishing ideals and proves that natural bivariate polynomial
expressions yield closed equality, monic divisibility, and coefficient pairing conditions.
-/

module
public import P.Arithmetic.B.BivariateCoefficientReconstruction

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

abbrev RingCondition (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → Prop

abbrev BivariateExpression (ι : Type) : Type 1 := ∀ (R : Type) [CommRing R], (ι → R) → R[X][Y]

variable {ι ι' : Type}

def IsDefinedByPolynomialIdeal (P : RingCondition ι) : Prop :=
  ∃ I : Ideal (MvPolynomial ι ℤ), ∀ (R : Type) [CommRing R] (x : ι → R),
    P R x ↔ ∀ q ∈ I, MvPolynomial.aeval x q = 0

def IsNaturalBivariatePolynomial (E : BivariateExpression ι) : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R),
    E S (fun l => f (x l)) = (E R x).map (mapRingHom f)

private theorem map_aeval_int12 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (q : MvPolynomial ι ℤ) : f (MvPolynomial.aeval x q) = MvPolynomial.aeval (fun l => f (x l)) q := by
  have := congrArg (fun g : MvPolynomial ι ℤ →ₐ[ℤ] S => g q) (MvPolynomial.comp_aeval x f.toIntAlgHom)
  simpa using this

private theorem closed_of_vanishing_set {P : RingCondition ι} (T : Set (MvPolynomial ι ℤ))
    (hT : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔ ∀ q ∈ T, MvPolynomial.aeval x q = 0) : IsDefinedByPolynomialIdeal P := by
  refine ⟨Ideal.span T, fun R _ x => (hT R x).trans ⟨fun h q hq => ?_, fun h q hq => h q (Ideal.subset_span hq)⟩⟩
  have hle : Ideal.span T ≤ RingHom.ker (MvPolynomial.aeval x) :=
    Ideal.span_le.mpr fun q hq => RingHom.mem_ker.mpr (h q hq)
  exact RingHom.mem_ker.mp (hle hq)

namespace IsNaturalBivariatePolynomial

variable {E E' : BivariateExpression ι}

theorem C_C_coord (l : ι) : IsNaturalBivariatePolynomial fun _ _ x => C (C (x l)) := by
  intro R S _ _ f x
  simp

theorem natCast (n : ℕ) : IsNaturalBivariatePolynomial (ι := ι) fun R _ _ => (n : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem one2 : IsNaturalBivariatePolynomial (ι := ι) fun R _ _ => (1 : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem inner_variable : IsNaturalBivariatePolynomial (ι := ι) fun R _ _ => (C X : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem outer_variable : IsNaturalBivariatePolynomial (ι := ι) fun R _ _ => (Y : R[X][Y]) := by
  intro R S _ _ f x
  simp

theorem add (h : IsNaturalBivariatePolynomial E) (h' : IsNaturalBivariatePolynomial E') :
    IsNaturalBivariatePolynomial fun R _ x => E R x + E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_add]

theorem sub2 (h : IsNaturalBivariatePolynomial E) (h' : IsNaturalBivariatePolynomial E') :
    IsNaturalBivariatePolynomial fun R _ x => E R x - E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_sub]

theorem mul (h : IsNaturalBivariatePolynomial E) (h' : IsNaturalBivariatePolynomial E') :
    IsNaturalBivariatePolynomial fun R _ x => E R x * E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_mul]

theorem pow (h : IsNaturalBivariatePolynomial E) (n : ℕ) : IsNaturalBivariatePolynomial fun R _ x => E R x ^ n := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.map_pow]

theorem sum2 {α : Type} (s : Finset α) {E : α → BivariateExpression ι} (h : ∀ a ∈ s, IsNaturalBivariatePolynomial (E a)) :
    IsNaturalBivariatePolynomial fun R _ x => ∑ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_sum]
  exact Finset.sum_congr rfl fun a ha => h a ha R S f x

theorem abelianProd {α : Type} (s : Finset α) {E : α → BivariateExpression ι} (h : ∀ a ∈ s, IsNaturalBivariatePolynomial (E a)) :
    IsNaturalBivariatePolynomial fun R _ x => ∏ a ∈ s, E a R x := by
  intro R S _ _ f x
  rw [Polynomial.map_prod]
  exact Finset.prod_congr rfl fun a ha => h a ha R S f x

theorem derivative2 (h : IsNaturalBivariatePolynomial E) : IsNaturalBivariatePolynomial fun R _ x => Polynomial.derivative (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, Polynomial.derivative_map]

theorem partialX2 (h : IsNaturalBivariatePolynomial E) : IsNaturalBivariatePolynomial fun R _ x =>
    ArithmeticCore.FrobeniusProjectiveFiltration.partialX2 (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, partialX_map]

theorem curveDerivation2 (h : IsNaturalBivariatePolynomial E) (h' : IsNaturalBivariatePolynomial E') :
    IsNaturalBivariatePolynomial fun R _ x => ArithmeticCore.FrobeniusProjectiveFiltration.curveDerivation2 (E R x)
    (E' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, curveDerivation_map]

theorem weightedCurveOperator {E'' : BivariateExpression ι} (h : IsNaturalBivariatePolynomial E) (h' :
    IsNaturalBivariatePolynomial E') (h'' : IsNaturalBivariatePolynomial E'') :
    IsNaturalBivariatePolynomial fun R _ x => ArithmeticCore.FrobeniusProjectiveFiltration.weightedCurveOperator (E R x)
        (E' R x) (E'' R x) := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, h'' R S f x, weightedCurveOperator_map]

theorem modByMonic2 (h : IsNaturalBivariatePolynomial E) (h' : IsNaturalBivariatePolynomial E') (hm : ∀ (R :
    Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    IsNaturalBivariatePolynomial fun R _ x => E R x %ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_modByMonic _ (hm R x)]

theorem div_by_monic (h : IsNaturalBivariatePolynomial E) (h' : IsNaturalBivariatePolynomial E') (hm : ∀ (R :
    Type) [CommRing R] (x : ι → R), (E' R x).Monic) :
    IsNaturalBivariatePolynomial fun R _ x => E R x /ₘ E' R x := by
  intro R S _ _ f x
  simp only [h R S f x, h' R S f x, Polynomial.map_divByMonic _ (hm R x)]

private theorem swap_map_mapRingHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X][Y]) :
    Bivariate.swap (p.map (mapRingHom f)) = (Bivariate.swap p).map (mapRingHom f) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => simp only [Polynomial.map_add, map_add, hp, hp']
  | monomial n q =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => simp only [Polynomial.map_add, map_add, hq, hq']
    | monomial m r => simp [Polynomial.map_monomial, Bivariate.swap_monomial_monomial]

theorem swap (h : IsNaturalBivariatePolynomial E) : IsNaturalBivariatePolynomial fun R _ x => Bivariate.swap (E R x) := by
  intro R S _ _ f x
  simp only [h R S f x, swap_map_mapRingHom]

theorem outer_coeff (h : IsNaturalBivariatePolynomial E) (j : ℕ) : IsNaturalBivariatePolynomial fun R _ x => C ((E R x).coeff j) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem coeff (h : IsNaturalBivariatePolynomial E) (i j : ℕ) : IsNaturalBivariatePolynomial fun R _ x =>
    C (C (((E R x).coeff j).coeff i)) := by
  intro R S _ _ f x
  simp [h R S f x, Polynomial.coeff_map]

theorem bivariateOfCoeffs2 {d : ℕ} (l : BivariateCoeffIndex d → ι) : IsNaturalBivariatePolynomial fun _ _ x =>
    ArithmeticCore.FrobeniusProjectiveFiltration.bivariateOfCoeffs2 fun q => x (l q) := by
  intro R S _ _ f x
  exact bivariate_of_coeffs_map f _

theorem monicBivariateOfCoeffs {d : ℕ} (l : BivariateCoeffIndex d → ι) :
    IsNaturalBivariatePolynomial fun _ _ x => ArithmeticCore.FrobeniusProjectiveFiltration.monicBivariateOfCoeffs fun q => x (l q) := by
  intro R S _ _ f x
  exact monic_bivariate_of_coeffs_map f _

theorem bivariateMonomial (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) :
    IsNaturalBivariatePolynomial (ι := ι) fun R _ _ => ArithmeticCore.FrobeniusProjectiveFiltration.bivariateMonomial R n a := by
  intro R S _ _ f x
  simp [ArithmeticCore.FrobeniusProjectiveFiltration.bivariateMonomial, Polynomial.map_monomial]

theorem comp (h : IsNaturalBivariatePolynomial E) (j : ι → ι') : IsNaturalBivariatePolynomial fun R _ x => E R fun l => x (j l) := by
  intro R S _ _ f x
  exact h R S f fun l => x (j l)

private theorem eq_map_universal_expression (h : IsNaturalBivariatePolynomial E) (R : Type) [CommRing R] (x : ι → R) :
    E R x = (E (MvPolynomial ι ℤ) MvPolynomial.X).map (mapRingHom (MvPolynomial.aeval x).toRingHom) := by
  have hx : (fun l => (MvPolynomial.aeval x).toRingHom (MvPolynomial.X l : MvPolynomial ι ℤ)) = x := funext fun l => by
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
  have := h (MvPolynomial ι ℤ) R (MvPolynomial.aeval x).toRingHom MvPolynomial.X
  rwa [hx] at this

end IsNaturalBivariatePolynomial

namespace IsDefinedByPolynomialIdeal

variable {P Q : RingCondition ι} {E E' : BivariateExpression ι}

theorem congr (h : IsDefinedByPolynomialIdeal P) (hPQ : ∀ (R : Type) [CommRing R] (x : ι → R), P R x ↔
    Q R x) : IsDefinedByPolynomialIdeal Q := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun R _ x => (hPQ R x).symm.trans (hI R x)⟩

theorem eq_zero3 (h : IsNaturalBivariatePolynomial E) : IsDefinedByPolynomialIdeal fun R _ x => E R x = 0 := by
  refine closed_of_vanishing_set (Set.range fun p : ℕ × ℕ => ((E (MvPolynomial ι ℤ) MvPolynomial.X).coeff p.2).coeff p.1)
    fun R _ x => ?_
  rw [h.eq_map_universal_expression R x, Set.forall_mem_range]
  constructor
  · intro hE p
    have := congrArg (fun u : R[X][Y] => (u.coeff p.2).coeff p.1) hE
    simpa [Polynomial.coeff_map] using this
  · intro hE
    ext j i
    simpa [Polynomial.coeff_map] using hE (i, j)

theorem eq (h : IsNaturalBivariatePolynomial E) (h' : IsNaturalBivariatePolynomial E') :
    IsDefinedByPolynomialIdeal fun R _ x => E R x = E' R x :=
  (eq_zero3 (h.sub2 h')).congr fun _ _ _ => sub_eq_zero

theorem aeval_eq_aeval (q q' : MvPolynomial ι ℤ) :
    IsDefinedByPolynomialIdeal fun _ _ x => MvPolynomial.aeval x q = MvPolynomial.aeval x q' :=
  closed_of_vanishing_set {q - q'} fun _ _ x => by simp [sub_eq_zero]

theorem dvd_of_monic (h : IsNaturalBivariatePolynomial E) (h' : IsNaturalBivariatePolynomial E') (hm : ∀ (R :
    Type) [CommRing R] (x : ι → R), (E R x).Monic) :
    IsDefinedByPolynomialIdeal fun R _ x => E R x ∣ E' R x :=
  (eq_zero3 (h'.modByMonic2 h hm)).congr fun R _ x => Polynomial.modByMonic_eq_zero_iff_dvd (hm R x)

theorem and6 (h : IsDefinedByPolynomialIdeal P) (h' : IsDefinedByPolynomialIdeal Q) :
    IsDefinedByPolynomialIdeal fun R _ x => P R x ∧ Q R x := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hIndexJ⟩ := h'
  refine closed_of_vanishing_set ((I : Set (MvPolynomial ι ℤ)) ∪ J) fun R _ x => ?_
  rw [hI R x, hIndexJ R x]
  simp only [Set.mem_union, SetLike.mem_coe]
  exact ⟨fun hx q hq => hq.elim (hx.1 q) (hx.2 q), fun hx => ⟨fun q hq => hx q (.inl hq), fun q hq => hx q (.inr hq)⟩⟩

theorem forall' {α : Sort*} {P : α → RingCondition ι} (h : ∀ a, IsDefinedByPolynomialIdeal (P a)) :
    IsDefinedByPolynomialIdeal fun R _ x => ∀ a, P a R x := by
  choose I hI using h
  refine closed_of_vanishing_set (⋃ a, (I a : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  simp only [hI _ R x, Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun hx q ⟨a, hq⟩ => hx a q hq, fun hx a q hq => hx q ⟨a, hq⟩⟩

theorem comp (h : IsDefinedByPolynomialIdeal P) (j : ι → ι') : IsDefinedByPolynomialIdeal fun R _ x => P R fun l => x (j l) := by
  obtain ⟨I, hI⟩ := h
  refine closed_of_vanishing_set (MvPolynomial.rename j '' (I : Set (MvPolynomial ι ℤ))) fun R _ x => ?_
  rw [hI R, Set.forall_mem_image]
  simp only [MvPolynomial.aeval_rename, SetLike.mem_coe]
  rfl

theorem map (h : IsDefinedByPolynomialIdeal P) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x : ι → R} (hx : P R x) :
    P S fun l => f (x l) := by
  obtain ⟨I, hI⟩ := h
  refine (hI S _).mpr fun q hq => ?_
  rw [← map_aeval_int12, (hI R x).mp hx q hq, map_zero]

theorem of_jointly_injective_maps (h : IsDefinedByPolynomialIdeal P) {R Ω : Type} [CommRing R] {S : Ω → Type} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {x : ι → R} (hx : ∀ o, P (S o) fun l => f o (x l)) :
    P R x := by
  obtain ⟨I, hI⟩ := h
  refine (hI R x).mpr fun q hq => hf _ fun o => ?_
  rw [map_aeval_int12]
  exact (hI (S o) _).mp (hx o) q hq

theorem coefficient_pairing {α : Type} [DecidableEq α] {d : ℕ} (l : α → BivariateCoeffIndex d → ι) {v : α → BivariateExpression ι}
    (h : ∀ a, IsNaturalBivariatePolynomial (v a)) : IsDefinedByPolynomialIdeal fun R _ x => IsCoefficientDual (fun a q =>
        x (l a q)) fun a => v a R x := by
  refine forall' fun a => forall' fun b => ?_
  have hE : IsNaturalBivariatePolynomial fun R _ x =>
      ∑ q : BivariateCoeffIndex d, C (C (x (l a q))) * C (C (((v b R x).coeff q.1.2.val).coeff q.1.1.val)) :=
    IsNaturalBivariatePolynomial.sum2 _ fun q _ => (IsNaturalBivariatePolynomial.C_C_coord _).mul ((h b).coeff _ _)
  refine (eq hE (IsNaturalBivariatePolynomial.natCast (if a = b then 1 else 0))).congr fun R _ x => ?_
  have hc : (((if a = b then 1 else 0 : ℕ)) : R[X][Y]) = C (C (if a = b then 1 else 0)) := by
    split_ifs <;> simp
  simp only [← map_mul, ← map_sum, hc, C_inj]
  rfl

end IsDefinedByPolynomialIdeal

end ArithmeticCore.FrobeniusProjectiveFiltration
