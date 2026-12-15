/- Reading edition
Builds a universal algebra parametrizing factorizations into bounded-degree factors and
uses it to show absolute irreducibility of a polynomial persists after specializing away
from some nonzero element.
-/

module
public import P.AdditionalResults.N.NullstellensatzNonzeroAnnihilator
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section

namespace CotangentLifting

universe w

open MvPolynomial

section Factorisation

variable {A σ : Type*} [CommRing A] [Finite σ]

noncomputable def monomialsDegreeLe2 (σ : Type*) [Finite σ] (n : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) n).toFinset

lemma mem_monomialsDegreeLe_iff2 {n : ℕ} {m : σ →₀ ℕ} :
    m ∈ monomialsDegreeLe2 σ n ↔ (m.sum fun _ e => e) ≤ n := by
  simp only [monomialsDegreeLe2, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rfl

abbrev FactorCoeffVars (σ : Type*) [Finite σ] (n : ℕ) : Type _ :=
  monomialsDegreeLe2 σ n ⊕ monomialsDegreeLe2 σ n

noncomputable def genericPoly3 (A σ : Type*) [CommRing A] [Finite σ] (n : ℕ)
    (side : monomialsDegreeLe2 σ n → FactorCoeffVars σ n) : MvPolynomial σ (MvPolynomial (FactorCoeffVars σ n) A) :=
  ∑ m : monomialsDegreeLe2 σ n, monomial (m : σ →₀ ℕ) (X (side m))

open Classical in
lemma coeff_generic_poly (n : ℕ) (side : monomialsDegreeLe2 σ n → FactorCoeffVars σ n) (m : σ →₀ ℕ) :
    (genericPoly3 A σ n side).coeff m = if h : m ∈ monomialsDegreeLe2 σ n then X (side ⟨m, h⟩) else 0 := by
  classical
  simp only [genericPoly3, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      exact fun e => (hb (Subtype.ext e)).elim
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact (h b.2).elim

omit [Finite σ] in
lemma totalDegree_map_le6 {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

lemma total_degree_generic_poly_le (n : ℕ) (side : monomialsDegreeLe2 σ n → FactorCoeffVars σ n) :
    (genericPoly3 A σ n side).totalDegree ≤ n := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  exact (totalDegree_monomial_le _ _).trans (mem_monomialsDegreeLe_iff2.1 m.2)

noncomputable def factorizationIdeal (F : MvPolynomial σ A) (n : ℕ) :
    Ideal (MvPolynomial (FactorCoeffVars σ n) A) :=
  Ideal.span (Set.range fun m =>
    (genericPoly3 A σ n Sum.inl * genericPoly3 A σ n Sum.inr - map C F).coeff m)

abbrev FactorizationAlgebra (F : MvPolynomial σ A) (n : ℕ) : Type _ :=
  MvPolynomial (FactorCoeffVars σ n) A ⧸ factorizationIdeal F n

lemma exists_factorization_of_alg_hom {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A) (n : ℕ)
    (φ : FactorizationAlgebra F n →ₐ[A] K) :
    ∃ G H : MvPolynomial σ K, G * H = map (algebraMap A K) F ∧ G.totalDegree ≤ n ∧
      H.totalDegree ≤ n := by
  set ψ : MvPolynomial (FactorCoeffVars σ n) A →+* K :=
    (φ.comp (Ideal.Quotient.mkₐ A (factorizationIdeal F n))).toRingHom
  refine ⟨map ψ (genericPoly3 A σ n Sum.inl), map ψ (genericPoly3 A σ n Sum.inr), ?_,
    (totalDegree_map_le6 _ _).trans (total_degree_generic_poly_le _ _),
    (totalDegree_map_le6 _ _).trans (total_degree_generic_poly_le _ _)⟩
  have hPsiC : ψ.comp C = algebraMap A K := by
    ext a
    exact (φ.comp (Ideal.Quotient.mkₐ A (factorizationIdeal F n))).commutes a
  rw [← sub_eq_zero, ← map_mul, ← hPsiC, ← map_map, ← map_sub]
  ext m
  rw [coeff_map]
  have hm : (genericPoly3 A σ n Sum.inl * genericPoly3 A σ n Sum.inr - map C F).coeff m ∈
      factorizationIdeal F n := Ideal.subset_span ⟨m, rfl⟩
  change φ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hm, map_zero]
  simp

lemma nonempty_alg_hom_of_factorization {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A)
    (n : ℕ) (G H : MvPolynomial σ K) (hGH : G * H = map (algebraMap A K) F)
    (hG : G.totalDegree ≤ n) (hH : H.totalDegree ≤ n) :
    Nonempty (FactorizationAlgebra F n →ₐ[A] K) := by
  classical
  set ψ : MvPolynomial (FactorCoeffVars σ n) A →ₐ[A] K :=
    aeval (Sum.elim (fun m => G.coeff (m : σ →₀ ℕ)) (fun m => H.coeff (m : σ →₀ ℕ)))
  have key : ∀ (P : MvPolynomial σ K) (side : monomialsDegreeLe2 σ n → FactorCoeffVars σ n),
      P.totalDegree ≤ n → (∀ m, ψ (X (side m)) = P.coeff (m : σ →₀ ℕ)) →
      map ψ.toRingHom (genericPoly3 A σ n side) = P := by
    intro P side hP hPSide
    ext m
    rw [coeff_map, coeff_generic_poly]
    split_ifs with h
    · exact hPSide _
    · symm
      by_contra hNonzero
      exact h (mem_monomialsDegreeLe_iff2.2 ((le_totalDegree (mem_support_iff.2 hNonzero)).trans hP))
  have hKeyG := key G Sum.inl hG fun m => by simp [ψ]
  have hKeyApp := key H Sum.inr hH fun m => by simp [ψ]
  have hPsiC : ψ.toRingHom.comp C = algebraMap A K := by
    ext a
    simp
  refine ⟨Ideal.Quotient.liftₐ _ ψ fun x hx => ?_⟩
  have hle : factorizationIdeal F n ≤ RingHom.ker ψ.toRingHom := by
    refine (Ideal.span_le (I := RingHom.ker ψ.toRingHom)).2 ?_
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, map_sub, map_mul, hKeyG, hKeyApp, map_map,
      hPsiC, hGH, sub_self]
    simp
  exact hle hx

end Factorisation

lemma total_degree_eq_zero_of_is_unit {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : IsUnit P) : P.totalDegree = 0 :=
  (isUnit_iff_totalDegree_of_isReduced.1 h).2

lemma not_is_unit_of_total_degree_pos {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : 0 < P.totalDegree) : ¬IsUnit P := fun hu => by
  rw [total_degree_eq_zero_of_is_unit hu] at h
  exact h.false

lemma isUnit_of_totalDegree_eq_zero {K σ : Type*} [Field K] {P : MvPolynomial σ K} (h0 : P ≠ 0)
    (h : P.totalDegree = 0) : IsUnit P := by
  rw [totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at h0 ⊢
  exact (Ne.isUnit fun hc => h0 (by rw [hc, C_0])).map C

lemma total_degree_map_eq_of_top_coeff {A σ K : Type*} [CommRing A] [Field K] (f : A →+* K)
    (F : MvPolynomial σ A) (m : σ →₀ ℕ) (hm : (m.sum fun _ e => e) = F.totalDegree)
    (hc : f (F.coeff m) ≠ 0) : (map f F).totalDegree = F.totalDegree :=
  le_antisymm (totalDegree_map_le6 f F)
    (hm ▸ le_totalDegree (mem_support_iff.2 (by rwa [coeff_map])))

theorem exists_irreducible_specialization {A σ : Type*} (Ω : Type*) [CommRing A] [Finite σ] [Field Ω]
    [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω] (F : MvPolynomial σ A)
    (hF : Irreducible (MvPolynomial.map (algebraMap A Ω) F)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      Irreducible (MvPolynomial.map (algebraMap A k) F) := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective A Ω
  set d := F.totalDegree with hd
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hF.ne_zero (map_zero _)
  obtain ⟨m, hmSupp, hm⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.2 hF0)
    (fun s => s.sum fun _ e => e)
  have hDegSum : (m.sum fun _ e => e) = d := hm.symm
  set c := F.coeff m
  have hc : c ≠ 0 := mem_support_iff.1 hmSupp
  have hcMapNe : algebraMap A Ω c ≠ 0 := fun h => hc (hinj (by rw [h, map_zero]))
  have hTotalDegMap : (map (algebraMap A Ω) F).totalDegree = d := total_degree_map_eq_of_top_coeff _ F m hDegSum hcMapNe
  have hDPos : 0 < d := by
    rw [← hTotalDegMap, Nat.pos_iff_ne_zero]
    exact fun h => hF.not_isUnit (isUnit_of_totalDegree_eq_zero hF.ne_zero h)
  have hempty : IsEmpty (FactorizationAlgebra F (d - 1) →ₐ[A] Ω) := by
    refine ⟨fun φ => ?_⟩
    obtain ⟨G, H, hGH, hG, hH⟩ := exists_factorization_of_alg_hom F (d - 1) φ
    have hGNe8 : G ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, zero_mul])
    have hHNe2 : H ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, mul_zero])
    have hsum := totalDegree_mul_of_isDomain hGNe8 hHNe2
    rw [hGH, hTotalDegMap] at hsum
    rcases hF.isUnit_or_isUnit hGH.symm with hu | hu <;>
      · rw [total_degree_eq_zero_of_is_unit hu] at hsum
        omega
  obtain ⟨a₁, ha₁, hA1Spec2⟩ := exists_nonzero_killed_of_no_points A
    (FactorizationAlgebra F (d - 1)) Ω hempty
  refine ⟨c * a₁, fun h => ?_, fun k _ _ hk => ?_⟩
  · have := congrArg (algebraMap A Ω) h
    rw [map_mul, map_zero] at this
    exact mul_ne_zero hcMapNe (fun h' => ha₁ (hinj (by rw [h', map_zero]))) this
  rw [map_mul] at hk
  have hcKNe : algebraMap A k c ≠ 0 := left_ne_zero_of_mul hk
  have hA1Ne : algebraMap A k a₁ ≠ 0 := right_ne_zero_of_mul hk
  have hdk : (map (algebraMap A k) F).totalDegree = d := total_degree_map_eq_of_top_coeff _ F m hDegSum hcKNe
  have hP0 : map (algebraMap A k) F ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hdk
    omega
  refine ⟨not_is_unit_of_total_degree_pos (hdk ▸ hDPos), fun G H hGH => ?_⟩
  by_contra hNonzero
  rw [not_or] at hNonzero
  have hGNe8 : G ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, zero_mul])
  have hHNe2 : H ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, mul_zero])
  have hsum := totalDegree_mul_of_isDomain hGNe8 hHNe2
  rw [← hGH, hdk] at hsum
  have hGDegNe : G.totalDegree ≠ 0 := fun h => hNonzero.1 (isUnit_of_totalDegree_eq_zero hGNe8 h)
  have hHDegNe : H.totalDegree ≠ 0 := fun h => hNonzero.2 (isUnit_of_totalDegree_eq_zero hHNe2 h)
  obtain ⟨φ⟩ := nonempty_alg_hom_of_factorization F (d - 1) G H hGH.symm (by omega) (by omega)
  apply hA1Ne
  rw [← φ.commutes, hA1Spec2, map_zero]

end CotangentLifting
