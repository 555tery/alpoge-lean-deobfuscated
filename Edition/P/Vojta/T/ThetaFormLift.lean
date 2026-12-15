/- Reading edition
Expresses N·c as an integer combination of powers of θ for every algebraic integer c, then
lifts each homogeneous form to an integer form in interleaved coordinates evaluating to
N·y_b^L·G(y).
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open NumberField MvPolynomial SmoothProjModel

variable {k : Type} [Field k] [NumberField k]

private theorem exists_conductor_mul_mem_adjoin (θ : 𝓞 k)
    (hθ : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) :
    ∃ N : ℕ, 0 < N ∧ ∀ c : 𝓞 k, (N : k) * c ∈ Algebra.adjoin ℤ {(θ : k)} := by
  let pb : PowerBasis ℚ k :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ) (θ : k))).map
      ((IntermediateField.equivOfEq hθ).trans IntermediateField.topEquiv)
  have hgen : pb.gen = θ := by simp [pb]
  have hint : IsIntegral ℤ pb.gen := hgen ▸ RingOfIntegers.isIntegral_coe θ
  have hIntegral39 : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ fun i => by rw [PowerBasis.coe_basis]; exact hint.pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hIntegral39
  have hn' : (n : ℚ) = Algebra.discr ℚ pb.basis := by simpa using hn
  have hNonzero : (n : ℚ) ≠ 0 := hn' ▸ Algebra.discr_not_zero_of_basis ℚ pb.basis
  refine ⟨n.natAbs, Int.natAbs_pos.2 (by exact_mod_cast hNonzero), fun c => ?_⟩
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint
    (RingOfIntegers.isIntegral_coe c)
  rw [← hn', hgen, Algebra.smul_def, map_intCast] at h
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice n with h2 | h2
  · rwa [h2]
  · rw [h2, Int.cast_neg, neg_mul]
    exact neg_mem h

omit [NumberField k] in
private theorem mem_adjoin_eq_power_sum (θ : 𝓞 k) {z : k}
    (hz : z ∈ Algebra.adjoin ℤ {(θ : k)}) :
    ∃ n : Fin ((minpoly ℤ (θ : k)).natDegree + 1) → ℤ,
      z = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  have hMon : (minpoly ℤ (θ : k)).Monic := minpoly.monic (RingOfIntegers.isIntegral_coe θ)
  refine ⟨fun l => (p %ₘ minpoly ℤ (θ : k)).coeff l, ?_⟩
  have hlt : (p %ₘ minpoly ℤ (θ : k)).natDegree < (minpoly ℤ (θ : k)).natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le p hMon)
  change Polynomial.aeval (θ : k) p = _
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ (θ : k)),
    Polynomial.aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
  simp [zsmul_eq_mul]

private theorem exists_conductor_power_expansion (θ : 𝓞 k)
    (hθ : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) :
    ∃ N L : ℕ, 0 < N ∧ ∀ c : 𝓞 k, ∃ n : Fin (L + 1) → ℤ,
      (N : k) * c = ∑ l, (n l : k) * (θ : k) ^ (l : ℕ) := by
  obtain ⟨N, hN, hmem⟩ := exists_conductor_mul_mem_adjoin θ hθ
  exact ⟨N, _, hN, fun c => mem_adjoin_eq_power_sum θ (hmem c)⟩

private theorem eval2_smul_of_homogeneous3 {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {G : MvPolynomial σ R} {e : ℕ} (hG : G.IsHomogeneous e) (c : S)
    (z : σ → S) : eval₂ f (fun i => c * z i) G = c ^ e * eval₂ f z G := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hG.degree_eq_sum_deg_support hd]
  ring

private def evenIndex (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i, by have := i.isLt; omega⟩

private def oddIndex (M : ℕ) (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) :=
  ⟨2 * i + 1, by have := i.isLt; omega⟩

private theorem interleave_evenIndex {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) : interleaveWithTheta M θ y (evenIndex M i) = y i := by
  unfold interleaveWithTheta
  rw [show (evenIndex M i : ℕ) % 2 = 0 by simp only [evenIndex, Fin.val_mk]; omega, pow_zero,
    mul_one]
  congr 1
  exact Fin.ext (by simp only [evenIndex, Fin.val_mk]; omega)

private theorem interleave_oddIndex {M : ℕ} (θ : 𝓞 k) {F : Type} [Field F] [Algebra k F]
    (y : Fin (M + 1) → F) (i : Fin (M + 1)) :
    interleaveWithTheta M θ y (oddIndex M i) = y i * algebraMap k F (θ : k) := by
  unfold interleaveWithTheta
  rw [show (oddIndex M i : ℕ) % 2 = 1 by simp only [oddIndex, Fin.val_mk]; omega, pow_one]
  congr 2
  exact Fin.ext (by simp only [oddIndex, Fin.val_mk]; omega)

private noncomputable def thetaLiftPoly (M L : ℕ) (n : 𝓞 k → Fin (L + 1) → ℤ)
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) :
    MvPolynomial (Fin (2 * M + 1 + 1)) ℤ :=
  ∑ l : Fin (L + 1), X (oddIndex M b) ^ (l : ℕ) * X (evenIndex M b) ^ (L - l) *
    rename (evenIndex M) (∑ α ∈ G.support, monomial α (n (G.coeff α) l))

omit [NumberField k] in
private theorem thetaLiftPoly_isHomogeneous {M L e : ℕ} (n : 𝓞 k → Fin (L + 1) → ℤ)
    {G : MvPolynomial (Fin (M + 1)) (𝓞 k)} (hG : G.IsHomogeneous e) (b : Fin (M + 1)) :
    (thetaLiftPoly M L n G b).IsHomogeneous (e + L) := by
  refine IsHomogeneous.sum _ _ _ fun l _ => ?_
  have hl : (l : ℕ) + (L - l) + e = e + L := by have := l.is_le; omega
  rw [← hl]
  refine ((isHomogeneous_X_pow _ _).mul (isHomogeneous_X_pow _ _)).mul
    (IsHomogeneous.rename_isHomogeneous
      (IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_))
  exact (hG.degree_eq_sum_deg_support hα).symm

private theorem aeval_thetaLiftPoly {M L N : ℕ} {θ : 𝓞 k} {n : 𝓞 k → Fin (L + 1) → ℤ}
    (hn : ∀ c : 𝓞 k, (N : k) * c = ∑ l, (n c l : k) * (θ : k) ^ (l : ℕ))
    (G : MvPolynomial (Fin (M + 1)) (𝓞 k)) (b : Fin (M + 1)) {F : Type} [Field F]
    [Algebra k F] (y : Fin (M + 1) → F) :
    aeval (interleaveWithTheta M θ y) (thetaLiftPoly M L n G b) =
      N * y b ^ L * aeval y (G.map (algebraMap (𝓞 k) k)) := by
  have hP3 : interleaveWithTheta M θ y ∘ evenIndex M = y := funext (interleave_evenIndex θ y)
  have key : ∀ c : 𝓞 k,
      ∑ l : Fin (L + 1), ((n c l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) =
        (N : F) * algebraMap k F (algebraMap (𝓞 k) k c) := by
    intro c
    have h := congrArg (algebraMap k F) (hn c)
    simp only [map_mul, map_natCast, map_sum, map_intCast, map_pow] at h
    exact h.symm
  have hPowBound8 : ∀ l : Fin (L + 1), (y b * algebraMap k F (θ : k)) ^ (l : ℕ) * y b ^ (L - l) =
      y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) := by
    intro l
    rw [mul_pow, show y b ^ L = y b ^ (l : ℕ) * y b ^ (L - l) from by
      rw [← pow_add, Nat.add_sub_cancel' l.is_le]]
    ring
  simp only [thetaLiftPoly, map_sum, map_mul, map_pow, aeval_X, aeval_rename, hP3,
    aeval_monomial, interleave_evenIndex, interleave_oddIndex, algebraMap_int_eq, eq_intCast,
    Finsupp.prod]
  rw [aeval_def, eval₂_map, eval₂_eq]
  simp_rw [hPowBound8, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  calc ∑ l : Fin (L + 1), y b ^ L * algebraMap k F (θ : k) ^ (l : ℕ) *
        (((n (G.coeff α) l : ℤ) : F) * ∏ i ∈ α.support, y i ^ α i)
      = y b ^ L * (∏ i ∈ α.support, y i ^ α i) *
          ∑ l : Fin (L + 1),
            ((n (G.coeff α) l : ℤ) : F) * algebraMap k F (θ : k) ^ (l : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = _ := by
        rw [key]
        simp only [RingHom.coe_comp, Function.comp_apply]
        ring

theorem theta_form_lift : ThetaFormLift := by
  intro k _ _ V D θ hθ hgen
  obtain ⟨N, L, hN, hCoeffBound⟩ := exists_conductor_power_expansion θ hgen
  choose n hn using hCoeffBound
  refine ⟨N, L, hN, fun G e hG hGAux5 b => ⟨thetaLiftPoly V.M L n G b,
    thetaLiftPoly_isHomogeneous n hG b, ?_, fun F _ _ y => aeval_thetaLiftPoly hn G b y⟩⟩
  intro x hx j hxj
  obtain ⟨c, hc, hcSpec⟩ := hGAux5.2 x hx _ hxj
  have hTheta : algebraMap k V.K (θ : k) ≠ 0 :=
    (map_ne_zero _).2 (by exact_mod_cast hθ)
  let u : k := ((θ : k) ^ (j.val % 2))⁻¹
  have hFun : (fun i => V.thetaInterleavedCoords θ i / V.thetaInterleavedCoords θ j) = interleaveWithTheta V.M θ
      (fun i => algebraMap k V.K u *
        (V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) := by
    funext i
    have h0 := V.coordNeZero 0
    have h1 := V.coordNeZero ⟨j / 2, by have := j.isLt; omega⟩
    have h2 := V.coordNeZero ⟨i / 2, by have := i.isLt; omega⟩
    simp only [thetaInterleavedCoords, interleaveWithTheta, u, map_inv₀, map_pow]
    field_simp
  have hmem : (N : V.K) * (algebraMap k V.K u *
      (V.coord b / V.coord ⟨j / 2, by have := j.isLt; omega⟩)) ^ L * algebraMap k V.K u ^ e ∈
      Algebra.adjoin k (Set.range fun i =>
        V.coord i / V.coord ⟨j / 2, by have := j.isLt; omega⟩) :=
    Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ N)
      (Subalgebra.pow_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ u)
        (Algebra.subset_adjoin (Set.mem_range_self b))) _))
      (Subalgebra.pow_mem _ (Subalgebra.algebraMap_mem _ u) _)
  obtain ⟨s, hs⟩ := (V.regularIff _ _).2 hmem x hxj
  refine ⟨s * c, Ideal.mul_mem_left _ s hc, ?_⟩
  rw [hFun, aeval_thetaLiftPoly hn G b, aeval_def, eval₂_map,
    eval2_smul_of_homogeneous3 _ hG, ← eval₂_map, ← aeval_def, ← hcSpec, map_mul, hs]
  ring

end ArithmeticCore.V.SchemeSetting2
