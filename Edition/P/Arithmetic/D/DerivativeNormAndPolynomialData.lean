/- Reading edition
Bounds the degree of a derivative norm using the root multiplication matrix and applies a
differentiation formula to derive polynomial data from a norm denominator bound.
-/

import P.Arithmetic.P.PlaneModelHeightReductionFramework

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

section Degrees
variable {F : Type} [Field F]

private def TotalDegreeAtMost (x : BinaryPolynomial F) (d : ℤ) : Prop := ∀ m ∈ x.support, ((m.sum fun _ e => e : ℕ) : ℤ) ≤ d

private lemma totalDegreeAtMost_zero (d : ℤ) : TotalDegreeAtMost (0 : BinaryPolynomial F) d := by simp [TotalDegreeAtMost]

private lemma TotalDegreeAtMost.mono {x : BinaryPolynomial F} {d e : ℤ} (h : TotalDegreeAtMost x d) (hde : d ≤ e) : TotalDegreeAtMost x e :=
  fun m hm => (h m hm).trans hde

private lemma TotalDegreeAtMost.add {x y : BinaryPolynomial F} {d : ℤ} (hx : TotalDegreeAtMost x d) (hy : TotalDegreeAtMost y d) : TotalDegreeAtMost (x + y) d :=
  fun m hm => (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hx m) (hy m)

private lemma TotalDegreeAtMost.neg2 {x : BinaryPolynomial F} {d : ℤ} (hx : TotalDegreeAtMost x d) : TotalDegreeAtMost (-x) d := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hx m hm

private lemma totalDegreeAtMost_sum {ι : Type*} (s : Finset ι) (f : ι → BinaryPolynomial F) {d : ℤ} (h : ∀ k ∈ s, TotalDegreeAtMost (f k) d) :
    TotalDegreeAtMost (∑ k ∈ s, f k) d :=
  Finset.sum_induction f (fun x => TotalDegreeAtMost x d) (fun _ _ hx hy => hx.add hy) (totalDegreeAtMost_zero d) h

private lemma TotalDegreeAtMost.mul {x y : BinaryPolynomial F} {d e : ℤ} (hx : TotalDegreeAtMost x d) (hy : TotalDegreeAtMost y e) : TotalDegreeAtMost (x * y) (d + e) := by
  classical
  intro m hm
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul x y hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [Nat.cast_add]
  exact add_le_add (hx p hp) (hy q hq)

private lemma totalDegreeAtMost_one : TotalDegreeAtMost (1 : BinaryPolynomial F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private lemma totalDegreeAtMost_prod {ι : Type*} (s : Finset ι) (f : ι → BinaryPolynomial F) (d : ι → ℤ)
    (h : ∀ k ∈ s, TotalDegreeAtMost (f k) (d k)) : TotalDegreeAtMost (∏ k ∈ s, f k) (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using totalDegreeAtMost_one
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma totalDegreeAtMost_of_isHomogeneous {x : BinaryPolynomial F} {n : ℕ} (h : x.IsHomogeneous n) : TotalDegreeAtMost x n := by
  intro m hm
  have := h (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  exact_mod_cast this.le

private lemma totalDegree_le_of_totalDegreeAtMost {x : BinaryPolynomial F} {n : ℕ} (h : TotalDegreeAtMost x n) : x.totalDegree ≤ n :=
  Finset.sup_le fun m hm => by exact_mod_cast h m hm

end Degrees

section FieldSection2
variable {F : Type} [Field F] {n : ℕ}

private lemma totalDegreeAtMost_C (c : F) : TotalDegreeAtMost (MvPolynomial.C c : BinaryPolynomial F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private def GradedMatrix (a : ℕ) (w : ℤ) (E : Matrix (Fin n) (Fin n) (BinaryPolynomial F)) : Prop :=
  ∀ i j : Fin n, TotalDegreeAtMost (E i j) (w + a * (j : ℕ) - a * (i : ℕ))

private lemma gradedMatrix_one (a : ℕ) : GradedMatrix a 0 (1 : Matrix (Fin n) (Fin n) (BinaryPolynomial F)) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; exact totalDegreeAtMost_one.mono (le_of_eq (by ring))
  · exact totalDegreeAtMost_zero _

private lemma GradedMatrix.mul {a : ℕ} {w v : ℤ} {E E' : Matrix (Fin n) (Fin n) (BinaryPolynomial F)} (hE : GradedMatrix a w E)
    (hBound22 : GradedMatrix a v E') : GradedMatrix a (w + v) (E * E') := by
  intro i j
  rw [Matrix.mul_apply]
  exact totalDegreeAtMost_sum _ _ fun k _ => ((hE i k).mul (hBound22 k j)).mono (le_of_eq (by ring))

private lemma GradedMatrix.pow {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (BinaryPolynomial F)} (hE : GradedMatrix a w E) (k : ℕ) :
    GradedMatrix a (k * w) (E ^ k) := by
  induction k with
  | zero => simpa using gradedMatrix_one (F := F) (n := n) a
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hE
    convert this using 2
    push_cast; ring

private lemma GradedMatrix.smul {a : ℕ} {w v : ℤ} {c : BinaryPolynomial F} {E : Matrix (Fin n) (Fin n) (BinaryPolynomial F)} (hc : TotalDegreeAtMost c v)
    (hE : GradedMatrix a w E) : GradedMatrix a (v + w) (c • E) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (hc.mul (hE i j)).mono (le_of_eq (by ring))

private lemma gradedMatrix_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) (BinaryPolynomial F)) {a : ℕ} {w : ℤ}
    (h : ∀ k ∈ s, GradedMatrix a w (f k)) : GradedMatrix a w (∑ k ∈ s, f k) := by
  intro i j
  rw [Matrix.sum_apply]
  exact totalDegreeAtMost_sum _ _ fun k hk => h k hk i j

private lemma gradedMatrix_aeval {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (BinaryPolynomial F)} (hE : GradedMatrix a a E) (H : (BinaryPolynomial F)[X])
    (hH : ∀ k, TotalDegreeAtMost (H.coeff k) (w - a * k)) : GradedMatrix a w (aeval E H) := by
  rw [aeval_eq_sum_range]
  refine gradedMatrix_sum _ _ fun k _ => ?_
  have := GradedMatrix.smul (hH k) (hE.pow k)
  convert this using 1
  ring

private lemma totalDegreeAtMost_det_of_gradedMatrix {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (BinaryPolynomial F)} (hE : GradedMatrix a w E) :
    TotalDegreeAtMost E.det (n * w) := by
  rw [Matrix.det_apply]
  refine totalDegreeAtMost_sum _ _ fun σ _ => ?_
  have hProductWeightBound : TotalDegreeAtMost (∏ i, E (σ i) i) (n * w) := by
    have := totalDegreeAtMost_prod Finset.univ (fun i => E (σ i) i)
      (fun i => w + a * ((i : Fin n) : ℕ) - a * ((σ i : Fin n) : ℕ)) fun i _ => hE (σ i) i
    convert this using 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin n => (a : ℤ) * ((i : Fin n) : ℕ))]
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact hProductWeightBound.neg2

private def companionMatrix5 {R : Type*} [CommRing R] (G : R[X]) : Matrix (Fin G.natDegree) (Fin G.natDegree) R :=
  Matrix.of fun i j => (X ^ ((j : ℕ) + 1) %ₘ G).coeff i

private lemma leftMulMatrix_root_eq_companionMatrix {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) = companionMatrix5 G := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans (by rw [AdjoinRoot.modByMonicHom_mk]; rfl)

private lemma norm_mk_eq_det_aeval_companionMatrix {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) (H : R[X]) :
    Algebra.norm R (AdjoinRoot.mk G H) = (aeval (companionMatrix5 G) H).det := by
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis, ← AdjoinRoot.aeval_eq, ← aeval_algHom_apply,
    leftMulMatrix_root_eq_companionMatrix hG]
  rfl

end FieldSection2

section Resultant
variable {F : Type} [Field F]

private lemma X_pow_natDegree_modByMonic {R : Type*} [CommRing R] [Nontrivial R] {G : R[X]} (hG : G.Monic) :
    X ^ G.natDegree %ₘ G = X ^ G.natDegree - G := by
  have hX : (X ^ G.natDegree : R[X]).degree = G.degree := by
    rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
  have hlt := degree_sub_lt_left hX (monic_X_pow _).ne_zero (by rw [leadingCoeff_X_pow, hG.leadingCoeff])
  rw [hX] at hlt
  calc X ^ G.natDegree %ₘ G = (X ^ G.natDegree - G) %ₘ G := by rw [sub_modByMonic, modByMonic_self hG, sub_zero]
    _ = X ^ G.natDegree - G := (modByMonic_eq_self_iff hG).2 hlt

private lemma matrix_degree_root_matrix2 {G : (BinaryPolynomial F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) : GradedMatrix a a (companionMatrix5 G) := by
  intro i j
  simp only [companionMatrix5, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge ((j : ℕ) + 1) G.natDegree with h | h
  · rw [(modByMonic_eq_self_iff hG).2 (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]; exact_mod_cast h),
      coeff_X_pow]
    split_ifs with hij
    · have e : (((i : ℕ) : ℤ)) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hij
      exact totalDegreeAtMost_one.mono (le_of_eq (by rw [e]; ring))
    · exact totalDegreeAtMost_zero _
  · have hJMem : (j : ℕ) + 1 = G.natDegree := by omega
    rw [hJMem, X_pow_natDegree_modByMonic hG, coeff_sub,             coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi), zero_sub]
    refine (totalDegreeAtMost_of_isHomogeneous (hom i hi.le)).neg2.mono     (le_of_eq ?_)
    have e1 : (((G.natDegree - (i : ℕ) : ℕ)) : ℤ)   = (G.natDegree : ℤ) - (i : ℕ) := by omega
    have e2 : (G.natDegree : ℤ) = ((j : ℕ) : ℤ)     + 1 := by exact_mod_cast hJMem.symm
    rw [Nat.cast_mul, e1, e2]
    ring

private lemma totalDegree_discriminant_le {G : (BinaryPolynomial F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
    (normInAdjoinRoot G (derivative G)).totalDegree ≤ G.natDegree * (a * (G.natDegree - 1)) := by
  have hD : ∀ k : ℕ, TotalDegreeAtMost ((derivative G).coeff k) (((a * (G.natDegree - 1) : ℕ) : ℤ) - a * k) := by
    intro k
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k G.natDegree with hk | hk
    · have hc : ((k : BinaryPolynomial F) + 1) = MvPolynomial.C ((k : F) + 1) := by simp
      rw [hc]
      refine ((totalDegreeAtMost_of_isHomogeneous (hom (k + 1) hk)).mul (totalDegreeAtMost_C _)).mono              (le_of_eq ?_)
      have e1 : (((G.natDegree - (k + 1) : ℕ)) : ℤ) = (G.natDegree : ℤ)     - k - 1 := by omega
      have e2 : (((G.natDegree - 1 : ℕ)) : ℤ) = (G.natDegree : ℤ) - 1 :=    by omega
      rw [Nat.cast_mul, Nat.cast_mul, e1, e2]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < k + 1), zero_mul]
      exact totalDegreeAtMost_zero _
  have := totalDegreeAtMost_det_of_gradedMatrix (gradedMatrix_aeval (matrix_degree_root_matrix2 hG hom) _ hD)
  rw [normInAdjoinRoot, norm_mk_eq_det_aeval_companionMatrix hG]
  exact totalDegree_le_of_totalDegreeAtMost (by rw [Nat.cast_mul]; exact this)

private lemma map_norm_adjoinRoot_mk {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S) {G : R[X]}
    (hG : G.Monic) (H : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk G H)) = Algebra.norm S (AdjoinRoot.mk (G.map φ) (H.map φ)) := by
  rw [norm_mk_eq_det_aeval_companionMatrix hG, norm_mk_eq_det_aeval_companionMatrix (hG.map φ), RingHom.map_det]
  have hNatDegree3 : (G.map φ).natDegree = G.natDegree := hG.natDegree_map φ
  let e : Fin (G.map φ).natDegree ≃ Fin G.natDegree := finCongr hNatDegree3
  have hExpFactor : φ.mapMatrix (companionMatrix5 G) = Matrix.reindex e e (companionMatrix5 (G.map φ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, companionMatrix5,
      Matrix.of_apply]
    rw [← coeff_map, map_modByMonic φ hG, Polynomial.map_pow, map_X]
    rfl
  have hMapEq12 : ∀ M : Matrix (Fin G.natDegree) (Fin G.natDegree) R,
      φ.mapMatrix (aeval M H) = aeval (φ.mapMatrix M) (H.map φ) := by
    intro M
    rw [aeval_eq_sum_range, aeval_eq_sum_range' (n := H.natDegree + 1)
      (Nat.lt_succ_of_le (natDegree_map_le))]
    simp only [map_sum, coeff_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow]
    ext i j
    simp [Matrix.smul_apply]
  rw [hMapEq12, hExpFactor, ← Matrix.coe_reindexAlgEquiv S S e, aeval_algHom_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.det_reindex_self]

end Resultant

section SaturatedFiltration
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

private lemma derivation_eval_eq_eval_pderiv (C : SaturatedFiltration Ω) (i : K →+* AlgNumbers) (P : BinaryPolynomial K) :
    C.d (MvPolynomial.eval₂Hom ((algebraMap AlgNumbers Ω).comp i) ![1, C.t] P) =
      MvPolynomial.eval₂Hom ((algebraMap AlgNumbers Ω).comp i) ![1, C.t] (MvPolynomial.pderiv 1 P) := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap AlgNumbers Ω).comp i) ![1, C.t]
  induction P using MvPolynomial.induction_on with
  | C a => simp [ψ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : C.d (ψ (MvPolynomial.X n)) = ψ (MvPolynomial.pderiv 1 (MvPolynomial.X n)) := by
      fin_cases n <;> simp [ψ, MvPolynomial.pderiv_X, C.hDOne5]
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, hX]

private lemma derivation_eval_polynomial_chain_rule (C : SaturatedFiltration Ω) (i : K →+* AlgNumbers) (s : Ω) (P : (BinaryPolynomial K)[X]) :
    C.d (P.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgNumbers Ω).comp i) ![1, C.t]) s) =
      (coefficientPartialDerivative 1 P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgNumbers Ω).comp i) ![1, C.t]) s +
        (derivative P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgNumbers Ω).comp i) ![1, C.t]) s * C.d s := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap AlgNumbers Ω).comp i) ![1, C.t]
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (coefficientPartialDerivative 1 P).eval₂ ψ s = ∑ j ∈ P.support, ψ (MvPolynomial.pderiv 1 (P.coeff j)) * s ^ j := by
    simp only [coefficientPartialDerivative, eval₂_finsetSum, eval₂_monomial]
  have hDerivativeEvalSum : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, hDerivativeEvalSum, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, derivation_eval_eq_eval_pderiv]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private lemma natDegree_eval_one_X_le_totalDegree (i : K →+* AlgNumbers) (P : BinaryPolynomial K) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X] P).natDegree ≤ P.totalDegree := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, RingHom.coe_comp, Function.comp_apply]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans ?_)
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

end SaturatedFiltration

theorem planeModelNormBound_holds : DehomogenizedEquationBounds := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF hGSpec hs hR
  have : FiniteDimensional AlgNumbers⟮C.t⟯ Ω := C.finite
  let baseHom : BinaryPolynomial K →+* AlgNumbers⟮C.t⟯ :=
    MvPolynomial.eval₂Hom ((algebraMap AlgNumbers AlgNumbers⟮C.t⟯).comp i) ![1, AdjoinSimple.gen AlgNumbers C.t]
  set ψ : BinaryPolynomial K →+* Ω := MvPolynomial.eval₂Hom ((algebraMap AlgNumbers Ω).comp i) ![1, C.t] with hPsiDef3
  have hψ : (algebraMap AlgNumbers⟮C.t⟯ Ω).comp baseHom = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
    · simp [baseHom, ψ]
    · fin_cases n <;> simp [baseHom, ψ]
  have hAevalMapEq : ∀ P : (BinaryPolynomial K)[X], aeval s (P.map baseHom) = P.eval₂ ψ s := fun P => by
    rw [aeval_def, eval₂_map, hψ]
  have htop : AlgNumbers⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact hGSpec)
  have hsi : IsIntegral AlgNumbers⟮C.t⟯ s := .of_finite _ s
  have hMapEqMinpoly : G.map baseHom = minpoly AlgNumbers⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hF.monic.map baseHom)
      (minpoly.dvd _ s (by rw [hAevalMapEq]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hF.monic.natDegree_map, hF.deg, ← this]
    rfl
  have hnorm : ∀ p : AlgNumbers⟮C.t⟯[X], Algebra.norm AlgNumbers⟮C.t⟯ (AdjoinRoot.mk (minpoly AlgNumbers⟮C.t⟯ s) p) =
      Algebra.norm AlgNumbers⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly AlgNumbers⟮C.t⟯ s) ≃ₐ[AlgNumbers⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : (BinaryPolynomial K)[X], baseHom (normInAdjoinRoot G H) = Algebra.norm AlgNumbers⟮C.t⟯ (H.eval₂ ψ s) := by
    intro H
    rw [normInAdjoinRoot, map_norm_adjoinRoot_mk baseHom hF.monic, hMapEqMinpoly, hnorm, hAevalMapEq]
  have hd := derivation_eval_polynomial_chain_rule C i s G
  rw [← hPsiDef3, hs, map_zero] at hd
  have hf : (weightedDirectionalDerivative G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))).eval₂ ψ s =
      (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    simp only [weightedDirectionalDerivative, eval₂_add, eval₂_mul, eval₂_C, map_mul, map_pow, map_zero, map_neg, map_one, zero_mul,
      zero_add]
    have h1 : ψ (MvPolynomial.X 0) = 1 := by simp [hPsiDef3]
    have hl : ψ (MvPolynomial.C (l : K)) = l := by simp [hPsiDef3]
    rw [eval₂_neg, eval₂_one, eval₂_pow, eval₂_C, h1, one_pow, hl]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← hAevalMapEq, ← derivative_map, hMapEqMinpoly]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  set ν := Algebra.norm AlgNumbers⟮C.t⟯ ((l : Ω) + C.d s) with hν
  have hΔ : baseHom (normInAdjoinRoot G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hΦ : baseHom (normInAdjoinRoot G (weightedDirectionalDerivative G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1)))) =
      baseHom (normInAdjoinRoot G (derivative G)) * ν := by
    rw [hres, hres, hf, map_mul]
  let ρ : BinaryPolynomial K →+* AlgNumbers[X] := MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X]
  have hρ : ∀ P, ((baseHom P : AlgNumbers⟮C.t⟯) : Ω) = aeval C.t (ρ P) := by
    have : (algebraMap AlgNumbers⟮C.t⟯ Ω).comp baseHom = (aeval C.t).toRingHom.comp ρ := by
      rw [hψ]
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp [ψ, ρ]
      · fin_cases n <;> simp [ψ, ρ]
    exact fun P => congrArg (fun f => f P) this
  refine ⟨ha, h2, hF, ?_, ?_, ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (l : K)).mul (MvPolynomial.isHomogeneous_X_pow 0 (a - 1))
  · let _ : Algebra K AlgNumbers := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] AlgNumbers := IsAlgClosed.lift
    let closureEval : BinaryPolynomial (AlgebraicClosure K) →+* AlgNumbers⟮C.t⟯ :=
      MvPolynomial.eval₂Hom ((algebraMap AlgNumbers AlgNumbers⟮C.t⟯).comp j.toRingHom) ![1, AdjoinSimple.gen AlgNumbers C.t]
    have hcomp : closureEval.comp (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) = baseHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp only [closureEval, baseHom, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
        rfl
      · simp [closureEval, baseHom]
    have hCoeffBound2 : (G.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).Monic := hF.monic.map _
    have hirr : Irreducible (G.map baseHom) := hMapEqMinpoly ▸ minpoly.irreducible hsi
    have key : ∀ P : (BinaryPolynomial (AlgebraicClosure K))[X], IsUnit P.leadingCoeff → IsUnit (P.map closureEval) → IsUnit P := by
      intro P hu hPolySpec
      have h0 : closureEval P.leadingCoeff ≠ 0 := (hu.map closureEval).ne_zero
      have hP := natDegree_eq_zero_of_isUnit hPolySpec
      rw [natDegree_map_of_leadingCoeff_ne_zero _ h0] at hP
      have hc : P.coeff 0 = P.leadingCoeff := by rw [leadingCoeff, hP]
      rw [eq_C_of_natDegree_eq_zero hP, hc]
      exact isUnit_C.2 hu
    refine irreducible_iff.2 ⟨fun hu => ?_, fun P Q hPQ => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      rw [hF.monic.natDegree_map, hF.deg] at this
      omega
    · have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by rw [← leadingCoeff_mul, ← hPQ, hCoeffBound2.leadingCoeff]
      have hMapEq12 : G.map baseHom = P.map closureEval * Q.map closureEval := by
        rw [← Polynomial.map_mul, ← hPQ, Polynomial.map_map, hcomp]
      rcases hirr.isUnit_or_isUnit hMapEq12 with h | h
      · exact Or.inl (key P (isUnit_iff_exists_inv.2 ⟨_, hlc⟩) h)
      · exact Or.inr (key Q (isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans hlc⟩) h)
  · intro h hDvdDelta hFactorSpec
    obtain ⟨k, hk⟩ := hDvdDelta
    obtain ⟨m, hm⟩ := hFactorSpec
    have hDeltaProductNeZero := hΔ
    rw [hk, map_mul] at hDeltaProductNeZero
    have hMapHNeZero : baseHom h ≠ 0 := left_ne_zero_of_mul hDeltaProductNeZero
    have hMapKNeZero : baseHom k ≠ 0 := right_ne_zero_of_mul hDeltaProductNeZero
    have hMapMEqMul : baseHom m = baseHom k * ν := by
      have := hΦ
      rw [hk, hm, map_mul, map_mul, mul_assoc] at this
      exact mul_left_cancel₀ hMapHNeZero this
    have hB : ρ k ≠ 0 := by
      intro h0
      apply hMapKNeZero
      have := hρ k
      rw [h0, map_zero] at this
      exact_mod_cast this
    have hRelationAtMK := hR (ρ m) (ρ k) hB (by rw [← hρ, ← hρ, hMapMEqMul]; push_cast; ring)
    have hNatDegree3 : (ρ k).natDegree ≤ k.totalDegree := natDegree_eval_one_X_le_totalDegree i k
    have hom : ∀ j ≤ G.natDegree, (G.coeff j).IsHomogeneous (a * (G.natDegree - j)) := by
      intro j hj
      rw [hF.deg] at hj ⊢
      exact hF.hom j hj
    have hTotalDegreeEstimate := totalDegree_discriminant_le hF.monic hom
    rw [hk, MvPolynomial.totalDegree_mul_of_isDomain (fun h0 => hMapHNeZero (by rw [h0, map_zero]))
      (fun h0 => hMapKNeZero (by rw [h0, map_zero])), hF.deg] at hTotalDegreeEstimate
    have e : C.coveringDegree * (a * (C.coveringDegree - 1)) = a * C.coveringDegree * (C.coveringDegree - 1) := by ring
    omega

end ArithmeticCore.PlaneModel2
