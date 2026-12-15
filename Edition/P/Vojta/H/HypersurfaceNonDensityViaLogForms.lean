/- Reading edition
Combines dual derivations, homogeneous coordinate substitutions and residue forms on a
hypersurface model to derive a conditional non-density result.
-/

module
public import P.Vojta.L.LogFormChartsAndHeightApplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.importedCharts
open StatementData MvPolynomial

theorem derivation_aeval_rat {K : Type*} [Field K] [CharZero K] {s : ℕ} (D : Derivation ℚ K K) (w : Fin s → K)
    (p : MvPolynomial (Fin s) ℚ) : D (aeval w p) = ∑ i, aeval w (pderiv i p) * D (w i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using D.map_algebraMap a
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p k hp =>
  have h : ∀ i, aeval w (pderiv i (p * X k)) = aeval w p * (if k = i then 1 else 0) + w k * aeval w (pderiv i p) := by
    intro i
    rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
  simp only [h, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

theorem total_degree_pderiv_lt_of_ne_zero6 {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℚ} {i : σ} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  obtain ⟨m, hm⟩ := ne_zero_iff.mp h
  have hpos : 0 < p.totalDegree := lt_of_lt_of_le (Nat.succ_pos _) (key m (mem_support_iff.mpr hm))
  exact (Finset.sup_lt_iff hpos).2 fun m hm => Nat.lt_of_succ_le (key m hm)

theorem eq_constant_of_pderiv_eq_zero3 {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℚ} (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! hc
      exact hm (Finsupp.ext fun j => by simp [hc j])
    have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
    have : (pderiv i p).coeff (m - Finsupp.single i 1) = 0 := by simp [h i]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at this
    exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)

theorem algebraicIndependent_of_dual_derivs {K : Type*} [Field K] [CharZero K] {s : ℕ} (w : Fin s → K)
    (D : Fin s → Derivation ℚ K K) (hD : ∀ i j, D j (w i) = if i = j then 1 else 0) :
    AlgebraicIndependent ℚ w := by
  rw [algebraicIndependent_iff]
  have hd : ∀ j (p : MvPolynomial (Fin s) ℚ), aeval w (pderiv j p) = D j (aeval w p) := by
    intro j p
    rw [derivation_aeval_rat]
    simp [hD]
  suffices ∀ d (p : MvPolynomial (Fin s) ℚ), p.totalDegree = d → aeval w p = 0 → p = 0 from
    fun p => this _ p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hpd hp
  have hPderivZero : ∀ j, pderiv j p = 0 := fun j => by
    by_contra hNonzero
    exact hNonzero (ih _ (hpd ▸ total_degree_pderiv_lt_of_ne_zero6 hNonzero) _ rfl (by rw [hd, hp, map_zero]))
  have hC := eq_constant_of_pderiv_eq_zero3 hPderivZero
  rw [hC, aeval_C] at hp
  rw [hC, (algebraMap ℚ K).injective (hp.trans (map_zero _).symm), C_0]

theorem pderiv_ne_zero_of_smooth {K L σ : Type*} [Field K] [CharZero K] [Field L] [Algebra K L] [Fintype σ]
    [DecidableEq σ] {F : MvPolynomial σ K} {N : ℕ} (hF : F.IsHomogeneous N) (hN : 2 ≤ N)
    (hs : ∀ x : σ → L, (∀ i, aeval x (pderiv i F) = 0) → x = 0) (l : σ) : pderiv l F ≠ 0 := by
  intro h0
  have hcomm : ∀ i, pderiv l (pderiv i F) = 0 := by
    intro i
    ext m
    have : (pderiv l F).coeff (m + Finsupp.single i 1) = 0 := by simp [h0]
    rw [coeff_pderiv] at this
    have hc : (F.coeff (m + Finsupp.single i 1 + Finsupp.single l 1)) = 0 :=
      (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)
    rw [coeff_pderiv, coeff_pderiv, add_right_comm, hc]
    simp
  have hNonzero : ((N - 1 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L)]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (by omega))
  have hx := hs (Pi.single l 1) fun i => by
    have he := congrArg (aeval (Pi.single l (1 : L))) (hF.pderiv (i := i)).sum_X_mul_pderiv
    rw [map_sum, map_nsmul] at he
    simp only [map_mul, aeval_X, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hcomm, map_zero] at he
    rw [nsmul_eq_mul] at he
    exact (mul_eq_zero.1 he.symm).resolve_left hNonzero
  simpa using congrFun hx l

theorem eval2_smul_of_homogeneous4 {R S σ : Type*} [CommSemiring R] [CommSemiring S] {φ : MvPolynomial σ R}
    {d : ℕ} (hφ : φ.IsHomogeneous d) (f : R →+* S) (c : S) (v : σ → S) :
    eval₂ f (c • v) φ = c ^ d * eval₂ f v φ := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hIndexWeightEq : (∑ i ∈ m.support, m i) = d := by
    have := hφ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hIndexWeightEq]
  ring

theorem eval2_scaled_variable_substitution {R K L σ τ : Type*} [CommSemiring R] [CommSemiring K] [CommSemiring L] (ρ : R →+* K)
    (ι : K →+* L) (z : τ → L) (γ : σ → K) (e : σ → τ) (p : MvPolynomial σ R) :
    eval₂ ι z (eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) p) = eval₂ (ι.comp ρ) (fun b => ι (γ b) * z (e b)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | mul_X p k hp => simp [eval₂_mul, hp]

theorem eval_scaled_variable_substitution {R K σ τ : Type*} [CommSemiring R] [CommSemiring K] (ρ : R →+* K) (x : τ → K)
    (γ : σ → K) (e : σ → τ) (p : MvPolynomial σ R) :
    eval x (eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) p) = eval₂ ρ (fun b => γ b * x (e b)) p :=
  eval2_scaled_variable_substitution ρ (RingHom.id K) x γ e p

theorem homogeneous_scaled_substitution {R K σ τ : Type*} [CommSemiring R] [CommSemiring K] (ρ : R →+* K) (γ : σ → K)
    (e : σ → τ) {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    (eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) p).IsHomogeneous d := by
  have h1 : ∀ b, (C (γ b) * X (e b) : MvPolynomial τ K).IsHomogeneous 1 := fun b => by
    have := (isHomogeneous_C τ (γ b)).mul (isHomogeneous_X K (e b))
    rwa [zero_add] at this
  have := hp.eval₂ (C.comp ρ) (fun b => C (γ b) * X (e b)) (fun r => isHomogeneous_C _ _) h1
  rwa [one_mul] at this

theorem non_density_from_hypersurface_model : NonDensityFromHypersurfaceModel := by
  unfold NonDensityFromHypersurfaceModel ConductorConsequence HypersurfaceNonDensity
  intro points prime model residue unbounded_specialization_conductor K _ _ n N F hn hnN hF hFProp
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have hN2 : 2 ≤ N := by omega
  have hprime : Prime F := prime K (n' + 2) N F hn (by omega) hF hFProp
  have hlast : pderiv (Fin.last _) F ≠ 0 := pderiv_ne_zero_of_smooth hF hN2 hFProp _
  obtain ⟨P, h, ⟨W⟩⟩ := model K n' N F hN2 hF hprime hlast
  subst h
  have hRenameCast : ∀ h : P.n + 2 = P.n + 2, rename (Fin.cast h) F = F := fun h => by
    rw [Fin.cast_refl]; exact rename_id_apply F
  rw [hRenameCast] at W
  have hD0 : eval₂ W.ι W.z (pderiv (Fin.last _) F) ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := (W.generic2 (N - 1) _ hF.pderiv).1 h0
    have hqNeZero : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hlast hq
    have h1 := hF.pderiv.totalDegree hlast
    rw [hq, totalDegree_mul_of_isDomain hprime.ne_zero hqNeZero, hF.totalDegree hprime.ne_zero] at h1
    omega
  have hGammaZero : W.γ 0 = 1 := by
    have := W.hXOneOrVar 0
    rw [P.x_zero, W.aeval_sum_eq_zero_iff_coeffs_eq_zero, W.z_zero, mul_one] at this
    exact W.ι.injective (by rw [← this, map_one])
  have hCoordBound : ∀ i : Fin (P.n + 1), P.IsLogForm2 1 0
      (W.z (Fin.castSucc i) / eval₂ W.ι W.z (pderiv (Fin.last _) F)) :=
    fun i => residue K P N F W (by omega) hF hFProp (Fin.castSucc i)
  have hind : AlgebraicIndependent ℚ (fun i : Fin P.n =>
      (W.z (Fin.castSucc i.succ) / eval₂ W.ι W.z (pderiv (Fin.last _) F)) /
        (W.z (Fin.castSucc 0) / eval₂ W.ι W.z (pderiv (Fin.last _) F))) := by
    have : (fun i : Fin P.n =>
        (W.z (Fin.castSucc i.succ) / eval₂ W.ι W.z (pderiv (Fin.last _) F)) /
          (W.z (Fin.castSucc 0) / eval₂ W.ι W.z (pderiv (Fin.last _) F))) = fun i => W.z i.succ.castSucc := by
      funext i
      rw [Fin.castSucc_zero, W.z_zero, div_div_div_cancel_right₀ hD0, div_one]
    rw [this]
    exact algebraicIndependent_of_dual_derivs _ (fun j => P.shiftDerivation j) fun i j => W.dual i j
  obtain ⟨U, hU⟩ := unbounded_specialization_conductor P 1 _ (by omega) hCoordBound hind K 0
  have htc : ∀ y : Fin (P.M + 1) → K, P.truncCount2 y = 0 := by
    intro y
    obtain ⟨j, -⟩ := P.proper
    have hIndexWeightEq : P.deg j = 0 := by
      have h1 := P.homogeneous j
      rw [W.empty j] at h1
      exact h1.inj_right (isHomogeneous_one _ _) one_ne_zero
    unfold Pair.truncCount2
    rw [finsum_eq_zero_of_forall_eq_zero, zero_div]
    intro v
    simp only [finsum_eq_if, ite_eq_right_iff]
    intro hExists
    obtain ⟨b, hb⟩ := hExists j
    rw [W.empty j, hIndexWeightEq, map_one, map_one, pow_zero] at hb
    exact absurd hb (lt_irrefl _)
  have hno : ∀ φ : U.A →ₐ[ℚ] K, False := fun φ => by
    have := hU φ
    rw [htc] at this
    exact lt_irrefl _ this
  obtain ⟨e, G₀, hG₀, hG0Prop, hG0Last⟩ := points P U.A U.mapped_mem_singleton_field U.fg
  refine ⟨X 0 * eval₂ (C.comp (Int.castRingHom K)) (fun b => C (W.γ b) * X (W.e b)) G₀, ?_, ?_⟩
  · intro hdvd
    apply hG0Prop
    have hHomog := (isHomogeneous_X K (0 : Fin (P.n + 2))).mul (homogeneous_scaled_substitution (Int.castRingHom K) W.γ W.e hG₀)
    have := (W.generic2 _ _ hHomog).2 hdvd
    rw [eval₂_mul, eval₂_X, W.z_zero, one_mul, eval2_scaled_variable_substitution] at this
    rwa [aeval_def, show algebraMap ℤ P.K = W.ι.comp (Int.castRingHom K) from Subsingleton.elim _ _,
      show P.x = fun b => W.ι (W.γ b) * W.z (W.e b) from funext W.hXOneOrVar]
  · intro x hx
    rw [eval_mul, eval_X, eval_scaled_variable_substitution]
    by_cases hx0 : x 0 = 0
    · rw [hx0, zero_mul]
    set y : Fin (P.M + 1) → K := fun b => W.γ b * x (W.e b) / x 0 with hy
    have hxy : (fun b => W.γ b * x (W.e b)) = x 0 • y := by
      funext b
      simp only [hy, Pi.smul_apply, smul_eq_mul]
      field_simp
    have hy0 : y 0 = 1 := by simp [hy, W.aeval_sum_eq_zero_iff_coeffs_eq_zero, hGammaZero, hx0]
    have hPY : PreservesHomogeneousRelations P y := by
      intro d p hp hpx
      have hp' := homogeneous_scaled_substitution (algebraMap ℚ K) W.γ W.e hp
      have h1 : eval₂ W.ι W.z (eval₂ (C.comp (algebraMap ℚ K)) (fun b => C (W.γ b) * X (W.e b)) p) = 0 := by
        rw [eval2_scaled_variable_substitution, show W.ι.comp (algebraMap ℚ K) = algebraMap ℚ P.K from RingHom.ext_rat _ _,
          show (fun b => W.ι (W.γ b) * W.z (W.e b)) = P.x from funext fun b => (W.hXOneOrVar b).symm, ← aeval_def, hpx]
      obtain ⟨q, hq⟩ := (W.generic2 _ _ hp').1 h1
      have h2 := congrArg (eval x) hq
      rw [eval_mul, hx, zero_mul, eval_scaled_variable_substitution, hxy, eval2_smul_of_homogeneous4 hp] at h2
      rw [aeval_def]
      exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hx0)
    have hG0Root : aeval y G₀ = 0 := by
      by_contra hNonzero
      obtain ⟨φ, -⟩ := hG0Last K y hy0 hPY hNonzero
      exact hno φ
    rw [hxy, eval2_smul_of_homogeneous4 hG₀, ← algebraMap_int_eq, ← aeval_def, hG0Root, mul_zero, mul_zero]

end ArithmeticCore.V.importedCharts
