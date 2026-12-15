/- Reading edition
Develops local power series expansions, computes coefficients after multiplication by
exponential series, and extracts principal parts and constant remainders for a conditional
decomposition result.
-/

module

public import P.Consequences.D.DifferentialKernelExpansionStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Finset

private def mapCoefficients {M A B : Type} [CommSemiring A] [CommSemiring B] (F : A → B) (q : MvPolynomial M A) :
    MvPolynomial M B :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (F (q.coeff β))

private lemma coeff_map_coefficients {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B} (hF : F 0 = 0)
    (q : MvPolynomial M A) (β : M →₀ ℕ) : (mapCoefficients F q).coeff β = F (q.coeff β) := by
  classical
  rw [mapCoefficients, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hF]

private lemma coeff_X_pow_mul2 {M A : Type} [CommSemiring A] (q : MvPolynomial M A) (i : M) (e : ℕ)
    (β : M →₀ ℕ) : (MvPolynomial.X i ^ e * q).coeff β =
      if Finsupp.single i e ≤ β then q.coeff (β - Finsupp.single i e) else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', one_mul]

private lemma coeff_X_pow_mul_map_coefficients {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B}
    (hF : F 0 = 0) (q : MvPolynomial M A) (i : M) (e : ℕ) (β : M →₀ ℕ) :
    (MvPolynomial.X i ^ e * mapCoefficients F q).coeff β = F ((MvPolynomial.X i ^ e * q).coeff β) := by
  rw [coeff_X_pow_mul2, coeff_X_pow_mul2]
  split_ifs
  · exact coeff_map_coefficients hF _ _
  · exact hF.symm

section KernelLocalData
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} {Y : IndependentDifferentialExtension P} (𝒪 : KernelLocalData Y)

private def HasLocalExpansion (q : 𝓑.Index2 ⊕ ι) (f : Y.E) (s : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt q), 𝒪.tensorEval q ⟨f, h⟩ = s

private def localExpansion (q : 𝓑.Index2 ⊕ ι) (f : Y.E) : PowerSeries P.L := PowerSeries.mk fun t => 𝒪.coeff q t f

variable {𝒪} {q : 𝓑.Index2 ⊕ ι} {f g : Y.E} {s u : PowerSeries P.L}

private lemma has_local_expansion_of_mem (h : f ∈ 𝒪.O (𝒪.pt q)) : HasLocalExpansion 𝒪 q f (localExpansion 𝒪 q f) := by
  refine ⟨h, PowerSeries.ext fun t => ?_⟩
  simp [localExpansion, KernelLocalData.coeff, h]

private lemma HasLocalExpansion.mem5 (h : HasLocalExpansion 𝒪 q f s) : f ∈ 𝒪.O (𝒪.pt q) := h.1

private lemma HasLocalExpansion.coeff (h : HasLocalExpansion 𝒪 q f s) (t : ℕ) : 𝒪.coeff q t f = PowerSeries.coeff t s := by
  obtain ⟨hf, rfl⟩ := h
  simp [KernelLocalData.coeff, hf]

private lemma HasLocalExpansion.unique2 (h : HasLocalExpansion 𝒪 q f s) (h' : HasLocalExpansion 𝒪 q f u) : s = u := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hf', rfl⟩ := h'
  rfl

private lemma HasLocalExpansion.add (h : HasLocalExpansion 𝒪 q f s) (h' : HasLocalExpansion 𝒪 q g u) :
    HasLocalExpansion 𝒪 q (f + g) (s + u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨add_mem hf hg, by rw [← map_add]; rfl⟩

private lemma HasLocalExpansion.sub2 (h : HasLocalExpansion 𝒪 q f s) (h' : HasLocalExpansion 𝒪 q g u) :
    HasLocalExpansion 𝒪 q (f - g) (s - u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨sub_mem hf hg, by rw [← map_sub]; rfl⟩

private lemma HasLocalExpansion.mul (h : HasLocalExpansion 𝒪 q f s) (h' : HasLocalExpansion 𝒪 q g u) :
    HasLocalExpansion 𝒪 q (f * g) (s * u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨mul_mem hf hg, by rw [← map_mul]; rfl⟩

private lemma HasLocalExpansion.smul (c : P.L) (h : HasLocalExpansion 𝒪 q f s) : HasLocalExpansion 𝒪 q (c • f) (c • s) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨Subalgebra.smul_mem _ hf c, by rw [← map_smul]; rfl⟩

private lemma HasLocalExpansion.pow (h : HasLocalExpansion 𝒪 q f s) (n : ℕ) : HasLocalExpansion 𝒪 q (f ^ n) (s ^ n) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨pow_mem hf n, by rw [← map_pow]; rfl⟩

private lemma has_local_expansion_algebra_map (c : P.L) : HasLocalExpansion 𝒪 q (algebraMap P.L Y.E c) (PowerSeries.C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, by
    rw [show (⟨algebraMap P.L Y.E c, _⟩ : 𝒪.O (𝒪.pt q)) = algebraMap P.L _ c from rfl, AlgHom.commutes]; rfl⟩

private lemma has_local_expansion_zero : HasLocalExpansion 𝒪 q 0 0 := by
  simpa using has_local_expansion_algebra_map (𝒪 := 𝒪) (q := q) 0

private lemma has_local_expansion_sum {A : Type} (S : Finset A) (F : A → Y.E) (G : A → PowerSeries P.L)
    (h : ∀ a ∈ S, HasLocalExpansion 𝒪 q (F a) (G a)) : HasLocalExpansion 𝒪 q (∑ a ∈ S, F a) (∑ a ∈ S, G a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using has_local_expansion_zero
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a S)).add (ih fun b hb => h b (mem_insert_of_mem hb))

private lemma has_local_expansion_parameter : HasLocalExpansion 𝒪 q (Y.chartDisplacement q) PowerSeries.X :=
    ⟨𝒪.paramValue_mem_coord_subalgebra q, 𝒪.tensorEval_param_eq_X q⟩

private lemma local_coeff_zero (t : ℕ) : 𝒪.coeff q t 0 = 0 := by
  rw [has_local_expansion_zero.coeff, map_zero]

private lemma rat_smul_eq_cast_smul (c : ℚ) (y : Y.E) : c • y = (c : P.L) • y := by
  rw [Rat.smul_def, Algebra.smul_def, map_ratCast]

end KernelLocalData

private lemma sum_range_shift_eq_sum_range_ite {A : Type} [AddCommMonoid A] (G : ℕ → A) (k m n : ℕ) (hn : m < n) :
    ∑ j ∈ range n, (if k + 1 + j ≤ m then G (k + 1 + j) else 0) =
      ∑ a ∈ range (m + 1), if k + 1 ≤ a then G a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h1 : (range n).filter (fun j => k + 1 + j ≤ m) = range (m + 1 - (k + 1)) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have h2 : (range (m + 1)).filter (fun a => k + 1 ≤ a) = Ico (k + 1) (m + 1) := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h1, h2, Finset.sum_Ico_eq_sum_range]

private lemma coeff_factorial_weighted_shift_sum {L : Type} [Field L] (T : ℕ → PowerSeries L) (m t : ℕ) :
    PowerSeries.coeff t (∑ a ∈ range (m + 1), ((a.factorial : L)⁻¹) • (PowerSeries.X ^ (m - a) * T a)) =
      ∑ a ∈ range (m + 1),
        (a.factorial : L)⁻¹ * if m - a ≤ t then PowerSeries.coeff (t - (m - a)) (T a) else 0 := by
  simp only [map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', smul_eq_mul]

private lemma coeff_mul_C2 {M L : Type} [CommSemiring L] (q : MvPolynomial M L) (a : L) (β : M →₀ ℕ) :
    (q * MvPolynomial.C a).coeff β = q.coeff β * a := by
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private lemma coeff_mul_exp_monomial {M L : Type} [Field L] [CharZero L] (Φ : PowerSeries (MvPolynomial M L)) (i : M)
    (e m : ℕ) (β : M →₀ ℕ) : (PowerSeries.coeff m (Φ * expMonomial (MvPolynomial.X i) e)).coeff β =
      if e ≤ m then (e.factorial : L)⁻¹ * (MvPolynomial.X i ^ e * PowerSeries.coeff (m - e) Φ).coeff β else 0 := by
  rw [expMonomial, PowerSeries.monomial_eq_C_mul_X_pow, ← mul_assoc, mul_comm, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [PowerSeries.coeff_mul_C, mul_comm, smul_mul_assoc, MvPolynomial.coeff_smul, Rat.smul_def]
    push_cast
    rfl
  · simp

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι M : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} {Y : IndependentDifferentialExtension P} {𝒪 : KernelLocalData Y}

private lemma coeff_exp_mul_series (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (i : M) (w : Y.E)
    (h : ψ = expSeries2 (MvPolynomial.X i * MvPolynomial.C w) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    (PowerSeries.coeff m ψ).coeff β = ∑ a ∈ range (m + 1),
      ((a.factorial : ℚ)⁻¹) • (w ^ a * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
  rw [h, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [expSeries2, PowerSeries.coeff_mk, smul_mul_assoc, MvPolynomial.coeff_smul, mul_pow, ← MvPolynomial.C_pow,
    mul_comm (MvPolynomial.X i ^ a), mul_assoc, MvPolynomial.coeff_C_mul]

private lemma local_expansion_cleared_exp_coeff (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (q : 𝓑.Index2 ⊕ ι) (i : M)
    (hFiltrationRelation : ∀ m β, (PowerSeries.coeff m Ξ).coeff β ∈ 𝒪.O (𝒪.pt q))
    (h : ψ = expSeries2 (MvPolynomial.X i * MvPolynomial.C (Y.chartDisplacement q)⁻¹) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    HasLocalExpansion 𝒪 q (Y.chartDisplacement q ^ m * (PowerSeries.coeff m ψ).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        localExpansion 𝒪 q ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β))) := by
  rw [coeff_exp_mul_series ψ Ξ i _ h, Finset.mul_sum]
  refine has_local_expansion_sum _ _ _ fun a ha => ?_
  have ha' : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hmem : (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β ∈ 𝒪.O (𝒪.pt q) := by
    rw [coeff_X_pow_mul2]
    split_ifs
    exacts [hFiltrationRelation _ _, zero_mem _]
  have e : Y.chartDisplacement q ^ m * (((a.factorial : ℚ)⁻¹) • ((Y.chartDisplacement q)⁻¹ ^ a *
      (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β)) = ((a.factorial : P.L)⁻¹) •
        (Y.chartDisplacement q ^ (m - a) * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
    rw [rat_smul_eq_cast_smul, mul_smul_comm, pow_sub₀ _ (𝒪.paramValue_ne_zero q) ha', inv_pow, mul_assoc]
    push_cast
    rfl
  rw [e]
  exact ((has_local_expansion_parameter.pow _).mul (has_local_expansion_of_mem hmem)).smul _

end Expansion

section ScaledLevelEstimates
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : IntegralBasisData k K} {ι : Type} [DecidableEq ι]
  {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ ι)} {Y : IndependentDifferentialExtension P}

private def principalPartCoeff (𝒪 : KernelLocalData Y) (l : ι) (m n : ℕ) (f : Y.E) : P.L :=
  if n < m then 𝒪.coeff (.inr l) (m - 1 - n) (Y.chartDisplacement (.inr l) ^ m * f) else 0

open Classical in
private def constantRemainder (𝒪 : KernelLocalData Y) (I : Finset ι) (m : ℕ) (f : Y.E) : P.L :=
  if h : f ≠ 0 ∧ ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, principalPartCoeff 𝒪 l m n f • Y.normalizedKernelTaylorCoeff l n
  then h.2.choose else 0

variable {𝒪 : KernelLocalData Y}

private lemma principal_part_coeff_zero (l : ι) (m n : ℕ) : principalPartCoeff 𝒪 l m n 0 = 0 := by
  simp [principalPartCoeff, local_coeff_zero]

private lemma constant_remainder_zero (I : Finset ι) (m : ℕ) : constantRemainder 𝒪 I m 0 = 0 := by
  simp [constantRemainder]

private lemma eq_constant_add_principal_parts (I : Finset ι) (m : ℕ) (f : Y.E)
    (h : ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, principalPartCoeff 𝒪 l m n f • Y.normalizedKernelTaylorCoeff l n) :
    f = algebraMap P.L Y.E (constantRemainder 𝒪 I m f) +
      ∑ l ∈ I, ∑ n ∈ range m, principalPartCoeff 𝒪 l m n f • Y.normalizedKernelTaylorCoeff l n := by
  by_cases hf : f = 0
  · subst hf
    simp [constant_remainder_zero, principal_part_coeff_zero]
  · rw [constantRemainder, dif_pos ⟨hf, h⟩]
    exact h.choose_spec

end ScaledLevelEstimates


theorem principal_part_decomposition_reduction : ExpansionFromLocalSeries := by
  intro hP4 hBTau k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  classical
  obtain ⟨hoff, hq, hx⟩ := hBTau k K 𝓑 ι M P Y 𝒪 p
  obtain ⟨hrp, -, -, hSpan⟩ := hP4 k K 𝓑 ι P Y 𝒪
  choose Ξ hValNe8 hFiltrationRelation using hx
  have hS : ∀ i m β, HasLocalExpansion 𝒪 (.inr (p i)) (Y.chartDisplacement (.inr (p i)) ^ m * (PowerSeries.coeff m
      (Y.kernelSeries p)).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        localExpansion 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) :=
    fun i m β => local_expansion_cleared_exp_coeff _ _ _ i (hValNe8 i) (hFiltrationRelation i) m β
  have hExp : ∀ m β, (PowerSeries.coeff m (Y.kernelSeries p)).coeff β =
      algebraMap P.L Y.E (constantRemainder 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.kernelSeries p)).coeff β)) +
        ∑ l, ∑ n ∈ range m, principalPartCoeff 𝒪 (p l) m n ((PowerSeries.coeff m (Y.kernelSeries p)).coeff β) •
          Y.normalizedKernelTaylorCoeff (p l) n := by
    intro m β
    have := eq_constant_add_principal_parts (𝒪 := 𝒪) (univ.map p) m ((PowerSeries.coeff m (Y.kernelSeries p)).coeff β) ?_
    · rwa [sum_map] at this
    obtain ⟨c, hc⟩ := hSpan (univ.map p) m _
      (fun v hWitness => hoff m β v (fun j h => hWitness ⟨_, h.symm⟩) (fun i h => hWitness ⟨_, h.symm⟩)) (hq m β)
      (fun i hi => hoff m β _ (fun j h => by simpa using 𝒪.pt.injective h)
        (fun i' h => hi (by rw [Sum.inr.inj (𝒪.pt.injective h)]; exact mem_map_of_mem _ (mem_univ _))))
      (fun i hi => by obtain ⟨i', -, rfl⟩ := mem_map.mp hi; exact (hS i' m β).mem5)
    refine ⟨c, hc.trans ?_⟩
    congr 1
    refine sum_congr rfl fun l _ => sum_congr rfl fun n hn => ?_
    simp [principalPartCoeff, mem_range.mp hn]
  obtain ⟨κ, hκ⟩ : ∃ κ : PowerSeries (MvPolynomial M P.L), ∀ m β, (PowerSeries.coeff m κ).coeff β =
      constantRemainder 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.kernelSeries p)).coeff β) :=
    ⟨PowerSeries.mk fun m => mapCoefficients (constantRemainder 𝒪 (univ.map p) m) (PowerSeries.coeff m (Y.kernelSeries p)),
      fun m β => by rw [PowerSeries.coeff_mk, coeff_map_coefficients (constant_remainder_zero _ _)]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ l n m β,
      (PowerSeries.coeff m (γ l n)).coeff β = principalPartCoeff 𝒪 (p l) m n ((PowerSeries.coeff m (Y.kernelSeries p)).coeff β) :=
    ⟨fun l n => PowerSeries.mk fun m => mapCoefficients (principalPartCoeff 𝒪 (p l) m n) (PowerSeries.coeff m (Y.kernelSeries p)),
      fun l n m β => by rw [PowerSeries.coeff_mk, coeff_map_coefficients (principal_part_coeff_zero _ _ _)]⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ i j m e β,
      (MvPolynomial.X i ^ e * PowerSeries.coeff m (χ i j)).coeff β =
        𝒪.coeff (.inr (p i)) j ((MvPolynomial.X i ^ e * PowerSeries.coeff m (Ξ i)).coeff β) :=
    ⟨fun i j => PowerSeries.mk fun m => mapCoefficients (𝒪.coeff (.inr (p i)) j) (PowerSeries.coeff m (Ξ i)),
      fun i j m e β => by rw [PowerSeries.coeff_mk, coeff_X_pow_mul_map_coefficients (local_coeff_zero _)]⟩
  refine ⟨κ, γ, χ, ⟨fun l n => ?_, fun m β => ?_⟩, ⟨?_, fun n i k => ?_, fun n i j => ?_⟩⟩
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    ext β
    rw [hγ, principalPartCoeff, if_neg (by omega)]
    simp
  · simp only [hκ, hγ]
    exact hExp m β
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h0 : PowerSeries.coeff 0 (Y.kernelSeries p) = 1 := by simp [IndependentDifferentialExtension.kernelSeries, frobeniusRootMatrix]
    have hc : constantRemainder 𝒪 (univ.map p) 0 1 = 1 := by
      have h1 := eq_constant_add_principal_parts (𝒪 := 𝒪) (univ.map p) 0 1 ⟨1, by simp⟩
      simp only [range_zero, sum_empty, sum_const_zero, add_zero] at h1
      exact (algebraMap P.L Y.E).injective (by rw [← h1, map_one])
    ext β
    rw [hκ, h0, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    split_ifs
    · exact hc
    · exact constant_remainder_zero _ _
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    rw [hγ, map_sum, MvPolynomial.coeff_sum]
    simp only [coeff_mul_exp_monomial, hχ]
    refine Eq.trans ?_ ((sum_range_shift_eq_sum_range_ite (fun a => ((a.factorial : P.L)⁻¹) * 𝒪.coeff (.inr (p i)) (a - (k + 1))
      ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β)) k m n hm).symm.trans
        (sum_congr rfl fun j _ => by simp only [Nat.add_sub_cancel_left]))
    unfold principalPartCoeff
    split_ifs with hkm2
    · rw [(hS i m β).coeff, coeff_factorial_weighted_shift_sum]
      refine sum_congr rfl fun a ha => ?_
      have ha' := mem_range.mp ha
      split_ifs with h1 h2 h2
      · rw [localExpansion, PowerSeries.coeff_mk, show m - 1 - k - (m - a) = a - (k + 1) by omega]
      · omega
      · omega
      · simp
    · exact (sum_eq_zero fun a ha => if_neg (by have := mem_range.mp ha; omega)).symm
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    have hUnitBound : ((PowerSeries.coeff m) (if j = 0 then κ else 0)).coeff β =
        if j = 0 then constantRemainder 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.kernelSeries p)).coeff β) else 0 := by
      split_ifs
      · exact hκ m β
      · simp
    rw [map_add, MvPolynomial.coeff_add, hUnitBound, map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
    simp only [map_sum, MvPolynomial.coeff_sum, PowerSeries.coeff_mul_C, coeff_mul_C2, hγ, coeff_mul_exp_monomial, hχ]
    set f := (PowerSeries.coeff m (Y.kernelSeries p)).coeff β with hF4
    set c := constantRemainder 𝒪 (univ.map p) m f with hcEq
    set z := Y.chartDisplacement (.inr (p i)) with hzDef
    have hG : ∀ l k, k ∉ range m → principalPartCoeff 𝒪 (p l) m k f = 0 := fun l k hk => by
      rw [principalPartCoeff, if_neg (by simpa using hk)]
    have hsub : range m ⊆ range n := fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) hm.le)
    have hsum : ∀ l, ∑ k ∈ range n, principalPartCoeff 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
        (Y.regularKernelPart (p l) k (p i)) = ∑ k ∈ range m, principalPartCoeff 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
          (Y.regularKernelPart (p l) k (p i)) := fun l =>
      (sum_subset hsub fun k _ hk => by rw [hG l k hk, zero_mul]).symm
    simp only [hsum]
    rw [← sum_filter, show (range n).filter (fun e => e ≤ m) = range (m + 1) by
      ext e; simp only [mem_filter, mem_range]; omega]
    have hg := (has_local_expansion_algebra_map (𝒪 := 𝒪) (q := .inr (p i)) c).add (has_local_expansion_sum univ
      (fun l => ∑ k ∈ range m, principalPartCoeff 𝒪 (p l) m k f • Y.regularKernelPart (p l) k (p i)) _
      fun l _ => has_local_expansion_sum _ _ _ fun k _ => (has_local_expansion_of_mem (hrp _ _ _)).smul
          (principalPartCoeff 𝒪 (p l) m k f))
    have hgf : algebraMap P.L Y.E c + ∑ l, ∑ k ∈ range m, principalPartCoeff 𝒪 (p l) m k f •
        Y.regularKernelPart (p l) k (p i) = f - ∑ k ∈ range m, principalPartCoeff 𝒪 (p i) m k f • z⁻¹ ^ (k + 1) := by
      have hf := hExp m β
      rw [← hF4] at hf
      simp only [IndependentDifferentialExtension.regularKernelPart, smul_sub, sum_sub_distrib, smul_ite, smul_zero, p.injective.eq_iff]
      simp only [Finset.sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq', mem_univ, ite_true, ← hzDef]
      linear_combination -hf
    have hGoodAll : HasLocalExpansion 𝒪 (.inr (p i)) (z ^ m * (f - ∑ k ∈ range m, principalPartCoeff 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)))
        ((∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
          localExpansion 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) -
          ∑ k ∈ range m, principalPartCoeff 𝒪 (p i) m k f • PowerSeries.X ^ (m - 1 - k)) := by
      have e : z ^ m * (f - ∑ k ∈ range m, principalPartCoeff 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)) =
          z ^ m * f - ∑ k ∈ range m, principalPartCoeff 𝒪 (p i) m k f • z ^ (m - 1 - k) := by
        rw [mul_sub, mul_sum]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        have hk' := mem_range.mp hk
        rw [mul_smul_comm, inv_pow, ← pow_sub₀ _ (𝒪.paramValue_ne_zero _) (by omega : k + 1 ≤ m),
          show m - (k + 1) = m - 1 - k by omega]
      rw [e]
      exact (hS i m β).sub2 (has_local_expansion_sum _ _ _ fun k _ => (has_local_expansion_parameter.pow _).smul _)
    rw [← hgf] at hGoodAll
    have key := congrArg (PowerSeries.coeff (j + m)) (((has_local_expansion_parameter.pow m).mul hg).unique2 hGoodAll)
    have hZero : PowerSeries.coeff (j + m) (∑ k ∈ range m, principalPartCoeff 𝒪 (p i) m k f •
        (PowerSeries.X : PowerSeries P.L) ^ (m - 1 - k)) = 0 := by
      rw [map_sum]
      exact sum_eq_zero fun k hk => by
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, if_neg (by have := mem_range.mp hk; omega), smul_zero]
    rw [PowerSeries.coeff_X_pow_mul, map_sub, hZero, sub_zero, coeff_factorial_weighted_shift_sum, map_add, PowerSeries.coeff_C] at key
    simp only [map_sum, PowerSeries.coeff_smul, localExpansion, PowerSeries.coeff_mk, smul_eq_mul] at key
    rw [key]
    refine sum_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    rw [if_pos (by omega), show j + m - (m - a) = j + a by omega]

end ArithmeticResults.Curves2
