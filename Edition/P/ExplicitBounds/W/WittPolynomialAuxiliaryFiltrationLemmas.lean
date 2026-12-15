/- Reading edition
Builds a coefficientwise filtration on polynomial rings and proves weight, homogeneity and
Witt multiplication lemmas, then states a binary homogeneous form lemma and assembles the
signed minor reduction from given hypotheses.
-/

import P.ExplicitBounds.W.WittMinorsAndBinaryExtraction
import P.ExplicitBounds.W.WittTeichmullerPowerCongruence
import P.CoordinateModels.R.ReindexingAndWeightFiltrations
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Filtration
variable {σ S : Type} [CommRing S]

private def coeffwiseFiltration (Φ : WittAuxiliary.Filtration2 S) : WittAuxiliary.Filtration2 (MvPolynomial σ S) where
  F x :=
    { carrier := {f | ∀ β, f.coeff β ∈ Φ.F x}
      zero_mem' := fun β => by rw [MvPolynomial.coeff_zero]; exact zero_mem _
      add_mem' := fun hf hg β => by rw [MvPolynomial.coeff_add]; exact add_mem (hf β) (hg β)
      neg_mem' := fun hf β => by rw [coeff_neg]; exact neg_mem (hf β) }
  one := fun β => by
    classical
    rw [coeff_one]
    split_ifs
    exacts [Φ.one, zero_mem _]
  mul := fun hf hg β => by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => Φ.mul (hf _) (hg _)

private theorem coeffwiseFiltration_monotone {Φ : WittAuxiliary.Filtration2 S} (hm : Monotone Φ.F) :
    Monotone (coeffwiseFiltration (σ := σ)
    Φ).F :=
  fun _ _ h _ hf β => hm h (hf β)

private theorem hasWittDegreeBound_map {p : ℕ} [Fact p.Prime] {Φ : WittAuxiliary.Filtration2 S} {γ : ℤ} {m : ℕ} {a : WittVector p
    S}
    (ha : WittAuxiliary.HasWittDegreeBound Φ γ m a) : WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (σ :=
        σ) Φ) γ m (WittVector.map (C : S →+*
        MvPolynomial σ S) a) :=
  fun j hj β => by
    classical
    rw [WittVector.map_coeff, coeff_C]
    split_ifs
    exacts [ha j hj, zero_mem _]
end Filtration

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem indexWeight_mapDomain_pair {N m : ℕ} (j₁ j₂ : Fin N) (I : WittMultiIndex fun _ : Fin 2 => m +
    1) :
    indexWeight p 1 (Finsupp.mapDomain (binaryWittIndexMap m j₁ j₂) I) = indexWeight p 1 I := by
  unfold indexWeight
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by
      simp [add_smul])]
  rfl

private theorem weightAtMost_mono {ι : Type} {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤
    γ') : weightAtMost p dep K 1 γ ≤ weightAtMost p dep K 1 γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem weightAtMost_mul_le2 {ι : Type} {dep : ι → ℕ} (γ γ' : ℝ) :
    weightAtMost p dep K 1 γ * weightAtMost p dep K 1 γ' ≤ weightAtMost p dep K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weightAtMost ha hb

private theorem aeval_linear_isHomogeneous {σ τ : Type} {h : MvPolynomial σ K} {δ : ℕ} (hh :
    h.IsHomogeneous δ)
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).IsHomogeneous 1) : (aeval g h).IsHomogeneous δ := by
  rw [h.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  have hIndexWeightEq : ∑ i ∈ d.support, 1 * d i = δ := by
    have := hh (mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have h1 := (isHomogeneous_C (σ := τ) (h.coeff d)).mul
    (IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => 1 * d i) fun i _ => (hg i).pow (d
        i))
  rw [zero_add, hIndexWeightEq] at h1
  simpa [algebraMap_eq] using h1
end Lemmas


section WittLiftSection
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

omit [Fact (Nat.Prime p)] in
private theorem ev_frobeniusLift2 {ι S : Type} [CommRing S] [Algebra K S] {m : ℕ} (u : CoordinateFamily p ι S) (h :
    MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) u (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K h) = aeval (fun l => (u l).coeff 0 ^
        p ^ m) h := by
  rw [wittFrobeniusSubstitution, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f h) (funext fun l => ?_)
  have e : (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : ι
      => m + 1) := by
    simp [wittVariables]
    rfl
  rw [map_pow, e, Nat.add_sub_cancel]
  exact congrArg (· ^ p ^ m) (ev_X (K := K) u _)

private theorem mul_coeff_eq_of_coeff_eq {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R} (c
    : WittVector p R)
    (h : ∀ j < n, a.coeff j = b.coeff j) {k : ℕ} (hk : k < n) : (a * c).coeff k = (b *
        c).coeff k := by
  have ht : WittVector.truncate n a = WittVector.truncate n b := by
    ext i
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2
  have h2 : WittVector.truncate n (a * c) = WittVector.truncate n (b * c) := by
      rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun x => TruncatedWittVector.coeff (⟨k, hk⟩ : Fin n) x) h2
  simpa only [WittVector.coeff_truncate] using h3
end WittLiftSection

def FrobeniusHomogeneousInDerivIdeal : Prop :=
  ∀ (m N₁ p : ℕ) [Fact p.Prime], (N₁ + 2 * m + 4) ^ (4 * m + 2) < p → ∀ (K : Type) [Field K]
    [CharP K p] (Q : CoordPolynomial K fun _ : Fin 2 => m + 1) (γ : ℝ), Q ≠ 0 → Q ∈ exactWeight p _ K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧
        δ ≤ (N₁ + 2 * m + 4) ^ (4 * m + 2) ∧ wittFrobeniusSubstitution p _ K h ∈ derivativeIdeal p (4 * m + 3) Q

theorem binary_reduction_assembly (hTransfer21 : FrobeniusHomogeneousInDerivIdeal) (hC :
    WittLinearCombinationInterpolation) (hR : SignedWittMinorProperties) (hE :
    BinaryCoefficientDerivativeIdentity) (hI :
    BinaryCoefficientWeightProperties) : SignedMinorReductionStatement := by
  intro p _ K _ _ _ ι _ _ N m degreeBound y hN hy hp P₀ γ hP0 hGammaAux hγ hGammaBound hNN j₁ j₂ hj
  have hWeightFiltrationMono : Monotone (weightFiltration p (fun _ : ι => m + 1) K (m + 1)
      Finset.univ).F := SevenSlotEmbedding.filtration_mono
  obtain ⟨huni, hReductionBound, hFrob, hReductionSpec⟩ := hR p K ι N m y hN hy
  choose! c hEntryDegree entry_eq_ite hc0 using fun j (h : j ≠ j₁) => hReductionSpec j₁ j h
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set ξ := signedWittMinor p K m y j₁ with hξ
  set t := ξ.coeff 0 with ht
  set xiAux := approxInverse p (m + 1) ξ with hXi5
  let s : Fin N → WittVector p (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) (CoordPolynomial K fun _ : ι => m +
      1)) :=
    wittVariables p (fun _ : Fin N => m + 1) (CoordPolynomial K fun _ : ι => m + 1)
  let otherIndices := Finset.univ.filter fun j : Fin N => j ≠ j₁ ∧ j ≠ j₂
  let constantLift : WittVector p (CoordPolynomial K fun _ : ι => m + 1) →+*
      WittVector p (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) (CoordPolynomial K fun _ : ι => m +
          1)) := WittVector.map C
  let a : Fin (N - 1) → WittVector p (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) (CoordPolynomial K fun _ : ι =>
      m + 1)) :=
    fun b => constantLift (c j₂ b) + ∑ j ∈ otherIndices, constantLift xiAux * s j * constantLift (c j b)
  let z := polynomialLinearCombinationFamily p K (CoordIndex fun _ : Fin N => m + 1) m N y a
  have hz : ∀ i, z i = constantLift (∑ b, c j₂ b * wittVariables p (fun _ : ι => m + 1) K (y b i)) +
      ∑ j ∈ otherIndices, constantLift xiAux * s j * constantLift (∑ b, c j b * wittVariables p (fun _ : ι => m + 1) K (y b i)) := by
    intro i
    simp only [z, polynomialLinearCombinationFamily, a, constantLift, map_sum, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
  have hOtherIndicesNe : ∀ j ∈ otherIndices, j ≠ j₁ ∧ j ≠ j₂ := fun j hj => (Finset.mem_filter.1 hj).2
  have hZSecondEq : z j₂ = constantLift ξ := by
    rw [hz, entry_eq_ite j₂ hj.symm j₂ hj.symm, if_pos rfl, Finset.sum_eq_zero fun j hjMem => ?_, add_zero]
    rw [entry_eq_ite j (hOtherIndicesNe j hjMem).1 j₂ hj.symm, if_neg (Ne.symm (hOtherIndicesNe j hjMem).2), map_zero, mul_zero]
  have hZOtherEq : ∀ i, i ≠ j₁ → i ≠ j₂ → z i = constantLift (ξ * xiAux) * s i := by
    intro i hi1 hiNeSecond
    rw [hz, entry_eq_ite j₂ hj.symm i hi1, if_neg hiNeSecond, map_zero, zero_add, Finset.sum_eq_single i]
    · rw [entry_eq_ite i hi1 i hi1, if_pos rfl, map_mul]
      ring
    · intro j hjMem hji
      rw [entry_eq_ite j (hOtherIndicesNe j hjMem).1 i hi1, if_neg (Ne.symm hji), map_zero, mul_zero]
    · intro hiNotMem
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1, hiNeSecond⟩) hiNotMem
  have hs : ∀ v : CoordIndex (fun _ : Fin N => m + 1), (s v.1.1).coeff v.1.2 = X v := by
    intro v
    simp only [s, wittVariables, WittVector.coeff_mk, dif_pos v.2] <;> rfl
  have hOtherCoordSpec : ∀ v : CoordIndex (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v := by
    intro v h1 h2
    rw [hZOtherEq _ h1 h2]
    simp only [constantLift]
    rw [mul_coeff_eq_of_coeff_eq (b := WittVector.map C (WittVector.teichmuller p t ^ (m + 1))) _
        (fun j hj => ?_) v.2]
    · rw [map_pow, WittVector.map_teichmuller, ← map_pow (WittVector.teichmuller p),
        WittAuxiliary.teichmuller_mul_coeff2, hs,
        ← map_pow, ← map_pow, ← pow_mul]
    · rw [WittVector.map_coeff, WittVector.map_coeff]
      exact congrArg C (mul_factor_coeff_eq_teichmuller_pow p _ (m + 1) ξ j hj)
  have hConstantCoeffLift : ∀ x, WittVector.map constantCoeff (constantLift x) = x := by
    intro x
    ext n
    simp [constantLift, WittVector.map_coeff]
  have hs0 : ∀ j, WittVector.map constantCoeff (s j) = 0 := by
    intro j
    refine WittVector.ext fun n => ?_
    simp only [s, wittVariables, WittVector.map_coeff, WittVector.coeff_mk, WittVector.zero_coeff]
    split_ifs
    · exact constantCoeff_X (R := CoordPolynomial K fun _ : ι => m + 1) _
    · exact map_zero _
  have hZFirstConstantCoeff : WittVector.map constantCoeff (z j₁) = ∑ b, c j₂ b * wittVariables p (fun _ : ι => m + 1) K (y
      b j₁) := by
    rw [hz, map_add, hConstantCoeffLift, map_sum]
    simp only [map_mul, hConstantCoeffLift, hs0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hFirstReductionBound := hReductionBound j₁
  have htMemFiltration : t ∈ (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F ((N - 1 : ℕ) : ℤ) := by
    simpa using hFirstReductionBound 0 (Nat.zero_le _)
  have hWittDegreeBound : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι =>
      m + 1) K (m + 1) Finset.univ) ((m : ℤ) * ((N - 1 :
      ℕ) : ℤ)) m xiAux := by
    rw [hXi5, approxInverse]
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun i hi => ?_
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have h1 := (WittAuxiliary.HasWittDegreeBound.teichmuller2 (p := p) (m := m) htMemFiltration).pow (m + 1 - 1 - i)
    have hsub : WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (ξ - WittVector.teichmuller p t) := by
      rw [sub_eq_add_neg]
      exact hFirstReductionBound.add (WittAuxiliary.HasWittDegreeBound.teichmuller2 htMemFiltration).neg2
    have h2 := hsub.neg2.pow i
    have e : (m + 1 - 1 - i : ℕ) + i = m := by omega
    exact (h1.mul h2).of_eq2 (by rw [← add_mul, ← Nat.cast_add, e])
  have hEachWittDegreeBound : ∀ j, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (σ := CoordIndex fun _ : Fin N => m + 1)
      (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) 0 m (s j) := by
    have hX1 : ∀ (v : CoordIndex fun _ : Fin N => m + 1) (β : WittMultiIndex fun _ : Fin N => m + 1),
        (X v : MvPolynomial (CoordIndex fun _ : Fin N => m + 1) (CoordPolynomial K fun _ : ι => m + 1)).coeff β ∈
          (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F 0 := by
      classical
      intro v β
      rw [coeff_X']
      split_ifs
      · exact (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).one
      · exact zero_mem _
    intro j k _
    show ∀ β, _
    intro β
    simp only [s, wittVariables, WittVector.coeff_mk]
    split_ifs with hk
    · simpa using hX1 ⟨(j, k), hk⟩ β
    · simp
  have haI : ∀ b, WittAuxiliary.HasWittDegreeBound (coeffwiseFiltration (σ := CoordIndex fun _ : Fin N => m + 1)
      (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ)) (((m + 1) * (N - 1) : ℕ) : ℤ) m (a
          b) := by
    intro b
    have hm' := coeffwiseFiltration_monotone (σ := CoordIndex fun _ : Fin N => m + 1) hWeightFiltrationMono
    refine WittAuxiliary.HasWittDegreeBound.add ?_ (WittAuxiliary.HasWittDegreeBound.sum2 fun j hjMem => ?_)
    · have h0 : (0 : ℤ) ≤ ((N - 1 : ℕ) : ℤ) := by positivity
      have h1 : (0 : ℤ) ≤ (m : ℤ) := by positivity
      exact (hasWittDegreeBound_map (hEntryDegree j₂ hj.symm b)).mono hm' (by push_cast; nlinarith)
    · exact (((hasWittDegreeBound_map hWittDegreeBound).mul (hEachWittDegreeBound j)).mul (hasWittDegreeBound_map
        (hEntryDegree j (hOtherIndicesNe j hjMem).1 b))).of_eq2 (by
        push_cast; ring)
  obtain ⟨hInputAux, hex⟩ := hI p K N m j₁ j₂ hj P₀
  obtain ⟨b₀, hbSpec, hbDegree, hPb⟩ := hex hP0
  set w := slotWeight2 m j₁ j₂ p b₀ with hw
  set reducedPolynomial := binaryCoefficient m j₁ j₂ K b₀ P₀ with hxDef2
  let u : Fin 2 → WittVector p (CoordPolynomial K fun _ : ι => m + 1) := ![∑ b, c j₂ b * wittVariables p (fun _ : ι => m +
      1) K (y b j₁), ξ]
  have hK1 : ∀ I₂ : WittMultiIndex fun _ : Fin 2 => m + 1, indexWeight p 1 I₂ ≤ 4 * m + 3 →
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ reducedPolynomial) ∈
        hGammaBound * weightAtMost p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ) := by
    intro I₂ hI₂
    have key := hE p K (CoordPolynomial K fun _ : ι => m + 1) N m j₁ j₂ hj P₀ b₀ hbSpec hbDegree u t z (by
        simpa [u] using hZFirstConstantCoeff)
      (by simpa [u, constantLift] using hZSecondEq) hOtherCoordSpec I₂
    rw [← hw, ← hxDef2] at key
    rw [← key]
    refine hC p K ι N m y _ γ hGammaBound ?_ ?_ (CoordIndex fun _ : Fin N => m + 1) ((m + 1) * (N - 1)) a
      (fun b j hj β => haI b j hj β) b₀
    · have h1 := diff_mem_weight_eq (ω := 1) (Finsupp.mapDomain (binaryWittIndexMap m j₁ j₂) I₂) hGammaAux
      refine mem_weightAtMost_iff.2 fun a' ha' => ?_
      rw [mem_exactWeight_iff.1 h1 a' ha']
      have := indexWeight_nonneg (p := p) (ω := (1 : Fin N → ℝ)) (fun _ => zero_le_one) (Finsupp.mapDomain
          (binaryWittIndexMap m j₁ j₂) I₂)
      linarith
    · intro a'
      exact hNN a' _ (by rw [indexWeight_mapDomain_pair]; exact hI₂)
  have hγ' := hInputAux b₀ γ hbSpec hGammaAux
  rw [← hw, ← hxDef2] at hγ'
  have hpRealPos : (0 : ℝ) < p := by exact_mod_cast hp0
  have hpne : (p : ℝ) ≠ 0 := hpRealPos.ne'
  have hGammaSubNonneg : 0 ≤ γ - (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by
    obtain ⟨a', ha'⟩ := MvPolynomial.support_nonempty.2 hPb
    rw [← mem_exactWeight_iff.1 hγ' a' ha']
    exact indexWeight_nonneg (fun _ => zero_le_one) a'
  have hw0 : (0 : ℝ) ≤ (w : ℝ) * p / (p : ℝ) ^ (m + 1) := by positivity
  obtain ⟨h₀, δ₀, hh₀, hPolyAux, hδ₀, hLocalSpec⟩ :=
    hTransfer21 m degreeBound p ((Nat.le_add_right _ _).trans_lt hp) K reducedPolynomial _ hPb hγ' (by linarith)
  have hgr := mem_span_derivative_products hγ' (homogeneous_lift_exactWeight (fun _ => Nat.le_add_left 1 m) hPolyAux) hLocalSpec
  have hu : ∀ l, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N : ℕ) : ℤ) m (u
      l) := by
    intro l
    fin_cases l
    · show WittAuxiliary.HasWittDegreeBound _ ((N : ℕ) : ℤ) m (∑ b, c j₂ b * wittVariables p (fun _ : ι => m + 1) K (y b j₁))
      exact WittAuxiliary.HasWittDegreeBound.sum2 fun b _ => ((hEntryDegree j₂ hj.symm b).mul (huni _)).of_eq2
        (show ((N - 1 : ℕ) : ℤ) + 1 = ((N : ℕ) : ℤ) by omega)
    · show WittAuxiliary.HasWittDegreeBound _ ((N : ℕ) : ℤ) m ξ
      exact hFirstReductionBound.mono hWeightFiltrationMono (show ((N - 1 : ℕ) : ℤ) ≤ ((N : ℕ) : ℤ) by omega)
  have hScaledFrobEval : t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (wittFrobeniusSubstitution p (fun _ : Fin 2 => m + 1)
      K h₀) ∈
      hGammaBound * weightAtMost p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀) := by
    have hsub : Submodule.span K {x | ∃ I : WittMultiIndex fun _ : Fin 2 => m + 1, indexWeight p 1 I ≤ 4 * m + 3 ∧
        ∃ A ∈ weightAtMost p (fun _ : Fin 2 => m + 1) K 1 δ₀, x = D p K I reducedPolynomial * A} ≤
        Submodule.comap ((LinearMap.mulLeft K (t ^ ((m + 1) * w))).comp (ev K (fun _ : Fin 2 => m
            + 1) u).toLinearMap)
          (hGammaBound * weightAtMost p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I₂, hI₂, A, hA, rfl⟩
      show t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (D p K I₂ reducedPolynomial * A) ∈
        hGammaBound * weightAtMost p (fun _ : ι => m + 1) K 1 (((m + 1) * (N - 1) : ℕ) * γ + (N : ℝ) * δ₀)
      rw [map_mul, ← mul_assoc]
      have h1 := hK1 I₂ hI₂
      have h2 : ev K (fun _ : Fin 2 => m + 1) u A ∈ weightAtMost p (fun _ : ι => m + 1) K 1 ((N : ℕ) * (δ₀
          : ℝ)) :=
        SevenSlotEmbedding.ev_mem_degreeSubmodule (fun _ => le_rfl) hu hA
      have h3 := Submodule.mul_mem_mul h1 h2
      rw [mul_assoc] at h3
      exact (Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (weightAtMost_mul_le2 _ _ hb)) h3
    exact hsub hgr
  have hFrobEvalEq : ev K (fun _ : Fin 2 => m + 1) u (wittFrobeniusSubstitution p (fun _ : Fin 2 => m + 1) K h₀) =
      aeval ![-wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly K y j₂),
          wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly K y
          j₁)] h₀ := by
    rw [ev_frobeniusLift2]
    refine congrArg (fun f => aeval f h₀) (funext fun l => ?_)
    fin_cases l
    · show (∑ b, c j₂ b * wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 ^ p ^ m =
        -wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly K y j₂)
      rw [hc0 j₂ hj.symm, hFrob j₂, neg_pow, neg_one_pow_char_pow, neg_one_mul]
    · show ξ.coeff 0 ^ p ^ m = wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly K y j₁)
      rw [hFrob j₁]
  have hP : 0 < p ^ m := pow_pos hp0 m
  have hdm := Nat.div_add_mod ((m + 1) * w + p ^ m - 1) (p ^ m)
  have hRemainderLt := Nat.mod_lt ((m + 1) * w + p ^ m - 1) hP
  set E := ((m + 1) * w + p ^ m - 1) / p ^ m with hDiff2
  have hwUpper : w ≤ degreeBound * p ^ m := by
    have hPowPos8 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hpRealPos m
    have e : (w : ℝ) * p / (p : ℝ) ^ (m + 1) = w / (p : ℝ) ^ m := by
      rw [pow_succ]
      field_simp
    have h1 : (w : ℝ) / (p : ℝ) ^ m ≤ degreeBound := by linarith
    rw [div_le_iff₀ hPowPos8] at h1
    exact_mod_cast h1
  have hScaledWUpper : (m + 1) * w ≤ (m + 1) * (degreeBound * p ^ m) := Nat.mul_le_mul_left _ hwUpper
  have hExpBounds : (m + 1) * w ≤ p ^ m * E ∧ p ^ m * E - (m + 1) * w < p ^ m ∧ E ≤ (m + 1) * degreeBound := by
    have e : p ^ m * ((m + 1) * degreeBound + 1) = (m + 1) * (degreeBound * p ^ m) + p ^ m := by ring
    have h3 : p ^ m * E < p ^ m * ((m + 1) * degreeBound + 1) := by
      rw [e]
      generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hRemainderLt
      generalize p ^ m * E = hMeasureEq at hdm ⊢
      generalize (m + 1) * (degreeBound * p ^ m) = Y at hScaledWUpper ⊢
      generalize (m + 1) * w = X at hdm hScaledWUpper
      generalize p ^ m = P at hdm hRemainderLt hP ⊢
      omega
    refine ⟨?_, ?_, Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3)⟩
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hRemainderLt
      generalize p ^ m * E = hMeasureEq at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm hRemainderLt hP ⊢
      omega
    · generalize ((m + 1) * w + p ^ m - 1) % p ^ m = r at hdm hRemainderLt
      generalize p ^ m * E = hMeasureEq at hdm ⊢
      generalize (m + 1) * w = X at hdm ⊢
      generalize p ^ m = P at hdm hRemainderLt hP ⊢
      omega
  obtain ⟨hExpBounds, hEBoundAux, hEBoundSpec⟩ := hExpBounds
  refine ⟨X 0 ^ E * aeval ![-X 1, X 0] h₀, E + δ₀, ?_, ?_, ?_, ?_⟩
  · have hinv : aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0] (aeval ![(-X 1 : MvPolynomial (Fin
      2) K), X 0] h₀) = h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have e : (fun i : Fin 2 => aeval ![(X 1 : MvPolynomial (Fin 2) K), -X 0]
          (![(-X 1 : MvPolynomial (Fin 2) K), X 0] i)) = (X : Fin 2 → MvPolynomial (Fin 2) K) := by
        funext i
        fin_cases i <;> simp
      rw [e, aeval_X_left_apply]
    refine mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) fun h0 => hh₀ ?_
    rw [← hinv, h0, map_zero]
  · refine (isHomogeneous_X_pow (0 : Fin 2) E).mul (aeval_linear_isHomogeneous hPolyAux _ fun i =>
      ?_)
    fin_cases i
    · simpa using (isHomogeneous_X K (1 : Fin 2)).neg
    · simpa using isHomogeneous_X K (0 : Fin 2)
  · unfold homogeneousDegreeBound
    generalize (degreeBound + 2 * m + 4) ^ (4 * m + 2) = B at hδ₀ ⊢
    generalize (m + 1) * degreeBound = normProduct at hEBoundSpec ⊢
    omega
  · have hFrobAeval : ∀ H : MvPolynomial (Fin 2) K, wittFrobeniusSubstitution p (fun _ : ι =>
      m + 1) K (aeval ![signedMinorPoly K y j₁, signedMinorPoly
      K y j₂] H) =
        aeval ![wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly K y j₁),
            wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly K y
            j₂)] H := by
      intro H
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f H) (funext fun i => ?_)
      fin_cases i <;> simp
    have hAevalFrobEq : aeval ![wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly K y j₁),
        wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly
        K y j₂)]
        (aeval ![(-X 1 : MvPolynomial (Fin 2) K), X 0] h₀) =
        aeval ![-wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly K y j₂),
            wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMinorPoly K y
            j₁)] h₀ := by
      rw [← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f => aeval f h₀) (funext fun i => ?_)
      fin_cases i <;> simp
    rw [hFrobAeval, map_mul, map_pow, aeval_X, hAevalFrobEq, ← hFrobEvalEq]
    simp only [Matrix.cons_val_zero]
    rw [hFrob j₁, ← hξ, ← ht, ← pow_mul, ← Nat.sub_add_cancel hExpBounds, pow_add, mul_assoc]
    set r := p ^ m * E - (m + 1) * w with hr
    have hPowMemWeight : t ^ r ∈ weightAtMost p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ)
        ^ (m + 1))) := by
      have h1 := SevenSlotEmbedding.mem_weightAtMost_of_filtration (fun _ => le_rfl) htMemFiltration
      rw [SevenSlotEmbedding.indicatorWeight_univ, Int.cast_natCast] at h1
      exact pow_mem_weight_le h1 _
    have hIndexWeightEq : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) * δ₀ +
        (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ (finalWeightBound N m degreeBound : ℝ) := by
      have hPowPos8 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hpRealPos m
      have hScaledWeightLe : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) ≤ ((N - 1 : ℕ) : ℝ) := by
        have e : (r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)) = ((N - 1 : ℕ) : ℝ) * (r /
            (p : ℝ) ^ m) := by
          rw [pow_succ]
          field_simp
        have h5 : (r : ℝ) / (p : ℝ) ^ m ≤ 1 := by
          rw [div_le_one hPowPos8]
          exact_mod_cast hEBoundAux.le
        rw [e]
        exact mul_le_of_le_one_right (by positivity) h5
      have hCombinedBound : (m + 1) * (N - 1) * degreeBound + N * homogeneousDegreeBound m degreeBound + (N -
          1) ≤ finalWeightBound N m degreeBound := by
        unfold finalWeightBound
        have h3 : N ≤ 4 * N * (m + 1) :=
          (Nat.le_mul_of_pos_left N (by norm_num)).trans (Nat.le_mul_of_pos_right _ m.succ_pos)
        have h2 : (m + 1) * (N - 1) ≤ 4 * N * (m + 1) := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _
            ((Nat.sub_le N 1).trans (Nat.le_mul_of_pos_left N (by norm_num)))
        have hFirstTermBound : (m + 1) * (N - 1) * degreeBound ≤ 4 * N * (m + 1) * degreeBound := Nat.mul_le_mul_right _ h2
        have h7 : N * homogeneousDegreeBound m degreeBound ≤ 4 * N * (m +
            1) * homogeneousDegreeBound m degreeBound := Nat.mul_le_mul_right _ h3
        have hPredLeFourNM : N - 1 ≤ 4 * N * (m + 1) := (Nat.sub_le N 1).trans h3
        have e : 4 * N * (m + 1) * (homogeneousDegreeBound m degreeBound + degreeBound + 1) =
            4 * N * (m + 1) * homogeneousDegreeBound m degreeBound + 4 * N * (m + 1) * degreeBound + 4 * N * (m +
                1) := by ring
        rw [e]
        linarith
      have hCastCombinedBound : ((((m + 1) * (N - 1) * degreeBound + N * homogeneousDegreeBound m degreeBound + (N - 1) : ℕ)) :
          ℝ) ≤ finalWeightBound N m degreeBound := by
        exact_mod_cast hCombinedBound
      have hDeltaCastBound : (δ₀ : ℝ) ≤ homogeneousDegreeBound m degreeBound := by
        have : δ₀ ≤ homogeneousDegreeBound m degreeBound := hδ₀.trans (Nat.le_add_right _ _)
        exact_mod_cast this
      have hScaledGammaBound : (((m + 1) * (N - 1) : ℕ) : ℝ) * γ ≤ (((m + 1) * (N - 1) : ℕ) : ℝ) * degreeBound :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      have hNDeltaBound : (N : ℝ) * δ₀ ≤ N * homogeneousDegreeBound m degreeBound := mul_le_mul_of_nonneg_left hDeltaCastBound (by
          positivity)
      push_cast at hCastCombinedBound hScaledGammaBound ⊢
      linarith
    have hle : hGammaBound * (weightAtMost p (fun _ : ι => m + 1) K 1 ((((m + 1) * (N - 1) : ℕ) : ℝ) * γ + (N : ℝ) *
        δ₀) *
        weightAtMost p (fun _ : ι => m + 1) K 1 ((r : ℝ) * (((N - 1 : ℕ) : ℝ) * p / (p : ℝ) ^ (m + 1)))) ≤
        hGammaBound * weightAtMost p (fun _ : ι => m + 1) K 1 (finalWeightBound N m degreeBound : ℝ) :=
      Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul ha (((weightAtMost_mul_le2 _ _).trans
          (weightAtMost_mono hIndexWeightEq)) hb)
    have h4 := Submodule.mul_mem_mul hScaledFrobEval hPowMemWeight
    rw [mul_assoc] at h4
    rw [show t ^ r * (t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (wittFrobeniusSubstitution p (fun _ : Fin 2 =>
        m + 1) K h₀)) =
      t ^ ((m + 1) * w) * ev K (fun _ : Fin 2 => m + 1) u (wittFrobeniusSubstitution p (fun _ : Fin 2 => m + 1) K
          h₀) * t ^ r from
      mul_comm _ _]
    exact hle h4

end ArithBounds.SubspaceTheorem2
