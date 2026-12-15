/- Reading edition
Proves monotonicity and product lemmas for weighted and relation submodules, Frobenius
lift weights, and pullback composition, then combines them to show derivatives of powers
land in the required ideal product.
-/

module
public import P.Arithmetic.T.TaylorSpanAndHomogeneousAnnihilator
public import P.Arithmetic.I.InjectiveWittCoordinateReindexing
public import P.Arithmetic.F.FrobeniusLiftWeights

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem weight_at_most_mono30 {ω : ι → ℝ} {x y : ℝ} (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y := by
  intro Q hQ
  rw [mem_weightAtMost_iff] at hQ ⊢
  exact fun a ha => (hQ a ha).trans h

theorem mul_mem_product_weight_left {M : Submodule K (CoordPolynomial K dep)} {x y : CoordPolynomial K dep} {s t : ℝ} (hy : y ∈ weightAtMost p dep K 1 t)
    (hx : x ∈ M * weightAtMost p dep K 1 s) : y * x ∈ M * weightAtMost p dep K 1 (s + t) := by
  refine Submodule.mul_induction_on (C := fun z => y * z ∈ M * weightAtMost p dep K 1 (s + t)) hx (fun u hu w hw => ?_)
    (fun u w hu hw => ?_)
  · rw [show y * (u * w) = u * (w * y) by ring]
    exact Submodule.mul_mem_mul hu (mul_mem_weightAtMost hw hy)
  · rw [mul_add]
    exact add_mem hu hw

theorem submodule_mul_mono3 {M M' N N' : Submodule K (CoordPolynomial K dep)} (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ hu _ hWitness => Submodule.mul_mem_mul (h₁ hu) (h₂ hWitness)

theorem relationSpace_mono3 {n : ℕ} {κ : Type} (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) {k k' : ℕ} (h : k ≤ k') :
    relationSpace p K n k r ≤ relationSpace p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_at_most_mono30 (by exact_mod_cast h)))

variable [CharP K p]

theorem squareThickening_mono_degree {n : ℕ} {κ : Type} (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) (t : ℝ) {b b' : ℕ} (h : b ≤ b') :
    squareThickening p K n t b r ≤ squareThickening p K n t b' r :=
  Submodule.map_mono (inf_le_inf_left _ (weight_at_most_mono30 (by exact_mod_cast h)))

theorem frobeniusLift_mem_weight_totalDegree {n : ℕ} (hn : 0 < n) (h : MvPolynomial ι K) :
    wittFrobeniusSubstitution p (fun _ : ι => n) K h ∈ weightAtMost p _ K 1 h.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using ArithmeticCore.UniformSelection.HasSmallRelation3.frobeniusLift_mem_weightAtMost8 (p := p) m h 1 1 zero_le_one fun _ _ => le_rfl

theorem exists_base_denominator {α β : Type} (n : ℕ) (den : MvPolynomial α (WittVector p K)) :
    ∃ h : MvPolynomial α K, h.totalDegree ≤ den.totalDegree ∧
      denominatorFrobeniusPower p K n (β := β) den = wittFrobeniusSubstitution p _ K (rename Sum.inl h) := by
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  haveI : CharP (JetCoeffIndex K n (α ⊕ β)) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (JetCoeffIndex K n (α ⊕ β)) p := ExpChar.prime (Fact.out : p.Prime)
  let f : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  refine ⟨map f den, ?_, ?_⟩
  · simp only [totalDegree]
    exact Finset.sup_mono (support_map_subset f den)
  · have key : (iterateFrobenius (JetCoeffIndex K n (α ⊕ β)) p (n - 1)).comp ((WittVector.constantCoeff (p := p)).comp
        (evalWittPolynomial p K fun a => wittVariables p (fun _ : α ⊕ β => n) K (.inl a))) =
        (wittFrobeniusSubstitution p (fun _ : α ⊕ β => n) K).toRingHom.comp ((rename Sum.inl).toRingHom.comp (map f)) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun a => ?_)
      · simp [evalWittPolynomial, f, wittFrobeniusSubstitution, iterateFrobenius_def, WittVector.map_coeff, MvPolynomial.algebraMap_eq]
      · simp only [RingHom.coe_comp, Function.comp_apply, evalWittPolynomial, coe_eval₂Hom, eval₂_X, iterateFrobenius_def,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X, wittFrobeniusSubstitution, aeval_X]
        rfl
    have := RingHom.congr_fun key den
    simp only [RingHom.coe_comp, Function.comp_apply, iterateFrobenius_def, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    exact this

theorem pull_comp_inl {n : ℕ} {σ α β : Type} (e : σ → α) (Q : JetCoeffIndex K n σ) :
    pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q = pull p K n Sum.inl (pull p K n e Q) := by
  rw [pull_eq_rename, pull_eq_rename, pull_eq_rename, rename_rename]
  rfl

end

theorem derivative_power_membership : PulledDerivativesInSpan := by
  intro n k θ a p _ K _ _ α β _ _ den num σ _ e T P Q γ A j _ hT hCSpec hn hθ he hden hnum _ hS hP hj hQ hγ hA hV
    E k₁ k₂ hE hk₁ hk₂ I hI
  obtain ⟨-, -, -, hPAux2, -⟩ := hT p K n
  obtain ⟨hWeightEmbed, hExistsIndex, -, -, -⟩ := hPAux2 (fun s => (Sum.inl (e s) : α ⊕ β)) (Sum.inl_injective.comp he)
  obtain ⟨hWeightInl, -, -, hInlAux, -⟩ := hPAux2 (Sum.inl : α → α ⊕ β) Sum.inl_injective
  obtain ⟨I', hIndexSpec7, hI'⟩ := hExistsIndex I
  obtain ⟨h₀, hh₀, hd₀⟩ := exists_base_denominator (p := p) (β := β) n den
  obtain ⟨m, hm⟩ : ∃ m, m = a + θ := ⟨_, rfl⟩
  rw [← hm] at ⊢
  rw [hI', map_pow]
  set d := denominatorFrobeniusPower p K n (β := β) den with hd
  set q := pull p K n (fun s => (Sum.inl (e s) : α ⊕ β)) Q with hq
  set a' := pull p K n (Sum.inl : α → α ⊕ β) A with ha'
  set Y := T (P ^ m) with hY
  have hdk : d ∈ weightAtMost p _ K 1 k := by
    rw [hd₀]
    exact weight_at_most_mono30 (by exact_mod_cast ((totalDegree_rename_le _ _).trans hh₀).trans hden)
      (frobeniusLift_mem_weight_totalDegree hn _)
  have hFilter : q ∈ weightAtMost p _ K 1 k := hWeightEmbed 1 k Q (mem_weightAtMost_iff.2 fun b hb => (mem_exactWeight_iff.1 hQ b hb).le.trans hγ)
  have haPrimeWeight : a' ∈ weightAtMost p _ K 1 k := hWeightInl 1 k A hA
  have hDLe3 : pull p K n Sum.inl (wittFrobeniusSubstitution p _ K h₀) = d := by rw [hInlAux, hd₀]
  have hqAux3 : pull p K n Sum.inl (pull p K n e Q) = q := (pull_comp_inl e Q).symm
  obtain ⟨b', hb'⟩ : ∃ b', b' = m * (k * k + 2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨quarterMin, hbc⟩ : ∃ quarterMin, quarterMin = (2 * n * k + 2) * b' := ⟨_, rfl⟩
  obtain ⟨hCoeffEq7, hec⟩ : ∃ hCoeffEq7, hCoeffEq7 = n * (b' - θ) + j * m + n * θ := ⟨_, rfl⟩
  have hThetaLe3 : θ ≤ m := by omega
  have hMBPrime : m ≤ b' := by rw [hb']; exact Nat.le_mul_of_pos_right m (by positivity)
  have hThetaLeBPrime : θ ≤ b' := hThetaLe3.trans hMBPrime
  have hjm : j * m * k ≤ k * k * m := by nlinarith [Nat.mul_le_mul_right (m * k) hj]
  have hValuation9 : VanishesOnGraph p K n den num (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) := by
    intro S _ _ x h0 hrel
    have h := hV S x h0 hrel
    rw [map_sub, sub_eq_zero, map_mul, map_mul, map_pow] at h
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, pow_mul, ← mul_pow, h, mul_pow, sub_self]
  have hDiffWeight : d ^ (j * m) * q ^ m - a' ^ m * P ^ m ∈ weightAtMost p _ K 1 b' := by
    refine Submodule.sub_mem _ (weight_at_most_mono30 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hdk _) (pow_mem_weight_le hFilter _)))
      (weight_at_most_mono30 ?_ (mul_mem_weightAtMost (pow_mem_weight_le haPrimeWeight _) (pow_mem_weight_le hP _)))
    · have : j * m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
    · have : m * k + m * k ≤ b' := by rw [hb']; nlinarith
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this ⊢
      linarith
  have hT₁ : T (d ^ (j * m) * q ^ m) = d ^ (j * m) * q ^ m * d ^ (n * θ) := by
    have h := hS.pull (wittFrobeniusSubstitution p _ K h₀ ^ (j * m) * pull p K n e Q ^ m) 1
    rw [mul_one, hS.one, map_mul, map_pow, map_pow, hDLe3, hqAux3] at h
    exact h
  have hT₂ : T (a' ^ m * P ^ m) = a' ^ m * Y := by
    have h := hS.pull (A ^ m) (P ^ m)
    rw [map_pow] at h
    exact h
  have hWeightStep2 := hS.squareThickening b' _ hThetaLeBPrime hDiffWeight hValuation9
  have hsplit : d ^ (n * (b' - θ)) * T (d ^ (j * m) * q ^ m - a' ^ m * P ^ m) =
      d ^ hCoeffEq7 * q ^ m - (d ^ (n * (b' - θ)) * a' ^ m) * Y := by
    rw [map_sub, hT₁, hT₂, hec, pow_add, pow_add]
    ring
  rw [hsplit] at hWeightStep2
  have hDegreeAux5 : d ^ (n * (b' - θ)) * a' ^ m ∈ weightAtMost p _ K 1 quarterMin := by
    refine weight_at_most_mono30 ?_ (mul_mem_weightAtMost (pow_mem_weight_le hdk _) (pow_mem_weight_le haPrimeWeight _))
    have h1 : n * (b' - θ) * k + m * k ≤ quarterMin := by
      have : n * (b' - θ) ≤ n * b' := Nat.mul_le_mul_left n (Nat.sub_le _ _)
      rw [hbc]; nlinarith
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at this ⊢
    linarith
  have hThetaLe : θ - 1 + 1 = θ := by omega
  have hPowLe : squareThickening p K n θ b' (rel p K n den num) * weightAtMost p _ K 1 (b' + n * k * b' : ℕ) ≤
      squareThickening p K n ((θ - 1 + 1 : ℕ) : ℝ) quarterMin (rel p K n den num) * weightAtMost p _ K 1 quarterMin := by
    rw [hThetaLe]
    refine submodule_mul_mono3 (squareThickening_mono_degree _ _ ?_) (weight_at_most_mono30 ?_)
    · rw [hbc]
      exact Nat.le_mul_of_pos_left b' (by omega)
    · have : b' + n * k * b' ≤ quarterMin := by
        rw [hbc, show (2 * n * k + 2) * b' = (b' + n * k * b') + (b' + n * k * b') by ring]
        exact Nat.le_add_right _ _
      exact_mod_cast this
  have hout := hCSpec hT p K n α β den num k hCoeffEq7 (θ - 1) quarterMin (q ^ m) (d ^ (n * (b' - θ)) * a' ^ m) Y I' hn hden hnum
    hDegreeAux5 (hPowLe hWeightStep2) (by rw [hIndexSpec7]; rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hI)
  rw [hThetaLe, ← hd] at hout
  have hMulThetaLe2 : hCoeffEq7 * θ ≤ E := by
    refine le_trans ?_ hE
    have h1 : hCoeffEq7 = n * b' + j * m := by
      rw [hec, show n * (b' - θ) + j * m + n * θ = n * (b' - θ + θ) + j * m by ring, Nat.sub_add_cancel hThetaLeBPrime]
    have h2 : j * m ≤ b' := by
      rw [hb', mul_comm j m]
      exact Nat.mul_le_mul_left m (hj.trans (by linarith only [Nat.zero_le (k * k)]))
    have h3 : (n * b' + j * m) * θ ≤ (n + 1) * b' * θ := by
      refine Nat.mul_le_mul_right θ ?_
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left h2 _
    rw [h1, clearedExponent2, ← hm]
    simpa [hb'] using h3
  have hAddMem := mul_mem_product_weight_left (pow_mem_weight_le hdk (E - hCoeffEq7 * θ)) hout
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hMulThetaLe2] at hAddMem
  have hcast : ((θ - 1 : ℕ) : ℝ) = (θ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine submodule_mul_mono3 (sup_le_sup ?_ (relationSpace_mono3 _ ?_)) (weight_at_most_mono30 ?_) hAddMem
  · apply le_of_eq
    rw [iterateTransform, hcast, hY, hm]
  · have h1 : (k + 2) * quarterMin = clearedDegree n k θ a := by rw [clearedDegree, ← hm, hbc, hb']; ring
    calc quarterMin ≤ (k + 2) * quarterMin := Nat.le_mul_of_pos_left quarterMin (by omega)
      _ = clearedDegree n k θ a := h1
      _ ≤ clearedDegree n k θ a + k * E := Nat.le_add_right    _ _
      _ ≤ k₁ := hk₁
      _ ≤ k₂ := hk₂
  · have h1 : (k + 2) * quarterMin = clearedDegree n k θ a := by rw [clearedDegree, ← hm, hbc, hb']; ring
    have hSplit13 : E = hCoeffEq7 * θ + (E - hCoeffEq7 * θ) := (Nat.add_sub_cancel' hMulThetaLe2).symm
    have h2 : ((k + 2) * quarterMin + k * hCoeffEq7 * θ : ℕ) + (E - hCoeffEq7 * θ : ℕ) * k ≤ k₁ := by
      have e : (k + 2) * quarterMin + k * hCoeffEq7 * θ + (E - hCoeffEq7 * θ) * k = clearedDegree n k θ a + k * E := by
        rw [← h1]
        conv_rhs => rw [hSplit13]
        ring
      rw [e]
      exact hk₁
    have := (Nat.cast_le (α := ℝ)).2 h2
    push_cast at this ⊢
    linarith

end ArithmeticCore.UniformSelection.IsSplitGadget
