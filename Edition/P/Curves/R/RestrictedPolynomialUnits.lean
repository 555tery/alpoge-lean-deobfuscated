/- Reading edition
Proves local unit functions are closed under products and powers, with field identities
for scaled power quotients, then produces restricted polynomial data from local unit
charts.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



section ProofSection
open AlgebraicGeometry CategoryTheory Topology

lemma isUnitAt_mul {X : Scheme.{0}} [IsIntegral X] {z : X} {f g : X.functionField}
    (hf : IsUnitAt2 z f) (hg : IsUnitAt2 z g) : IsUnitAt2 z (f * g) :=
  ⟨mul_ne_zero hf.1 hg.1, Subring.mul_mem _ hf.2.1 hg.2.1, by
    rw [mul_inv]; exact Subring.mul_mem _ hf.2.2 hg.2.2⟩

lemma isUnitAt_pow {X : Scheme.{0}} [IsIntegral X] {z : X} {f : X.functionField}
    (hf : IsUnitAt2 z f) (n : ℕ) : IsUnitAt2 z (f ^ n) :=
  ⟨pow_ne_zero _ hf.1, Subring.pow_mem _ hf.2.1 _, by
    rw [← inv_pow]; exact Subring.pow_mem _ hf.2.2 _⟩

lemma pow_div_pow_eq_div_pow {K : Type*} [Field K] {M m : ℕ} (hm : 0 < m) (hd : m ∣ M)
    (s c : K) :
    s ^ (M / m) / c ^ M = (s / c ^ m) ^ (M / m) := by
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hm, div_pow, pow_mul]

lemma div_pow_eq_div_pow_mul {K : Type*} [Field K] (s a b : K) (m : ℕ) (ha : a / b ≠ 0) :
    s / b ^ m = s / a ^ m * (a / b) ^ m := by
  have hCoeff3 : a ≠ 0 := (div_ne_zero_iff.mp ha).1
  rw [div_pow, div_mul_div_comm, mul_comm (a ^ m) _, mul_div_mul_right _ _ (pow_ne_zero _ hCoeff3)]

theorem restricted_polynomial_of_local_ring (hU : LocalRingProperties) : RelativeSemiampleFiniteCover := by
  intro X T _ _ π c O hc hg hO
  choose m hm V s hV hreg hunit using hg
  have hCongr : ∀ y, ∃ V' : T.Opens, V' ∈ T.affineOpens ∧ π y ∈ V' ∧ V' ≤ V y :=
    fun y =>
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens (hV y)
  choose V' hWMem7 hUnitMem5 hVPrimeLe using hCongr
  have hnb : ∀ y, ∃ W : X.Opens, y ∈ W ∧ W ≤ O y ∧ W ≤ π ⁻¹ᵁ V' y ∧
      ∀ z ∈ W, IsUnitAt2 z (s y / c z ^ m y) := by
    intro y
    obtain ⟨N, hPreSub, hOpenInter, hClosed3⟩ := mem_nhds_iff.mp (hc y)
    have hUo : IsOpen {z : X | IsUnitAt2 z (s y / c y ^ m y)} :=
      ((hU X).1 (s y / c y ^ m y)).2.1
    refine ⟨⟨((O y : Set X) ∩ π ⁻¹' (V' y : Set T)) ∩
        (N ∩ {z | IsUnitAt2 z (s y / c y ^ m y)}),
      ((O y).isOpen.inter ((V' y).isOpen.preimage π.continuous)).inter (hOpenInter.inter hUo)⟩,
      ⟨⟨hO y, hUnitMem5 y⟩, hClosed3, hunit y⟩, fun z hz => hz.1.1, fun z hz => hz.1.2, ?_⟩
    intro z hz
    have h1 : IsUnitAt2 z (c y / c z) := hPreSub hz.2.1
    rw [div_pow_eq_div_pow_mul (s y) (c y) (c z) (m y) h1.1]
    exact isUnitAt_mul hz.2.2 (isUnitAt_pow h1 _)
  choose W hMemW14 hWIntegral2 hWV hWNondeg using hnb
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => (W y : Set X))
    (fun y => (W y).isOpen.mem_nhds (hMemW14 y))
  have hdvd : ∀ y ∈ t, m y ∣ ∏ x ∈ t, m x := fun y hy => Finset.dvd_prod_of_mem m hy
  refine ⟨∏ x ∈ t, m x, Finset.prod_pos (fun y _ => hm y), t.card,
    fun i => W (t.equivFin.symm i), fun i => V' (t.equivFin.symm i),
    fun i => s (t.equivFin.symm i) ^ ((∏ x ∈ t, m x) / m (t.equivFin.symm i)), ?_, ?_⟩
  · refine eq_top_iff.mpr fun z _ => ?_
    have hz : z ∈ ⋃ x ∈ t, (W x : Set X) := by rw [ht]; trivial
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simpa using hzx
  · intro i
    have hi := hdvd _ (t.equivFin.symm i).2
    refine ⟨⟨_, hWIntegral2 _⟩, hWV _, hWMem7 _, fun z hz => ?_, fun z hz => ?_⟩
    · rw [pow_div_pow_eq_div_pow (hm _) hi]
      exact Subring.pow_mem _ (hreg _ z (hVPrimeLe _ hz)) _
    · rw [pow_div_pow_eq_div_pow (hm _) hi]
      exact isUnitAt_pow (hWNondeg _ z hz) _

end ProofSection

theorem affine_open_properties : RestrictedPolynomialStep := by
  intro _ hU
  exact restricted_polynomial_of_local_ring hU

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
