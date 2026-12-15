/- Reading edition
Shows a quadratic phase sum over Cartan normalizer elements and vectors is nonzero at some
point avoiding a small set, by restricting to an isotropic plane and invoking linear
independence of phases.
-/

module
public import P.Arithmetic.C.CartanAndIsotropicStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open ArithmeticResults Matrix
open scoped MatrixGroups

namespace PhaseSumNonvanishingAssembly

variable {p : ℕ} [Fact p.Prime]

private def twoPow2 (m : ℕ) : ℕ := 2 ^ m

private theorem pow_145_lt_two_pow (n m : ℕ) (hn : n ≠ 0) (hm : 8 * n ≤ m) : (144 + 1) ^ n < twoPow2 m := by
  have h1 : (144 + 1) ^ n < (2 ^ 8) ^ n := Nat.pow_lt_pow_left (by norm_num) hn
  rw [← pow_mul] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hm)

private theorem two_pow_threshold_bounds (m : ℕ) (hm : 2 ^ 147 ≤ m) :
    2 < twoPow2 m ∧ 10 ^ 4 ≤ twoPow2 m ∧ (144 + 1) ^ 2 ^ 144 < twoPow2 m := by
  have hFour : 14 ≤ m := le_trans (by norm_num) hm
  have hLow4 : 2 ^ 14 ≤ twoPow2 m := Nat.pow_le_pow_right (by norm_num) hFour
  refine ⟨lt_of_lt_of_le (by norm_num) hLow4, le_trans (by norm_num) hLow4, ?_⟩
  exact pow_145_lt_two_pow (2 ^ 144) m (pow_pos (by norm_num) _).ne' (le_trans (by norm_num) hm)

omit [Fact p.Prime] in
theorem bounds_of_huge_prime_threshold (hp : hugePrimeThreshold ≤ p) :
    p ≠ 2 ∧ 10 ^ 4 ≤ p ∧ (144 + 1) ^ 2 ^ 144 < p := by
  have hT : hugePrimeThreshold = twoPow2 (2 ^ 160) := rfl
  rw [hT] at hp
  obtain ⟨h2, h4, hR⟩ := two_pow_threshold_bounds (2 ^ 160) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  exact ⟨(lt_of_lt_of_le h2 hp).ne', h4.trans hp, lt_of_lt_of_le hR hp⟩

theorem two_ne_zero_zmod_of_prime_ne_two (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have hle := Nat.le_of_dvd (by norm_num) h'
  have hControl4 := (Fact.out : p.Prime).two_le
  omega

theorem dot_self_affine_plane_expand (x₀ u w : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w) =
      x₀ ⬝ᵥ x₀ + 2 * s * (x₀ ⬝ᵥ u) + 2 * t * (x₀ ⬝ᵥ w) + s ^ 2 * (u ⬝ᵥ u)
        + 2 * s * t * (u ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm u x₀, dotProduct_comm w x₀, dotProduct_comm w u]
  ring

theorem dot_affine_plane_expand (x₀ u w v : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ v = x₀ ⬝ᵥ v + s * (u ⬝ᵥ v) + t * (w ⬝ᵥ v) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem exists_nonzero_avoiding_dots (hp : 10 ^ 4 ≤ p) (Z : Finset (Fin 3 → ZMod p)) (hDataZ : Z.card ≤ 200)
    (u : Fin 3 → ZMod p) : ∃ B : ZMod p, B ≠ 0 ∧ ∀ z ∈ Z, z ⬝ᵥ u ≠ B := by
  obtain ⟨B, hB⟩ : ∃ B : ZMod p, B ∉ insert 0 (Z.image fun z => z ⬝ᵥ u) := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (ZMod p)) ⊆ insert 0 (Z.image fun z => z ⬝ᵥ u) :=
      fun B _ => h B
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, ZMod.card] at hcard
    have hInsert := (Finset.card_insert_le (0 : ZMod p) (Z.image fun z => z ⬝ᵥ u)).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans hDataZ))
    omega
  rw [Finset.mem_insert, Finset.mem_image, not_or] at hB
  refine ⟨B, hB.1, fun z hz hNotMem => hB.2 ⟨z, hz, hNotMem⟩⟩

theorem exists_dot_eq (u : Fin 3 → ZMod p) (hu : u ≠ 0) (B : ZMod p) :
    ∃ x₀ : Fin 3 → ZMod p, x₀ ⬝ᵥ u = B := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  refine ⟨(B / u i) • Pi.single i 1, ?_⟩
  rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hi]

def linearCoeff (B : ZMod p) (u : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) :
    ZMod p :=
  2 * B * (i.1 0 0 / i.1 1 0) - 2 * (i.1 1 0)⁻¹ * (u ⬝ᵥ i.2)

def quadraticCoeff (w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (w ⬝ᵥ w)

def mixedCoeff (x₀ w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  2 * (i.1 0 0 / i.1 1 0) * (x₀ ⬝ᵥ w) - 2 * (i.1 1 0)⁻¹ * (w ⬝ᵥ i.2)

def constantCoeff2 (x₀ : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (x₀ ⬝ᵥ x₀) - 2 * (i.1 1 0)⁻¹ * (x₀ ⬝ᵥ i.2)

theorem phase_decomposition (g : SL(2, ZMod p)) (x₀ u w v : Fin 3 → ZMod p) (B s t : ZMod p)
    (huu2 : u ⬝ᵥ u = 0) (huw : u ⬝ᵥ w = 0) (hB : x₀ ⬝ᵥ u = B) :
    (g 0 0 * ((x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w))
        - 2 * ((x₀ + s • u + t • w) ⬝ᵥ v)) / g 1 0 =
      constantCoeff2 x₀ (g, v) + (linearCoeff B u (g, v) * s + quadraticCoeff w (g, v) * t ^ 2
        + mixedCoeff x₀ w (g, v) * t) := by
  rw [dot_self_affine_plane_expand, dot_affine_plane_expand, huu2, huw, hB]
  simp only [constantCoeff2, linearCoeff, quadraticCoeff, mixedCoeff]
  ring

theorem linear_coeff_fiber_card_le (hCardIter : CartanNormalizerLineFiberBound) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hStepError : J.trace = 0) (hDetAux4 : J.det ≠ 0) (hIndexJ : J 1 0 ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ cartanNormalizer J) (hTenLeSqrt : ∀ g ∈ s, g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (hV : V.card ≤ 36) (B : ZMod p) (hB : B ≠ 0)
    (u : Fin 3 → ZMod p) (z : ZMod p) :
    ((s ×ˢ V).filter fun i => linearCoeff B u i = z).card ≤ 144 := by
  have hper : ∀ v ∈ V, (s.filter fun g => linearCoeff B u (g, v) = z).card ≤ 4 := by
    intro v _
    refine le_trans (Finset.card_le_card ?_)
      (hCardIter p hp2 J hStepError hDetAux4 hIndexJ (2 * B) (-(2 * (u ⬝ᵥ v))) z
        (Or.inl (mul_ne_zero (two_ne_zero_zmod_of_prime_ne_two hp2) hB)))
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨hs hg.1, ?_⟩
    have hAux2 := hTenLeSqrt g hg.1
    rw [← hg.2]
    simp only [linearCoeff]
    field_simp
    ring
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  calc ∑ v ∈ V, ∑ g ∈ s, (if linearCoeff B u (g, v) = z then 1 else 0)
      ≤ ∑ _v ∈ V, 4 := by
        refine Finset.sum_le_sum fun v hWitness => ?_
        rw [← Finset.card_filter]
        exact hper v hWitness
    _ ≤ 144 := by
        rw [Finset.sum_const, smul_eq_mul]
        omega

theorem coeffs_injective (hAssump : CartanScaledVectorInjective) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hStepError : J.trace = 0) (hDetAux4 : J.det ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ cartanNormalizer J)
    (hsg : ∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (hν : ν ≠ 0)
    (hV : ∀ v ∈ V, v ⬝ᵥ v = ν) (x₀ u w : Fin 3 → ZMod p) (B : ZMod p) (hww : w ⬝ᵥ w ≠ 0)
    (hPairing : ∀ y : Fin 3 → ZMod p, y ⬝ᵥ u = 0 → y ⬝ᵥ w = 0 → ∃ l : ZMod p, y = l • u)
    (hSpan : ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, u ≠ a • v + b • v') :
    ∀ i ∈ s ×ˢ V, ∀ j ∈ s ×ˢ V, linearCoeff B u i = linearCoeff B u j →
      quadraticCoeff w i = quadraticCoeff w j → mixedCoeff x₀ w i = mixedCoeff x₀ w j → i = j := by
  rintro ⟨g, v⟩ hi ⟨g', v'⟩ hj hf ha hb
  rw [Finset.mem_product] at hi hj
  simp only [linearCoeff, quadraticCoeff, mixedCoeff] at hf ha hb
  have h2 := two_ne_zero_zmod_of_prime_ne_two hp2
  have hα : g 0 0 / g 1 0 = g' 0 0 / g' 1 0 := mul_right_cancel₀ hww ha
  rw [hα] at hf hb
  have hfu : (g 1 0)⁻¹ * (u ⬝ᵥ v) = (g' 1 0)⁻¹ * (u ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (u ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (u ⬝ᵥ v')) := by
      linear_combination -hf
    exact mul_left_cancel₀ h2 this
  have hbw : (g 1 0)⁻¹ * (w ⬝ᵥ v) = (g' 1 0)⁻¹ * (w ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (w ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (w ⬝ᵥ v')) := by
      linear_combination -hb
    exact mul_left_cancel₀ h2 this
  obtain ⟨l, hl⟩ := hPairing ((g 1 0)⁻¹ • v - (g' 1 0)⁻¹ • v')
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hfu, sub_self])
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hbw, sub_self])
  have hVEq : (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' := by
    by_cases hLowerBound : l = 0
    · rw [hLowerBound, zero_smul, sub_eq_zero] at hl
      exact hl
    · exfalso
      refine hSpan v hi.2 v' hj.2 (l⁻¹ * (g 1 0)⁻¹) (-(l⁻¹ * (g' 1 0)⁻¹)) ?_
      funext k
      have hk := congrFun hl k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hk ⊢
      field_simp
      linear_combination -hk
  have hDotNe : v ⬝ᵥ v ≠ 0 := by rw [hV v hi.2]; exact hν
  have hDotEq3 : v' ⬝ᵥ v' = v ⬝ᵥ v := by rw [hV v hi.2, hV v' hj.2]
  rcases hAssump p hp2 J hStepError hDetAux4 g (hs hi.1) g' (hs hj.1) v v' hDotNe hDotEq3 (hsg g hi.1).1
      (hsg g' hj.1).1 hα hVEq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · rfl
  · exact absurd hj.1 (hsg g hi.1).2

theorem add_char_apply_ne_zero {K : Type} [Field K] (ψ : AddChar (ZMod p) K) (a : ZMod p) : ψ a ≠ 0 := by
  intro h
  have h' := ψ.map_add_eq_mul a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h'
  exact one_ne_zero h'

end PhaseSumNonvanishingAssembly

open PhaseSumNonvanishingAssembly in
theorem phase_sum_nonvanishing_assembly : PhaseSumNonvanishingAssembly := by
  intro hCardIter hGroundFamily hAssump hIndependence2 p _ K _ ψ J s V Z ν c hψ hp hStepError hDetAux4 hIndexJ hs hsne hsg hVNontrivial
    hVBound8 hν hV hDataZ hc
  obtain ⟨hp2, hFourBound, hpAux3⟩ := bounds_of_huge_prime_threshold hp
  obtain ⟨u, w, hu0, huu2, huw, hww, hPairing, hSpan⟩ := hGroundFamily p hFourBound V hVBound8
  obtain ⟨B, hB0, hPairNondeg2⟩ := exists_nonzero_avoiding_dots hFourBound Z hDataZ u
  obtain ⟨x₀, hx₀⟩ := exists_dot_eq u hu0 B
  by_contra hcon
  push Not at hcon
  have hZeroTerm := hIndependence2 p K ψ (SL(2, ZMod p) × (Fin 3 → ZMod p)) (s ×ˢ V) (linearCoeff B u)
    (quadraticCoeff w) (mixedCoeff x₀ w) (fun i => c i.1 i.2 * ψ (constantCoeff2 x₀ i)) 144 hψ hpAux3
    (coeffs_injective hAssump hp2 J hStepError hDetAux4 s hs hsg V ν hν hV x₀ u w B hww hPairing hSpan)
    (linear_coeff_fiber_card_le hCardIter hp2 J hStepError hDetAux4 hIndexJ s hs (fun g hg => (hsg g hg).1) V hVBound8 B hB0 u)
    (by
      intro σ τ
      have hx : x₀ + σ • u + τ • w ∉ Z := by
        intro hXBound4
        refine hPairNondeg2 _ hXBound4 ?_
        rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hx₀,
          dotProduct_comm w u, huu2, huw, smul_zero, smul_zero, add_zero, add_zero]
      rw [← hcon _ hx, Finset.sum_product]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ => ?_
      rw [phase_decomposition g x₀ u w v B σ τ huu2 huw hx₀, ψ.map_add_eq_mul (constantCoeff2 x₀ (g, v))]
      dsimp only
      ring)
  obtain ⟨g, hg⟩ := hsne
  obtain ⟨v, hWitness⟩ := hVNontrivial
  have h0 := hZeroTerm (g, v) (Finset.mem_product.mpr ⟨hg, hWitness⟩)
  exact mul_ne_zero (hc g hg v hWitness) (add_char_apply_ne_zero ψ _) h0

end ArithmeticCore.ExtendedVars.RationalPlaces
