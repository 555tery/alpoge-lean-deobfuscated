/- Reading edition
Combines valuation identities, edge transport, and boundary estimates to propagate
conditions on weighted coordinate blocks through a complex of square steps.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField


namespace block_propagation_reduction

theorem eq_of_dim_order_eq {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : size2 γ = size2 γ')
    (ho : secondaryOrder γ = secondaryOrder γ') : γ = γ' := by
  unfold size2 at hl
  unfold secondaryOrder at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem order_nonneg_of_maximal_dim {A A' M len : ℝ} {o : ℤ} (hlen : 0 < len) (h1 : A' = A - len * o)
    (h2 : A' ≤ M) (h3 : A = M) : 0 ≤ o := by
  have h4 : (0 : ℝ) ≤ len * o := by linarith
  have h5 : (0 : ℝ) ≤ (o : ℝ) := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_neg_of_pos_of_neg hlen hneg]
  exact_mod_cast h5

theorem vertex_induction_of_edge {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop)
    (hP : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ → P x → P x') (x0 : C.V) (h0 : P x0) (x : C.V) :
    P x := by
  have back : ∀ z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root z →
      P z → P C.root := by
    intro z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hz
      obtain ⟨d, d', he⟩ := hbc
      exact ih (hP _ _ _ _ (C.symm _ _ he) hz)
  have key : ∀ y z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      P y → P z := by
    intro y z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hy
      obtain ⟨d, d', he⟩ := hbc
      exact hP _ _ _ _ he (ih hy)
  exact key _ _ (C.conn x) (back _ (C.conn x0) h0)

theorem sq_ne_zero_and_order_zero {X : Γ} (hX : X ≠ 0) (hXAux2 : secondaryOrder X = 0) :
    X ^ 2 ≠ 0 ∧ secondaryOrder (X ^ 2) = 0 := by
  refine ⟨pow_ne_zero 2 hX, ?_⟩
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ),
      secondaryOrder (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
    intro m
    unfold secondaryOrder
    rw [dif_neg WithZero.coe_ne_zero]
    rfl
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hX
  rw [← WithZero.coe_pow, e, toAdd_pow]
  rw [e] at hXAux2
  change -((2 • ofLex (Multiplicative.toAdd m)).2) = 0
  rw [Prod.smul_snd]
  have h2 : (ofLex (Multiplicative.toAdd m)).2 = 0 := by linarith
  rw [h2]
  simp

theorem base_value_eq_sq_across_edge (hT : SelectionNondegeneracy) (hE : EquivalentValuationsAgree) (K F :
    Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (X : Γ) (hX : X ≠ 0) (hXAux2 : secondaryOrder X = 0) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (h : selectedPrimaryBoundSquared D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2) :
    selectedPrimaryBoundSquared D (C.S x').projectedUnitValuation (C.S x').δ0 a (algebraMap K F z) = X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hsq := sq_ne_zero_and_order_zero hX hXAux2
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  obtain ⟨g, hgt, h1, h2⟩ := (hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg' => (hg g hg').2.2)).1 _ (Set.mem_insert _ _)
  have hGauge : (C.S x).w d g = X ^ 2 := h1.symm.trans h
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hGauge
    exact hsq.1 hGauge.symm
  obtain ⟨ho, hl, -⟩ := hg g hgt
  have hd' : selectedPrimaryBoundSquared D ((C.S x').w d') ((C.S x').δ d') a (algebraMap K F z) = X ^ 2 := by
    have hDeltaPos : (C.S x).δ d = (C.S x').δ d' := hδ
    rw [← hDeltaPos, h2]
    apply eq_of_dim_order_eq (((C.S x').w d').ne_zero_iff.mpr hg0) hsq.1
    · rw [hl, hGauge, hsq.2]
      simp
    · rw [ho, hGauge, hsq.2]
      simp
  obtain ⟨hNeZero, hdir⟩ := hT K F D (C.S x') a z X hz ha
  obtain ⟨-, hlg, -⟩ := hdir d'
  obtain ⟨hStepAux5, -, h3, -⟩ := (hE K F D (C.S x').projectedUnitValuation (C.S x').projectedUnitValuation
      (C.S x').δ0 a (algebraMap K F z)
    hz' ha (fun _ _ => Iff.rfl)).1 _ (Set.mem_insert _ _)
  apply eq_of_dim_order_eq hNeZero hsq.1
  · rw [← hlg, hd']
  · rw [h3, (C.S x').real2, hsq.2]

theorem block_condition_iff_across_edge (hE : EquivalentValuationsAgree) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) (q : Fin 3 × Bool) :
    IsAdmissibleBlock D ((C.S x).w d) ((C.S x).δ d) (selectedColumn a (algebraMap K F z) q) ↔
      IsAdmissibleBlock D ((C.S x').w d') ((C.S x').δ d') (selectedColumn a (algebraMap K F z) q) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  have hmono := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (by rw [← map_pow, hz, map_neg, map_one]) ha (fun g hgt => (hg g hgt).2.2)
  have h := (hmono.2 q).1
  simp only at hδ
  rw [← hδ]
  exact h

theorem segment_or_block_of_top (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (htop : Top S a (algebraMap K F z) X) :
    IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X ∨
        ∃ i, AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  by_cases hr : ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)
  · right
    obtain ⟨q, hq⟩ := hr
    obtain ⟨-, hc⟩ := hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) h2 S.alpha_grade_zero_projection hz' ha q
    obtain ⟨hx, hn, -⟩ := hc hq
    refine ⟨q.1, q.2, hq, ?_, ?_⟩
    · rw [← htop.2.1, hx]; rfl
    · have := htop.2.2.1
      rw [hn] at this
      exact this
  · left
    exact ⟨hr, htop.2.1, htop.2.2.1⟩

theorem direction_two_eq_base2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNonzero : (2 : F) ≠ 0 := by
    rw [h2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  apply eq_of_dim_order_eq
  · exact (Valuation.ne_zero_iff _).mpr hNonzero
  · exact (Valuation.ne_zero_iff _).mpr hNonzero
  · exact S.size d 2
  · rw [S.real2, h2, S.const d 2]

theorem base_block_of_top_direction (hC : Choice) (hT : SelectionNondegeneracy) (hO : SegmentOutputsTransfer)
    (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (s : Bool) (d : S.Dir)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (i, s))) :
    AdmissiblePairBounds D S.projectedUnitValuation S.δ0 (reorderCoordinates (algebraMap K F z) i a) X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hTwoPow : S.w d 2 < 1 := by rw [direction_two_eq_base2 S d]; exact h2
  have hex : ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) := by
    by_contra hno
    have hout : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X := ⟨hno, htop.2.1, htop.2.2.1⟩
    exact (hO K F D S a z X hz ha htop hout d).1 ⟨(i, s), hr⟩
  obtain ⟨⟨j, t⟩, hj⟩ := hex
  obtain ⟨s', hs'⟩ := ((hT K F D S a z X hz ha).2 d).2.2 j ⟨t, hj⟩
  have hij : i = j :=
    ((hC K F D (S.w d) (S.δ d) a _ hTwoPow (S.ap d) hζ ha (j, s')).2 hs').2.2 (i, s) hr
  subst hij
  obtain ⟨hx, hn, -⟩ := (hC K F D S.projectedUnitValuation S.δ0 a _ h2 S.alpha_grade_zero_projection hζ ha (i, t)).2 hj
  refine ⟨t, hj, ?_, ?_⟩
  · exact hx.symm.trans htop.2.1
  · exact hn ▸ htop.2.2.1

theorem value_eq_sq_of_direction_block (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha :
        NondegenerateSolution D a) (i : Fin 3) (d : S.Dir)
    (h : AdmissiblePairBounds D (S.w d) (S.δ d) (reorderCoordinates (algebraMap K F z) i a) X) :
    selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := by
  obtain ⟨s, hr, hz2, -⟩ := h
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have h2 : algebraMap K F 2 ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
    rwa [map_ofNat] at h2
  have hWeightAux4 : S.w d 2 < 1 := by
    have e : S.w d 2 = S.projectedUnitValuation 2 := by
      apply eq_of_dim_order_eq ((S.w d).ne_zero_iff.2 hTwoNe2) (S.projectedUnitValuation.ne_zero_iff.2 hTwoNe2) (S.size d 2)
      rw [S.real2]
      have hc := S.const d 2
      rwa [map_ofNat] at hc
    rw [e]
    have hs := S.small
    simpa using hs
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hx := ((hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hWeightAux4 (S.ap d) hζ ha (i, s)).2 hr).1
  rw [hx]
  exact hz2

theorem dim_order_mul4 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) :
    size2 (γ * η) = size2 γ + size2 η ∧ secondaryOrder (γ * η) = secondaryOrder γ + secondaryOrder η := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hη
  rw [← WithZero.coe_mul]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem dim_order_pow {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) :
    size2 (γ ^ n) = n * size2 γ ∧ secondaryOrder (γ ^ n) = n * secondaryOrder γ := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
      toAdd_one, ofLex_zero, Prod.fst_zero, Prod.snd_zero, CharP.cast_eq_zero, zero_mul,
      neg_zero, and_self]
  | succ n ih =>
    rw [pow_succ, (dim_order_mul4 (pow_ne_zero n hγ) hγ).1,
      (dim_order_mul4 (pow_ne_zero n hγ) hγ).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem eq_of_transport_order_zero {γ η : Γ} {len : ℝ} (h0 : γ = 0 ↔ η = 0) (ho : secondaryOrder η = -secondaryOrder γ)
    (hl : size2 η = size2 γ - len * secondaryOrder γ) (hγ : secondaryOrder γ = 0) : η = γ := by
  by_cases hz : γ = 0
  · rw [hz, ← h0.1 hz]
  · refine eq_of_dim_order_eq (fun h => hz (h0.2 h)) hz ?_ ?_
    · rw [hl, hγ]; simp
    · rw [ho, hγ]; simp

theorem pow_eq_of_edge_transport {hGammaAux5 invGamma hEta2 hEtaBound4 : Γ} {len : ℝ} {n : ℕ} (hn : 0 < n)
    (h1 : hGammaAux5 = 0 ↔ hEta2 = 0) (hoLeOne : secondaryOrder hEta2 = -secondaryOrder hGammaAux5) (hLamBound2 :
        size2 hEta2 = size2 hGammaAux5 - len * secondaryOrder hGammaAux5)
    (h2 : invGamma = 0 ↔ hEtaBound4 = 0) (hScaledBound3 : secondaryOrder hEtaBound4 = -secondaryOrder invGamma)
        (hLogTwo3 : size2 hEtaBound4 = size2 invGamma - len * secondaryOrder invGamma)
    (h : hGammaAux5 = invGamma ^ n) : hEta2 = hEtaBound4 ^ n := by
  by_cases hz : invGamma = 0
  · have e : hGammaAux5 = 0 := by rw [h, hz, zero_pow hn.ne']
    rw [h1.1 e, h2.1 hz, zero_pow hn.ne']
  · have hEtaSmall2 : hEtaBound4 ≠ 0 := fun e => hz (h2.2 e)
    have hGamma2 : hGammaAux5 ≠ 0 := by rw [h]; exact pow_ne_zero _ hz
    have hEtaLe : hEta2 ≠ 0 := fun e => hGamma2 (h1.2 e)
    obtain ⟨a1, a2⟩ := dim_order_pow hz n
    obtain ⟨b1, b2⟩ := dim_order_pow hEtaSmall2 n
    refine eq_of_dim_order_eq hEtaLe (pow_ne_zero _ hEtaSmall2) ?_ ?_
    · rw [hLamBound2, b1, hLogTwo3, h, a1, a2]; push_cast; ring
    · rw [hoLeOne, b2, hScaledBound3, h, a2]; ring

theorem mem_bounded_products_of_mem2 {F : Type} [Field F] {L : List F} {g : F} {N : ℕ} (hN : 1 ≤ N)
    (hg : g ∈ L) : g ∈ boundedLaurentProducts N L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hg
  refine ⟨fun j => if j = n then 1 else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · simp only [abs_one]; exact_mod_cast hN
    · simp
  · rw [Finset.prod_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem mem_products_200_of_mem_20 {F : Type} [Field F] {L : List F} {g : F} (hg : g ∈ boundedLaurentProducts 20 L) :
    g ∈ boundedLaurentProducts 200 L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by norm_num), rfl⟩

theorem block_symbol_mem_cone_generators {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    weightedSymbol D δ (reorderCoordinates ζ i a) ∈ comparisonList D δ a ζ := by
  unfold comparisonList
  refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  refine List.mem_flatMap.2 ⟨0, List.mem_finRange 0, ?_⟩
  refine List.mem_append.2 (Or.inl ?_)
  simp [kleinFourPermute]

theorem direction_two_lt_one {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNonzero : (2 : F) ≠ 0 := two_ne_zero
  have e : S.w d 2 = S.projectedUnitValuation 2 := by
    refine eq_of_dim_order_eq ((Valuation.ne_zero_iff _).2 hNonzero) ((Valuation.ne_zero_iff _).2 hNonzero)
      (S.size d 2) ?_
    rw [S.real2 2, h2, S.const d 2]
  rw [e]
  simpa using S.small

theorem full_block_across_edge (hC : Choice) (hE : EquivalentValuationsAgree) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (X : Γ) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (htop : Top (C.S x') a (algebraMap K F z) X) (i : Fin 3)
    (h : ValuationAdmissibility D ((C.S x).w d) ((C.S x).δ d) (reorderCoordinates (algebraMap K F z) i a) X) :
    ValuationAdmissibility D ((C.S x').w d') ((C.S x').δ d') (reorderCoordinates (algebraMap K F z) i a) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, hDist8⟩ := C.edge _ _ he
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hElim2 := htop.2.2.2 d'
  have hX : X ≠ 0 := htop.1.1
  have hXAux2 : secondaryOrder X = 0 := htop.1.2.1
  have hapAux := (C.S x').ap d'
  change (C.S x).δ d = (C.S x').δ d' at hδ
  rw [← hδ] at hElim2 hapAux ⊢
  have hR : ∀ g ∈ pairing_radical_bound D ((C.S x).δ d) a (algebraMap K F z),
      ((C.S x).w d g = 0 ↔ (C.S x').w d' g = 0) ∧ secondaryOrder ((C.S x').w d' g) = -secondaryOrder ((C.S x).w d g) ∧
        size2 ((C.S x').w d' g) = size2 ((C.S x).w d g) - len * secondaryOrder ((C.S x).w d g) := by
    intro g hg
    have hm := hDist8 g hg
    exact ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], hm.1, hm.2.1⟩
  have hMLe2 := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z) hz' ha
    (fun g hg => (hDist8 g hg).2.2)
  have hCBound := hC K F D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
    (direction_two_lt_one (C.S x) d) ((C.S x).ap d) hz' ha
  have hCEstimate := hC K F D ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (direction_two_lt_one (C.S x') d') hapAux hz' ha
  obtain ⟨⟨s, hr, hz2, -⟩, hnb⟩ := h
  have hr' : IsAdmissibleBlock D ((C.S x').w d') ((C.S x).δ d) (selectedColumn a (algebraMap K F z) (i, s)) :=
    ((hMLe2.2 (i, s)).1).1 hr
  obtain ⟨hx1, -⟩ := (hCBound (i, s)).2 hr
  obtain ⟨hxLower, hOneLeN2, -⟩ := (hCEstimate (i, s)).2 hr'
  obtain ⟨g, hg, hxg, hBasicOpenAux⟩ := hMLe2.1 _ (Or.inl rfl)
  have hX2 : secondaryOrder (X ^ 2) = 0 := by rw [(dim_order_pow hX 2).2, hXAux2]; simp
  have hGauge : (C.S x).w d g = X ^ 2 := by rw [← hxg, hx1]; exact hz2
  have hTransportVal : (C.S x').w d' g = (C.S x).w d g :=
    eq_of_transport_order_zero (hR g hg).1 (hR g hg).2.1 (hR g hg).2.2 (by rw [hGauge]; exact hX2)
  refine ⟨⟨s, hr', ?_, ?_⟩, ?_⟩
  · change primaryBoundSquared D _ _ (selectedColumn a (algebraMap K F z) (i, s)) = X ^ 2
    rw [← hxLower, hBasicOpenAux, hTransportVal, hGauge]
  · change secondaryBound D _ _ (selectedColumn a (algebraMap K F z) (i, s)) ≤ _
    rw [← hOneLeN2]
    exact hElim2
  · rcases hnb with hnb | hnb
    · left
      have hq := (hMLe2.2 (i, false)).2.2
      have hs : selectedColumn a (algebraMap K F z) (i, false) = reorderCoordinates (algebraMap K F z) i a := by
        simp [selectedColumn, homogeneous_vanish_of_generic]
      rw [hs] at hq
      obtain ⟨g1, hg1, e1, e1_2⟩ := hq _ (Or.inr (Or.inr (Or.inr rfl)))
      obtain ⟨g2, hg2, e2, hGramEq2⟩ := hq _ (Or.inr (Or.inl rfl))
      have h1 := hR g1 (mem_products_200_of_mem_20 hg1)
      have h2 := hR g2 (mem_products_200_of_mem_20 hg2)
      rw [e1_2, hGramEq2]
      exact pow_eq_of_edge_transport (n := 8) (by norm_num) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
        (by rw [← e1, ← e2]; exact hnb)
    · right
      have hm : weightedSymbol D ((C.S x).δ d) (reorderCoordinates (algebraMap K F z) i a) ∈
          pairing_radical_bound D ((C.S x).δ d) a (algebraMap K F z) :=
        mem_bounded_products_of_mem2 (by norm_num) (block_symbol_mem_cone_generators D _ a _ i)
      rw [eq_of_transport_order_zero (hR _ hm).1 (hR _ hm).2.1 (hR _ hm).2.2 (by rw [hnb]; exact hXAux2)]
      exact hnb

theorem dim_coe2 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold size2
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem valuation_order_coe3 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem dim_order_one2 : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, dim_coe2, valuation_order_coe3]
  exact ⟨rfl, neg_zero⟩

theorem mul_dim_order_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, dim_coe2, dim_coe2, dim_coe2,
    valuation_order_coe3, valuation_order_coe3, valuation_order_coe3]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem div_dim_order_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x / y) = size2 x - size2 y ∧ secondaryOrder (x / y) = secondaryOrder x - secondaryOrder y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div, dim_coe2, dim_coe2, dim_coe2,
    valuation_order_coe3, valuation_order_coe3, valuation_order_coe3]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 - (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem pow_dim_order_eq {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    size2 (x ^ n) = n * size2 x ∧ secondaryOrder (x ^ n) = n * secondaryOrder x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact dim_order_one2
  | succ n ih =>
    rw [pow_succ, (mul_dim_order_eq (pow_ne_zero _ hx) hx).1,
      (mul_dim_order_eq (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem dim_le_of_le {x y : Γ} (hx : x ≠ 0) (hxy : x ≤ y) : size2 x ≤ size2 y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr hx) hxy).ne'
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [dim_coe2, dim_coe2]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))

theorem valuation_eq_one_of_eighth_pow_neg_one {F : Type} [Field F] (v : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : v ζ = 1 := by
  have hMulLe33 : v ζ ^ 8 = 1 := by rw [← v.map_pow, hz, v.map_neg, v.map_one]
  have h0 : v ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at hMulLe33
    exact zero_ne_one hMulLe33
  have hp := pow_dim_order_eq h0 8
  rw [hMulLe33, dim_order_one2.1, dim_order_one2.2] at hp
  apply eq_of_dim_order_eq h0 one_ne_zero
  · rw [dim_order_one2.1]
    have := hp.1
    push_cast at this
    linarith
  · rw [dim_order_one2.2]
    have := hp.2
    push_cast at this
    omega

theorem max_dim_zero_congr {x y x' y' : Γ} (hx : size2 x = size2 x' ∧ (x = 0 ↔ x' = 0))
    (hy : size2 y = size2 y' ∧ (y = 0 ↔ y' = 0)) :
    size2 (max x y) = size2 (max x' y') ∧ (max x y = 0 ↔ max x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have hAtZero : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have hFirst : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : max x y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left x y)).ne'
  have hm' : max x' y' ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr hAtZero) (le_max_left x' y')).ne'
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    exact hy.1
  · rw [max_eq_right h, max_eq_left h']
    have := dim_le_of_le h0 h
    have := dim_le_of_le hFirst h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_right h']
    have := dim_le_of_le h1 h
    have := dim_le_of_le hAtZero h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_left h']
    exact hx.1

theorem min_dim_zero_congr {x y x' y' : Γ} (hx : size2 x = size2 x' ∧ (x = 0 ↔ x' = 0))
    (hy : size2 y = size2 y' ∧ (y = 0 ↔ y' = 0)) :
    size2 (min x y) = size2 (min x' y') ∧ (min x y = 0 ↔ min x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, min_eq_left zero_le, min_eq_left zero_le]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, min_eq_right zero_le, min_eq_right zero_le]
    exact ⟨rfl, Iff.rfl⟩
  have hAtZero : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have hFirst : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : min x y ≠ 0 := by rcases min_choice x y with h | h <;> rw [h] <;> assumption
  have hm' : min x' y' ≠ 0 := by rcases min_choice x' y' with h | h <;> rw [h] <;> assumption
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [min_eq_left h, min_eq_left h']
    exact hx.1
  · rw [min_eq_left h, min_eq_right h']
    have := dim_le_of_le h0 h
    have := dim_le_of_le hFirst h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_left h']
    have := dim_le_of_le h1 h
    have := dim_le_of_le hAtZero h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_right h']
    exact hy.1

theorem mul_dim_zero_congr {x y x' y' : Γ} (hx : size2 x = size2 x' ∧ (x = 0 ↔ x' = 0))
    (hy : size2 y = size2 y' ∧ (y = 0 ↔ y' = 0)) :
    size2 (x * y) = size2 (x' * y') ∧ (x * y = 0 ↔ x' * y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_mul, zero_mul]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, mul_zero, mul_zero]
    exact ⟨rfl, Iff.rfl⟩
  have hAtZero : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have hFirst : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero hAtZero hFirst)⟩
  rw [(mul_dim_order_eq h0 h1).1, (mul_dim_order_eq hAtZero hFirst).1, hx.1, hy.1]

theorem div_dim_zero_congr {x y x' y' : Γ} (hx : size2 x = size2 x' ∧ (x = 0 ↔ x' = 0))
    (hy : size2 y = size2 y' ∧ (y = 0 ↔ y' = 0)) :
    size2 (x / y) = size2 (x' / y') ∧ (x / y = 0 ↔ x' / y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_div, zero_div]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, div_zero, div_zero]
    exact ⟨rfl, Iff.rfl⟩
  have hAtZero : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have hFirst : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (div_ne_zero h0 h1) (div_ne_zero hAtZero hFirst)⟩
  rw [(div_dim_order_eq h0 h1).1, (div_dim_order_eq hAtZero hFirst).1, hx.1, hy.1]

theorem pow_dim_zero_congr {x x' : Γ} (hx : size2 x = size2 x' ∧ (x = 0 ↔ x' = 0)) (n : ℕ) :
    size2 (x ^ n) = size2 (x' ^ n) ∧ (x ^ n = 0 ↔ x' ^ n = 0) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨rfl, Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_dim_zero_congr ih hx

theorem sup_dim_zero_congr {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, size2 (f i) = size2 (f' i) ∧ (f i = 0 ↔ f' i = 0)) :
    size2 (s.sup f) = size2 (s.sup f') ∧ (s.sup f = 0 ↔ s.sup f' = 0) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨rfl, Iff.rfl⟩
  · intro i s _ ih
    rw [Finset.sup_insert, Finset.sup_insert]
    exact max_dim_zero_congr (h i) ih

theorem min_ratio_dim_zero_congr {F : Type} [Field F] (v v' : Valuation F Γ)
    (hWitness : ∀ g, size2 (v g) = size2 (v' g)) (b : Fin 4 → F) :
    size2 (pairMaxRatio v b) = size2 (pairMaxRatio v' b) ∧ (pairMaxRatio v b = 0 ↔ pairMaxRatio v' b = 0) := by
  have hg : ∀ g, size2 (v g) = size2 (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨hWitness g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold pairMaxRatio n746359
  exact div_dim_zero_congr (min_dim_zero_congr (max_dim_zero_congr (hg _) (hg _))
    (max_dim_zero_congr (hg _) (hg _))) (sup_dim_zero_congr _ _ _ fun i => hg (b i))

theorem derivative_factor_dim_zero_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (hWitness : ∀ g, size2 (v g) = size2 (v' g)) (b : Fin 4 → F) :
    size2 (f670928 D v b) = size2 (f670928 D v' b) ∧ (f670928 D v b = 0 ↔ f670928 D v' b = 0) := by
  have hg : ∀ g, size2 (v g) = size2 (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨hWitness g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold f670928 n746359
  exact div_dim_zero_congr (sup_dim_zero_congr _ _ _ fun q => hg _)
    (pow_dim_zero_congr (sup_dim_zero_congr _ _ _ fun i => hg (b i)) 2)

theorem coordinate_max_ne_zero {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : n746359 v b ≠ 0 := by
  unfold n746359
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0)))
    (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ 0))).ne'

theorem min_ratio_ne_zero {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : pairMaxRatio v b ≠ 0 := by
  unfold pairMaxRatio
  refine div_ne_zero ?_ (coordinate_max_ne_zero v b hb)
  rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h]
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0))) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 2))) (le_max_left _ _)).ne'

theorem derivative_factor_ne_zero_of_matched {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ha : ArithmeticCore.ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D a) :
        f670928 D v a ≠ 0 := by
  unfold f670928
  refine div_ne_zero ?_ (pow_ne_zero _ (coordinate_max_ne_zero v a ha.ne))
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (ha.exists_nondegenerate_index 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (0, 1)))).ne'

theorem derivative_factor_unit_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, v (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) : f670928 D v b = f670928 D v a := by
  have hLabelBound : ∀ i j, v (derivativeBracket D b i j) = v (derivativeBracket D a (σ i) (σ j)) := by
    intro i j
    have h : derivativeBracket D b i j = algebraMap K F (c i) * algebraMap K F (c j) * derivativeBracket D a (σ i) (σ j) := by
      unfold derivativeBracket
      rw [hb i, hb j, Derivation.leibniz, Derivation.leibniz, D.map_algebraMap, D.map_algebraMap]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    rw [h, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hn : n746359 v b = n746359 v a := by
    unfold n746359
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      show v (b i) ≤ _
      rw [hb i, map_mul, hc, one_mul]
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro i _
      show v (a i) ≤ _
      have h1 : v (a i) = v (b (σ.symm i)) := by
        rw [hb, map_mul, hc, one_mul, Equiv.apply_symm_apply]
      rw [h1]
      exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ _)
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    show v (derivativeBracket D b q.1 q.2) ≤ _
    rw [hLabelBound]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le
    intro q _
    show v (derivativeBracket D a q.1 q.2) ≤ _
    have h1 : v (derivativeBracket D a q.1 q.2) = v (derivativeBracket D b (σ.symm q.1) (σ.symm q.2)) := by
      rw [hLabelBound, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h1]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))

theorem weighted_block_base_unit_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (i : Fin 3) : ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K),
      (∀ j, c j = 1 ∨ c j = z) ∧
        ∀ j, reorderCoordinates (algebraMap K F z) i a j = algebraMap K F (c j) * a (σ j) := by
  fin_cases i
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    simp [reorderCoordinates]
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    fin_cases j <;> simp [reorderCoordinates, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, z, 1, z], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp
    · fin_cases j <;> simp [reorderCoordinates, Equiv.swap_apply_of_ne_of_ne]

theorem derivative_factor_weighted_block {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (i : Fin 3) : f670928 D v (reorderCoordinates (algebraMap K F z) i a) = f670928 D v a := by
  have hWitness : v (algebraMap K F z) = 1 :=
    valuation_eq_one_of_eighth_pow_neg_one v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, c, hc, hb⟩ := weighted_block_base_unit_perm a z i
  refine derivative_factor_unit_perm D v a _ σ c (fun j => ?_) hb
  rcases hc j with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hWitness

theorem weighted_block_entries_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : ∀ j, a j ≠ 0) (i : Fin 3) :
    ∀ j, reorderCoordinates (algebraMap K F z) i a j ≠ 0 := by
  have hZNeZero : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  obtain ⟨σ, c, hc, hb⟩ := weighted_block_base_unit_perm a z i
  intro j
  rw [hb j]
  refine mul_ne_zero ?_ (ha _)
  rcases hc j with h | h <;> rw [h]
  · rw [map_one]
    exact one_ne_zero
  · exact (map_ne_zero (algebraMap K F)).mpr hZNeZero

theorem bounded_products_twenty_to_two_hundred {F : Type} [Field F] (L : List F) {g : F} (h : g ∈ boundedLaurentProducts 20 L) :
    g ∈ boundedLaurentProducts 200 L := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, fun i => (he i).trans (by norm_num), rfl⟩

theorem dim_transport_of_common_witness {F : Type} [Field F] (v v' : Valuation F Γ) (T : Set F) (len : ℝ)
    (hT : ∀ g ∈ T, size2 (v' g) = size2 (v g) - len * secondaryOrder (v g))
    (f : Valuation F Γ → Γ) (hf : ∃ g ∈ T, f v = v g ∧ f v' = v' g) :
    size2 (f v') = size2 (f v) - len * secondaryOrder (f v) := by
  obtain ⟨g, hg, h1, h2⟩ := hf
  rw [h1, h2]
  exact hT g hg

theorem exists_edge_length_for_block_dims (hE : EquivalentValuationsAgree) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ ∀ i : Fin 3,
      size2 (pairMaxRatio (C.S x').projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a) *
          f670928 D (C.S x').projectedUnitValuation a) =
        size2 (pairMaxRatio (C.S x).projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a) *
            f670928 D (C.S x).projectedUnitValuation a) -
          len * secondaryOrder (pairMaxRatio ((C.S x).w d) (reorderCoordinates (algebraMap K F z) i a) * f670928 D ((C.S x).w d) a) ∧
      size2 (pairNormalizedMinorBound D (C.S x').projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a)) =
        size2 (pairNormalizedMinorBound D (C.S x).projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a)) -
          len * secondaryOrder (pairNormalizedMinorBound D ((C.S x).w d) (reorderCoordinates (algebraMap K F z) i a)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨-, len, hlen, hHouse⟩ := C.edge _ _ he
  have hT : ∀ g ∈ ArithmeticCore.ExistsOcticWithUniqueSingularRoot.pairing_radical_bound D ((C.S x).δ d) a (algebraMap K F z),
      secondaryOrder ((C.S x').w d' g) = -secondaryOrder ((C.S x).w d g) ∧
        size2 ((C.S x').w d' g) = size2 ((C.S x).w d g) - len * secondaryOrder ((C.S x).w d g) ∧
        ((C.S x).w d g ≤ 1 ↔ (C.S x').w d' g ≤ 1) := hHouse
  obtain ⟨hEBound, hTwoLeE⟩ := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg => (hT g hg).2.2)
  have hT' : ∀ g ∈ ArithmeticCore.ExistsOcticWithUniqueSingularRoot.pairing_radical_bound D ((C.S x).δ d) a (algebraMap K F z),
      size2 ((C.S x').w d' g) = size2 ((C.S x).w d g) - len * secondaryOrder ((C.S x).w d g) :=
    fun g hg => (hT g hg).2.1
  have hep := dim_transport_of_common_witness _ _ _ len hT' (fun v => f670928 D v a)
    (hEBound _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  refine ⟨len, hlen, fun i => ?_⟩
  obtain ⟨-, -, hq⟩ := hTwoLeE (i, false)
  obtain ⟨g, hg, h1, h2⟩ := hq _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hFourK := dim_transport_of_common_witness _ _ _ len hT' (fun v => pairMaxRatio v (reorderCoordinates (algebraMap K F z) i a))
    ⟨g, bounded_products_twenty_to_two_hundred _ hg, h1, h2⟩
  have hb := weighted_block_entries_ne_zero a z hz ha.ne i
  have hs0 : ∀ v : Valuation F Γ, pairMaxRatio v (reorderCoordinates (algebraMap K F z) i a) ≠ 0 :=
    fun v => min_ratio_ne_zero v _ hb
  have he0 : ∀ v : Valuation F Γ, f670928 D v a ≠ 0 := fun v => derivative_factor_ne_zero_of_matched D v a ha
  have hAtomCount2 : ∀ (y : C.V) (e : (C.S y).Dir),
      size2 (pairMaxRatio (C.S y).projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a)) =
               size2 (pairMaxRatio ((C.S y).w e) (reorderCoordinates (algebraMap K F z) i a)) ∧
        size2 (f670928 D (C.S y).projectedUnitValuation a) = size2 (f670928 D ((C.S y).w e) a) := fun y e =>
    ⟨(min_ratio_dim_zero_congr _ _ (fun g => ((C.S y).size e g).symm) _).1,
      (derivative_factor_dim_zero_congr D _ _ (fun g => ((C.S y).size e g).symm) a).1⟩
  obtain ⟨k1_2, k2⟩ := hAtomCount2 x d
  obtain ⟨hLower8, hFirstTerm⟩ := hAtomCount2 x' d'
  unfold pairNormalizedMinorBound
  rw [derivative_factor_weighted_block D _ a z hz i, derivative_factor_weighted_block D _ a z hz i,
    derivative_factor_weighted_block D _ a z hz i]
  rw [(mul_dim_order_eq (hs0 _) (he0 _)).1, (mul_dim_order_eq (hs0 _) (he0 _)).1,
    (mul_dim_order_eq (hs0 _) (he0 _)).2, (div_dim_order_eq (he0 _) (hs0 _)).1,
    (div_dim_order_eq (he0 _) (hs0 _)).1, (div_dim_order_eq (he0 _) (hs0 _)).2]
  push_cast
  constructor
  · rw [mul_add]
    linarith
  · rw [mul_sub]
    linarith

theorem valuation_order_zero5 : secondaryOrder (0 : Γ) = 0 := by
  unfold secondaryOrder
  simp

theorem valuation_order_inv5 (x : Γ) : secondaryOrder x⁻¹ = -secondaryOrder x := by
  by_cases hx : x = 0
  · subst hx
    simp [valuation_order_zero5]
  · obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    rw [← WithZero.coe_inv]
    unfold secondaryOrder
    rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
    simp only [WithZero.unzero_coe, toAdd_inv]
    rfl

theorem order_mul_zero_or_add (x y : Γ) : secondaryOrder (x * y) = 0 ∨ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  by_cases hx : x = 0
  · left
    subst hx
    simp [valuation_order_zero5]
  by_cases hy : y = 0
  · left
    subst hy
    simp [valuation_order_zero5]
  right
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd g)).2 + (ofLex (Multiplicative.toAdd h)).2) = _
  ring

theorem order_div_zero_or_sub (x y : Γ) : secondaryOrder (x / y) = 0 ∨ secondaryOrder (x / y) = secondaryOrder x - secondaryOrder y := by
  rw [div_eq_mul_inv]
  rcases order_mul_zero_or_add x y⁻¹ with h | h
  · exact Or.inl h
  · right
    rw [h, valuation_order_inv5]
    ring

theorem order_max_eq_left_or_right (x y : Γ) : secondaryOrder (max x y) = secondaryOrder x ∨
    secondaryOrder (max x y) = secondaryOrder y := by
  rcases max_choice x y with h | h <;> simp [h]

theorem order_min_eq_left_or_right (x y : Γ) : secondaryOrder (min x y) = secondaryOrder x ∨
    secondaryOrder (min x y) = secondaryOrder y := by
  rcases min_choice x y with h | h <;> simp [h]

theorem order_univ_sup_eq_zero {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Γ)
    (h : ∀ i, secondaryOrder (f i) = 0) : secondaryOrder (Finset.univ.sup f) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]
  exact h i

theorem eighth_root_neg_one_has_value_one {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have hMulLe33 : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · have := pow_lt_one₀ (zero_le : (0 : Γ) ≤ w ζ) h1 (n := 8) (by norm_num)
    rw [hMulLe33] at this
    exact absurd this (lt_irrefl 1)
  · exact h1
  · have := one_lt_pow₀ h1 (n := 8) (by norm_num)
    rw [hMulLe33] at this
    exact absurd this (lt_irrefl 1)

theorem weighted_block_scaled_perm {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F), (∀ j, reorderCoordinates ζ i a j = c j * a (σ j)) ∧
      ∀ j, c j = 1 ∨ c j = ζ := by
  fin_cases i
  · exact ⟨Equiv.refl _, fun _ => 1, fun j => by simp [reorderCoordinates], fun _ => Or.inl rfl⟩
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun j => ?_, fun _ => Or.inl rfl⟩
    fin_cases j <;> simp [reorderCoordinates, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, ζ, 1, ζ], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp [reorderCoordinates, Equiv.swap_apply_of_ne_of_ne]
    · fin_cases j <;> simp

theorem max_and_derivative_factor_unit_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F)
    (hb : ∀ j, b j = c j * a (σ j)) (hc : ∀ j, w (c j) = 1 ∧ D (c j) = 0) :
    n746359 w b = n746359 w a ∧ f670928 D w b = f670928 D w a := by
  have hw : ∀ j, w (b j) = w (a (σ j)) := fun j => by rw [hb, map_mul, (hc j).1, one_mul]
  have hLabelBound : ∀ p q, w (derivativeBracket D b p q) = w (derivativeBracket D a (σ p) (σ q)) := by
    intro p q
    have : derivativeBracket D b p q = c p * c q * derivativeBracket D a (σ p) (σ q) := by
      simp only [derivativeBracket, hb, Derivation.leibniz, (hc p).2, (hc q).2, smul_eq_mul]
      ring
    rw [this, map_mul, map_mul, (hc p).1, (hc q).1, one_mul, one_mul]
  have hn : n746359 w b = n746359 w a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun j _ => (hw j).symm ▸
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ j))
    · refine Finset.sup_le fun j _ => ?_
      have := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ (σ.symm j))
      simpa [hw] using this
  refine ⟨hn, ?_⟩
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (hLabelBound q.1 q.2).symm ▸
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))
    simpa [hLabelBound] using this

theorem min_ratio_eq_min_swapped {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : pairMaxRatio w b = min (e721402 w b) (e721402 w (swapPairs3 b)) := by
  have hn : n746359 w (swapPairs3 b) = n746359 w b :=
    (max_and_derivative_factor_unit_perm D w b (swapPairs3 b) ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) (fun _ => 1)
      (fun j => by fin_cases j <;> simp [swapPairs3, Equiv.swap_apply_of_ne_of_ne])
      (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)).1
  have hmono : Monotone fun x : Γ => x / n746359 w b := fun x y hxy => by
    simp only [div_eq_mul_inv]
    rw [mul_comm x, mul_comm y]
    exact mul_le_mul_right hxy _
  unfold pairMaxRatio e721402
  rw [hn]
  simpa [swapPairs3] using hmono.map_min

theorem block_orders_nonneg_of_boundary_or_step (hF : BoundaryValuationNonneg) (hN : BoxIntegrality) (K F :
    Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (B : Set F) (hz : z ^ 8 = -1) (ha :
        NondegenerateSolution D a) (hm : HasBalancedPairMaxima K a)
    (hb : base_proof D a ⊆ B) (d : S.Dir)
    (hd : S.HasStableIntegralSubalgebra B d ∨ ∃ n : ℤ, 0 ≤ n ∧ S.hasCompatibleOrderValuation (pairing_radical_bound D
        (S.δ d) a (algebraMap K F z)) n d) (i : Fin 3) :
    0 ≤ secondaryOrder (pairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) i a) * f670928 D (S.w d) a) ∧
      0 ≤ secondaryOrder (pairNormalizedMinorBound D (S.w d) (reorderCoordinates (algebraMap K F z) i a)) := by
  have hz8 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := eighth_root_neg_one_has_value_one _ _ hz8
  have hDerivAlg : D (algebraMap K F z) = 0 := D.map_algebraMap z
  obtain ⟨σ, c, hFrameCond, hc⟩ := weighted_block_scaled_perm (algebraMap K F z) a i
  have hc' : ∀ j, S.w d (c j) = 1 ∧ D (c j) = 0 := fun j => by
    rcases hc j with h | h <;> rw [h]
    · exact ⟨map_one _, D.map_one_eq_zero⟩
    · exact ⟨hζ, hDerivAlg⟩
  have hRewrite2 := max_and_derivative_factor_unit_perm D (S.w d) a _ σ c hFrameCond hc'
  have key : secondaryOrder (pairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) i a)) = 0 ∧
      0 ≤ secondaryOrder (f670928 D (S.w d) a) := by
    rcases hd with hVanish | ⟨n, hn, productConfig⟩
    · have h := (hF K F D S a z 1 hz ha d B hb hVanish).2.2
      have haj : ∀ j, secondaryOrder (S.w d (a j)) = 0 := fun j => h _ ⟨j, j, Or.inl rfl⟩
      have hfEq : ∀ j, secondaryOrder (S.w d (reorderCoordinates (algebraMap K F z) i a j)) = 0 := fun j => by
        rw [hFrameCond j, map_mul, (hc' j).1, one_mul]
        exact haj _
      have hnA : secondaryOrder (n746359 (S.w d) a) = 0 := order_univ_sup_eq_zero _ haj
      have hMaxValAux : secondaryOrder (n746359 (S.w d) a ^ 2) = 0 := by
        rw [pow_two]
        rcases order_mul_zero_or_add (n746359 (S.w d) a) (n746359 (S.w d) a) with h1 | h1 <;> omega
      constructor
      · unfold pairMaxRatio
        rw [hRewrite2.1]
        have hm : secondaryOrder (min (max (S.w d (reorderCoordinates (algebraMap K F z) i a 0))
            (S.w d (reorderCoordinates (algebraMap K F z) i a 1))) (max (S.w d (reorderCoordinates (algebraMap K F z) i a 2))
            (S.w d (reorderCoordinates (algebraMap K F z) i a 3)))) = 0 := by
          rcases order_min_eq_left_or_right (max (S.w d (reorderCoordinates (algebraMap K F z) i a 0))
            (S.w d (reorderCoordinates (algebraMap K F z) i a 1))) (max (S.w d (reorderCoordinates (algebraMap K F z) i a 2))
            (S.w d (reorderCoordinates (algebraMap K F z) i a 3))) with h1 | h1 <;> rw [h1]
          · rcases order_max_eq_left_or_right (S.w d (reorderCoordinates (algebraMap K F z) i a 0))
              (S.w d (reorderCoordinates (algebraMap K F z) i a 1)) with h2 | h2 <;> rw [h2] <;> exact hfEq _
          · rcases order_max_eq_left_or_right (S.w d (reorderCoordinates (algebraMap K F z) i a 2))
              (S.w d (reorderCoordinates (algebraMap K F z) i a 3)) with h2 | h2 <;> rw [h2] <;> exact hfEq _
        rcases order_div_zero_or_sub _ (n746359 (S.w d) a) with h1 | h1 <;> omega
      · unfold f670928
        have hs : secondaryOrder (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2)) = 0 :=
          order_univ_sup_eq_zero _ fun q => h _ ⟨q.1, q.2, Or.inr (Or.inr (Or.inr rfl))⟩
        rcases order_div_zero_or_sub
          (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
          (n746359 (S.w d) a ^ 2) with h1 | h1 <;> omega
    · have h := hN K F D S a z 1 hz ha hm d n hn productConfig
      have h0 := (h.2.2.2 (i, false)).1
      have h1 := (h.2.2.2 (i, true)).1
      simp only [selectedColumn, homogeneous_vanish_of_generic] at h0 h1
      refine ⟨?_, h.2.2.1⟩
      rw [min_ratio_eq_min_swapped D]
      rcases order_min_eq_left_or_right (e721402 (S.w d) (reorderCoordinates (algebraMap K F z) i a))
        (e721402 (S.w d) (swapPairs3 (reorderCoordinates (algebraMap K F z) i a))) with h2 | h2 <;> rw [h2]
      · exact h0
      · exact h1
  obtain ⟨hs, he⟩ := key
  unfold pairNormalizedMinorBound
  rw [hRewrite2.2]
  constructor
  · rcases order_mul_zero_or_add (pairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) i a)) (f670928 D (S.w d) a)
      with h | h <;> omega
  · rcases order_div_zero_or_sub (f670928 D (S.w d) a) (pairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) i a))
      with h | h <;> omega

theorem dim_order_coe (m : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 ∧
      secondaryOrder (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  unfold size2 secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp

theorem exists_coe_of_ne_zero {γ : Γ} (h : γ ≠ 0) :
    ∃ m : Multiplicative (ℝ ×ₗ ℤ), (m : Γ) = γ :=
  ⟨_, WithZero.coe_unzero h⟩

theorem ne_zero_of_le_of_ne_zero {γ γ' : Γ} (h : γ ≠ 0) (hle : γ ≤ γ') : γ' ≠ 0 := by
  rintro rfl
  exact h (le_antisymm hle zero_le)

theorem le_iff_dim_order2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ size2 γ < size2 γ' ∨ size2 γ = size2 γ' ∧ secondaryOrder γ' ≤ secondaryOrder γ := by
  obtain ⟨m, rfl⟩ := exists_coe_of_ne_zero h
  obtain ⟨m', rfl⟩ := exists_coe_of_ne_zero h'
  rw [(dim_order_coe m).1, (dim_order_coe m').1, (dim_order_coe m).2,
    (dim_order_coe m').2, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem dim_mono_on_nonzero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    size2 γ ≤ size2 γ' := by
  rcases (le_iff_dim_order2 h h').1 hle with h1 | ⟨h1, -⟩
  · exact h1.le
  · exact h1.le

theorem nonzero_mul_dim_order {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    size2 (γ * γ') = size2 γ + size2 γ' ∧ secondaryOrder (γ * γ') = secondaryOrder γ + secondaryOrder γ' := by
  obtain ⟨m, rfl⟩ := exists_coe_of_ne_zero h
  obtain ⟨m', rfl⟩ := exists_coe_of_ne_zero h'
  rw [← WithZero.coe_mul, (dim_order_coe _).1, (dim_order_coe _).2,
    (dim_order_coe m).1, (dim_order_coe m).2, (dim_order_coe m').1,
    (dim_order_coe m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 + (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem nonzero_div_dim_order {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    size2 (γ / γ') = size2 γ - size2 γ' ∧ secondaryOrder (γ / γ') = secondaryOrder γ - secondaryOrder γ' := by
  obtain ⟨m, rfl⟩ := exists_coe_of_ne_zero h
  obtain ⟨m', rfl⟩ := exists_coe_of_ne_zero h'
  rw [← WithZero.coe_div, (dim_order_coe _).1, (dim_order_coe _).2,
    (dim_order_coe m).1, (dim_order_coe m).2, (dim_order_coe m').1,
    (dim_order_coe m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 - (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem dim_max_of_ne_zero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (max x y) = max (size2 x) (size2 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (dim_mono_on_nonzero hx hy h)]
  · rw [max_eq_left h, max_eq_left (dim_mono_on_nonzero hy hx h)]

theorem dim_min_of_ne_zero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (min x y) = min (size2 x) (size2 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (dim_mono_on_nonzero hx hy h)]
  · rw [min_eq_right h, min_eq_right (dim_mono_on_nonzero hy hx h)]

theorem max_nonzero_dim_congr {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ size2 x = size2 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ size2 y = size2 y') :
    max x y ≠ 0 ∧ max x' y' ≠ 0 ∧ size2 (max x y) = size2 (max x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6⟩ := hy
  refine ⟨ne_zero_of_le_of_ne_zero h1 (le_max_left _ _), ne_zero_of_le_of_ne_zero h2 (le_max_left _ _), ?_⟩
  rw [dim_max_of_ne_zero h1 h4, dim_max_of_ne_zero h2 h5, h3, h6]

theorem min_nonzero_dim_congr {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ size2 x = size2 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ size2 y = size2 y') :
    min x y ≠ 0 ∧ min x' y' ≠ 0 ∧ size2 (min x y) = size2 (min x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [dim_min_of_ne_zero h1 h4, dim_min_of_ne_zero h2 h5, h3, h6]

theorem div_nonzero_dim_congr {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ size2 x = size2 x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ size2 y = size2 y') :
    x / y ≠ 0 ∧ x' / y' ≠ 0 ∧ size2 (x / y) = size2 (x' / y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6⟩ := hy
  refine ⟨div_ne_zero h1 h4, div_ne_zero h2 h5, ?_⟩
  rw [(nonzero_div_dim_order h1 h4).1, (nonzero_div_dim_order h2 h5).1, h3, h6]

theorem sq_nonzero_dim_congr {x x' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ size2 x = size2 x') :
    x ^ 2 ≠ 0 ∧ x' ^ 2 ≠ 0 ∧ size2 (x ^ 2) = size2 (x' ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨pow_ne_zero _ h1, pow_ne_zero _ h2, ?_⟩
  rw [pow_two, pow_two, (nonzero_mul_dim_order h1 h1).1, (nonzero_mul_dim_order h2 h2).1, h3]

theorem valuation_sup_nonzero_dim_congr {F ι : Type} [Field F] (s : Finset ι) (u v : Valuation F Γ)
    (f : ι → F) (hs : ∀ g, size2 (u g) = size2 (v g)) (q0 : ι) (h0 : q0 ∈ s) (hqPos2 : f q0 ≠ 0) :
    (s.sup fun q => u (f q)) ≠ 0 ∧ (s.sup fun q => v (f q)) ≠ 0 ∧
      size2 (s.sup fun q => u (f q)) = size2 (s.sup fun q => v (f q)) := by
  have hNonzero : s.Nonempty := ⟨q0, h0⟩
  obtain ⟨hFirstProduct, hqLower, e1⟩ := Finset.exists_mem_eq_sup s hNonzero fun q => u (f q)
  obtain ⟨hSecondProduct, hTwoLe7, e2⟩ := Finset.exists_mem_eq_sup s hNonzero fun q => v (f q)
  have a1 : v (f hFirstProduct) ≤ v (f hSecondProduct) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) hqLower
  have a2 : u (f hSecondProduct) ≤ u (f hFirstProduct) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) hTwoLe7
  have a3 : u (f q0) ≤ u (f hFirstProduct) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) h0
  have hMulLeftLe : v (f q0) ≤ v (f hSecondProduct) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) h0
  have n1 : u (f hFirstProduct) ≠ 0 := ne_zero_of_le_of_ne_zero ((u.ne_zero_iff).2 hqPos2) a3
  have hFirstBound4 : v (f hSecondProduct) ≠ 0 := ne_zero_of_le_of_ne_zero ((v.ne_zero_iff).2 hqPos2) hMulLeftLe
  have hValAux10 : v (f hFirstProduct) ≠ 0 := (v.ne_zero_iff).2 ((u.ne_zero_iff).1 n1)
  have hDegBound17 : u (f hSecondProduct) ≠ 0 := (u.ne_zero_iff).2 ((v.ne_zero_iff).1 hFirstBound4)
  rw [e1, e2]
  refine ⟨n1, hFirstBound4, le_antisymm ?_ ?_⟩
  · rw [hs]; exact dim_mono_on_nonzero hValAux10 hFirstBound4 a1
  · rw [← hs]; exact dim_mono_on_nonzero hDegBound17 n1 a2

theorem valuation_sup_order_zero {F ι : Type} [Field F] (s : Finset ι) (v : Valuation F Γ)
    (f : ι → F) (hWitness : ∀ g, secondaryOrder (v g) = 0) (hNonzero : s.Nonempty) :
    secondaryOrder (s.sup fun q => v (f q)) = 0 := by
  obtain ⟨hFirstProduct, -, e1⟩ := Finset.exists_mem_eq_sup s hNonzero fun q => v (f q)
  rw [e1]
  exact hWitness _

theorem max_min_order_zero {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) :
    secondaryOrder (max x y) = 0 ∧ secondaryOrder (min x y) = 0 := by
  constructor
  · rcases max_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption

theorem div_nonzero_order_zero {x y : Γ} (hx : x ≠ 0 ∧ secondaryOrder x = 0) (hy : y ≠ 0 ∧ secondaryOrder y = 0) :
    x / y ≠ 0 ∧ secondaryOrder (x / y) = 0 := by
  refine ⟨div_ne_zero hx.1 hy.1, ?_⟩
  rw [(nonzero_div_dim_order hx.1 hy.1).2, hx.2, hy.2, sub_zero]

theorem sq_nonzero_order_zero {x : Γ} (hx : x ≠ 0 ∧ secondaryOrder x = 0) : x ^ 2 ≠ 0 ∧ secondaryOrder (x ^ 2) = 0 := by
  refine ⟨pow_ne_zero _ hx.1, ?_⟩
  rw [pow_two, (nonzero_mul_dim_order hx.1 hx.1).2, hx.2, add_zero]

theorem correction_coeff_nonzero_dim_congr {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u v : Valuation F Γ) (b : Fin 4 → F)
    (hs : ∀ g, size2 (u g) = size2 (v g)) (hb : ∀ k, b k ≠ 0) (hp : derivativeBracket D b 0 1 ≠ 0) :
    pairNormalizedMinorBound D u b ≠ 0 ∧ pairNormalizedMinorBound D v b ≠ 0 ∧ size2 (pairNormalizedMinorBound D u b) =
        size2 (pairNormalizedMinorBound D v b) := by
  have base : ∀ k, u (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ size2 (u (b k)) = size2 (v (b k)) :=
    fun k => ⟨(u.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), hs _⟩
  have hA : (Finset.univ.sup fun k : Fin 4 => u (b k)) ≠ 0 ∧
      (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      size2 (Finset.univ.sup fun k : Fin 4 => u (b k)) =
        size2 (Finset.univ.sup fun k : Fin 4 => v (b k)) :=
    valuation_sup_nonzero_dim_congr Finset.univ u v b hs 0 (Finset.mem_univ _) (hb 0)
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (derivativeBracket D b q.1 q.2)) ≠ 0 ∧
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D b q.1 q.2)) ≠ 0 ∧
      size2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (derivativeBracket D b q.1 q.2)) =
        size2 (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D b q.1 q.2)) :=
    valuation_sup_nonzero_dim_congr Finset.univ u v (fun q : Fin 4 × Fin 4 => derivativeBracket D b q.1 q.2) hs (0, 1)
      (Finset.mem_univ _) hp
  have hM := min_nonzero_dim_congr (max_nonzero_dim_congr (base 0) (base 1))
    (max_nonzero_dim_congr (base 2) (base 3))
  exact div_nonzero_dim_congr (div_nonzero_dim_congr hS (sq_nonzero_dim_congr hA))
    (div_nonzero_dim_congr hM hA)

theorem correction_coeff_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hWitness : ∀ g, secondaryOrder (v g) = 0)
    (hb : ∀ k, b k ≠ 0) (hp : derivativeBracket D b 0 1 ≠ 0) : secondaryOrder (pairNormalizedMinorBound D v b) = 0 := by
  have hA : (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      secondaryOrder (Finset.univ.sup fun k : Fin 4 => v (b k)) = 0 :=
    ⟨(valuation_sup_nonzero_dim_congr Finset.univ v v b (fun _ => rfl) 0 (Finset.mem_univ _) (hb 0)).1,
      valuation_sup_order_zero Finset.univ v b hWitness Finset.univ_nonempty⟩
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D b q.1 q.2)) ≠ 0 ∧
      secondaryOrder (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D b q.1 q.2)) = 0 :=
    ⟨(valuation_sup_nonzero_dim_congr Finset.univ v v (fun q : Fin 4 × Fin 4 => derivativeBracket D b q.1 q.2)
        (fun _ => rfl) (0, 1) (Finset.mem_univ _) hp).1,
      valuation_sup_order_zero Finset.univ v (fun q : Fin 4 × Fin 4 => derivativeBracket D b q.1 q.2) hWitness
        Finset.univ_nonempty⟩
  have base : ∀ k, v (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ size2 (v (b k)) = size2 (v (b k)) :=
    fun k => ⟨(v.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), rfl⟩
  have hM : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 ∧
      secondaryOrder (min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3)))) = 0 :=
    ⟨(min_nonzero_dim_congr (max_nonzero_dim_congr (base 0) (base 1))
        (max_nonzero_dim_congr (base 2) (base 3))).1,
      (max_min_order_zero (max_min_order_zero (hWitness (b 0)) (hWitness (b 1))).1
        (max_min_order_zero (hWitness (b 2)) (hWitness (b 3))).1).2⟩
  exact (div_nonzero_order_zero (div_nonzero_order_zero hS (sq_nonzero_order_zero hA))
    (div_nonzero_order_zero hM hA)).2

theorem matched_basic_swap_middle {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : NondegenerateSolution D a) :
    NondegenerateSolution D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨heq, hNonzero, ⟨one_le_I_one, three_le_two_pow_I_one, one_le_Co⟩, hMapEq⟩ := ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · show a 0 ^ 8 + a 3 ^ 8 = a 2 ^ 8 + a 1 ^ 8
    linear_combination heq
  · intro k
    fin_cases k
    exacts [hNonzero 0, hNonzero 2, hNonzero 1, hNonzero 3]
  · exact ⟨three_le_two_pow_I_one, one_le_I_one, one_le_Co⟩
  · intro r s hrs
    have hσ : Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
    have e : derivativeBracket D ![a 0, a 2, a 1, a 3] r s =
        derivativeBracket D a ((![0, 2, 1, 3] : Fin 4 → Fin 4) r) ((![0, 2, 1, 3] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> rfl
    rw [e]
    exact hMapEq _ _ (hσ.ne hrs)

theorem matched_basic_twisted_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : NondegenerateSolution D a) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hDerivAlg : D ζ = 0) : NondegenerateSolution D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨heq, hNonzero, ⟨one_le_I_one, three_le_two_pow_I_one, one_le_Co⟩, hMapEq⟩ := ha
  have hZetaNeZero : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 = (ζ * a 3) ^ 8 + a 2 ^ 8
    linear_combination heq + (a 1 ^ 8 - a 3 ^ 8) * hζ
  · intro k
    fin_cases k
    exacts [hNonzero 0, mul_ne_zero hZetaNeZero (hNonzero 3), hNonzero 2, mul_ne_zero hZetaNeZero (hNonzero 1)]
  · show a 0 ^ 8 ≠ (ζ * a 3) ^ 8
    intro h
    apply one_le_Co
    linear_combination h + a 3 ^ 8 * hζ
  · exact three_le_two_pow_I_one
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 ≠ 0
    intro h
    apply one_le_I_one
    linear_combination h - a 1 ^ 8 * hζ
  · intro r s hrs
    have hσ : Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 4) := by decide
    have hc : ∀ r, (![1, ζ, 1, ζ] : Fin 4 → F) r ≠ 0 := by
      intro r
      fin_cases r
      exacts [one_ne_zero, hZetaNeZero, one_ne_zero, hZetaNeZero]
    have e : derivativeBracket D ![a 0, ζ * a 3, a 2, ζ * a 1] r s =
        (![1, ζ, 1, ζ] : Fin 4 → F) r * (![1, ζ, 1, ζ] : Fin 4 → F) s *
          derivativeBracket D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) r) ((![0, 3, 2, 1] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> simp [derivativeBracket, Derivation.leibniz, hDerivAlg] <;> ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (hc r) (hc s)) (hMapEq _ _ (hσ.ne hrs))

theorem matched_basic_weighted_block {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (i : Fin 3) : NondegenerateSolution D (reorderCoordinates (algebraMap K F z) i a) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  fin_cases i
  · exact ha
  · exact matched_basic_swap_middle D a ha
  · exact matched_basic_twisted_swap D a ha _ hζ (D.map_algebraMap z)

theorem weighted_block_correction_bounds (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (i : Fin 3) :
    NondegenerateSolution D (reorderCoordinates (algebraMap K F z) i a) ∧
        pairNormalizedMinorBound D S.projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a) ≠ 0 ∧
      secondaryOrder (pairNormalizedMinorBound D S.projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a)) = 0 ∧
      ∀ d, 0 ≤ secondaryOrder (pairNormalizedMinorBound D (S.w d) (reorderCoordinates (algebraMap K F z) i a)) →
        pairNormalizedMinorBound D (S.w d) (reorderCoordinates (algebraMap K F z) i a) ≤
            pairNormalizedMinorBound D S.projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a) := by
  have hSolution := matched_basic_weighted_block D a z hz ha i
  have hb := hSolution.ne
  have hp := hSolution.exists_nondegenerate_index 0 1 (by decide)
  have h0 := correction_coeff_nonzero_dim_congr D S.projectedUnitValuation S.projectedUnitValuation _ (fun _ => rfl) hb hp
  have reduction_main2 := correction_coeff_order_zero D S.projectedUnitValuation _ S.real2 hb hp
  refine ⟨hSolution, h0.1, reduction_main2, fun d hd => ?_⟩
  obtain ⟨hn1, hn2, hl⟩ := correction_coeff_nonzero_dim_congr D (S.w d) S.projectedUnitValuation _ (S.size d) hb hp
  exact (le_iff_dim_order2 hn1 hn2).2 (Or.inr ⟨hl, by rw [reduction_main2]; exact hd⟩)

end block_propagation_reduction

theorem block_propagation_reduction : SegmentOrFlatReduction := by
  intro hC hT hF hN hMLe2 hE hO hNondegF hNSpec2 hSp K F _ _ _ _ _ D a z B C hz ha hm hb hKey5
  obtain ⟨⟨originalWittFamily, hTest⟩, X, ⟨x0, hTopPos⟩, imported_bound_spec⟩ := hE K F D a z B C hz ha hm hb hKey5
  have hX : X ≠ 0 := hTopPos.1.1
  have hXAux2 : secondaryOrder X = 0 := hTopPos.1.2.1
  have step : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
      selectedPrimaryBoundSquared D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Top (C.S x') a (algebraMap K F z) X :=
    fun x d x' d' he h => imported_bound_spec x' (block_propagation_reduction.base_value_eq_sq_across_edge hT
        hMLe2 K F D a z B C hz ha X hX hXAux2 x x' d d' he h)
  refine ⟨X, hX, ?_⟩
  rcases block_propagation_reduction.segment_or_block_of_top hC K F D (C.S x0) a z X hz ha hTopPos with hout | ⟨i, hBlock4⟩
  · left
    have hVanish5 : ∀ x, IsSelectionBound D (C.S x).projectedUnitValuation (C.S x).δ0 a (algebraMap K F z) X ∧
        Top (C.S x) a (algebraMap K F z) X := by
      refine block_propagation_reduction.vertex_induction_of_edge C _ ?_ x0 ⟨hout, hTopPos⟩
      rintro x d x' d' he ⟨hxBound6, htx⟩
      have reduction_main2 := hO K F D (C.S x) a z X hz ha htx hxBound6 d
      have ht' := step x d x' d' he reduction_main2.2.1
      refine ⟨⟨?_, ht'.2.1, ht'.2.2.1⟩, ht'⟩
      rintro ⟨q, hq⟩
      obtain ⟨s, hs⟩ := ((hT K F D (C.S x') a z X hz ha).2 d').2.2 q.1 ⟨q.2, hq⟩
      exact reduction_main2.1 ⟨(q.1, s), (block_propagation_reduction.block_condition_iff_across_edge hMLe2 K
          F D a z B C hz ha x x' d d' he (q.1, s)).2 hs⟩
    intro x d
    exact hO K F D (C.S x) a z X hz ha (hVanish5 x).2 (hVanish5 x).1 d
  · by_cases hDistBound : ValuationAdmissibility D (C.S x0).projectedUnitValuation (C.S x0).δ0 (reorderCoordinates
      (algebraMap K F z) i a) X
    · right
      have hFlat3 : ∀ x, Flat (C.S x) (reorderCoordinates (algebraMap K F z) i a) X := by
        refine block_propagation_reduction.vertex_induction_of_edge C _ ?_ x0 (hNondegF K F D (C.S x0) a z X hz ha hTopPos i hDistBound)
        intro x d x' d' he hfx
        have hfd := hfx.2.2.2 d
        have ht' := step x d x' d' he (block_propagation_reduction.value_eq_sq_of_direction_block hC K F D (C.S x) a z X hz ha i d hfd.1)
        have hExtension17 := block_propagation_reduction.full_block_across_edge hC hMLe2 K F D a z B C hz ha X x x' d d' he ht' i hfd
        obtain ⟨s, hs, -, -⟩ := hExtension17.1
        have hz' := block_propagation_reduction.base_block_of_top_direction hC hT hO K F D (C.S x') a z X hz ha ht' i s d' hs
        have hFull3 : ValuationAdmissibility D (C.S x').projectedUnitValuation (C.S x').δ0 (reorderCoordinates
            (algebraMap K F z) i a) X := by
          by_contra hn
          exact (hNSpec2 K F D (C.S x') a z X hz ha ht' i hz' hn).2.1 d' hExtension17
        exact hNondegF K F D (C.S x') a z X hz ha ht' i hFull3
      have := C.finite
      have : Nonempty C.V := ⟨x0⟩
      obtain ⟨x1, hx1⟩ := Finite.exists_max fun x => size2 (pairNormalizedMinorBound D (C.S x).projectedUnitValuation
          (reorderCoordinates (algebraMap K F z) i a))
      generalize hL : pairNormalizedMinorBound D (C.S x1).projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a) = L at hx1
      have hmax : ∀ x, pairNormalizedMinorBound D (C.S x).projectedUnitValuation (reorderCoordinates
          (algebraMap K F z) i a) = L → normalizedField (C.S x) (reorderCoordinates (algebraMap K F z) i a) L := by
        intro x hx
        obtain ⟨hBlockAdmissible, -, -, hle⟩ := block_propagation_reduction.weighted_block_correction_bounds K F D (C.S x) a z hz ha i
        have hst := hSp K F D (C.S x) (reorderCoordinates (algebraMap K F z) i a) z X hz hBlockAdmissible (hFlat3 x) (fun d => hle d (by
          rcases C.kinds x d with ⟨⟨x', d'⟩, he⟩ | hk | hk
          · obtain ⟨len, hlen, hI⟩ := block_propagation_reduction.exists_edge_length_for_block_dims hMLe2 K F D a z B C hz ha x x' d d' he
            exact block_propagation_reduction.order_nonneg_of_maximal_dim hlen (hI i).2 (hx1 x') (by rw [hx])
          · exact (block_propagation_reduction.block_orders_nonneg_of_boundary_or_step hF hN K F D
              (C.S x) a z B hz ha hm hb d (Or.inl hk) i).2
          · exact (block_propagation_reduction.block_orders_nonneg_of_boundary_or_step hF hN K F D
              (C.S x) a z B hz ha hm hb d (Or.inr hk) i).2))
        rw [hx] at hst
        exact hst
      have hM : ∀ x, pairNormalizedMinorBound D (C.S x).projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a) = L := by
        refine block_propagation_reduction.vertex_induction_of_edge C _ ?_ x1 hL
        intro x d x' d' he hx
        have hst := hmax x hx
        obtain ⟨-, hNonzero, reduction_main2, -⟩ := block_propagation_reduction.weighted_block_correction_bounds K F D (C.S x) a z hz ha i
        obtain ⟨-, hne', hOrderCoord, -⟩ := block_propagation_reduction.weighted_block_correction_bounds K F D (C.S x') a z hz ha i
        obtain ⟨len, -, hI⟩ := block_propagation_reduction.exists_edge_length_for_block_dims hMLe2 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).2
        have h2 : secondaryOrder (pairNormalizedMinorBound D ((C.S x).w d) (reorderCoordinates (algebraMap K F z) i a)) = 0 := by
          rw [hst.2.1 d, ← hx]; exact reduction_main2
        rw [h2] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [← hx]
        exact block_propagation_reduction.eq_of_dim_order_eq hne' hNonzero h1 (by rw [hOrderCoord, reduction_main2])
      exact ⟨i, L, fun x => ⟨hFlat3 x, hmax x (hM x)⟩⟩
    · exfalso
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : C.V → ℝ, ∀ x,
          Φ x = size2 (pairMaxRatio (C.S x).projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a) *
              f670928 D (C.S x).projectedUnitValuation a) := ⟨_, fun _ => rfl⟩
      obtain ⟨Z, hDataZ⟩ : ∃ Z : C.V → Prop, ∀ x, Z x ↔ (Top (C.S x) a (algebraMap K F z) X ∧
          AdmissiblePairBounds D (C.S x).projectedUnitValuation (C.S x).δ0 (reorderCoordinates (algebraMap K F z) i a) X ∧
          ¬ ValuationAdmissibility D (C.S x).projectedUnitValuation (C.S x).δ0 (reorderCoordinates
              (algebraMap K F z) i a) X) := ⟨_, fun _ => Iff.rfl⟩
      have hnext : ∀ x d x' d', Z x → C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
          selectedPrimaryBoundSquared D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Z x' := by
        intro x d x' d' hx he hxi
        rw [hDataZ] at hx
        have ht' := step x d x' d' he hxi
        obtain ⟨s, hs, -, -⟩ := hx.2.1
        obtain ⟨s', hs'⟩ := ((hT K F D (C.S x) a z X hz ha).2 d).2.2 i ⟨s, hs⟩
        have hr' := (block_propagation_reduction.block_condition_iff_across_edge hMLe2 K F D a z B C hz ha x x' d d' he (i, s')).1 hs'
        rw [hDataZ]
        refine ⟨ht', block_propagation_reduction.base_block_of_top_direction hC hT hO K F D (C.S x') a z X hz ha ht' i s' d' hr', ?_⟩
        intro hf
        have hfl := hNondegF K F D (C.S x') a z X hz ha ht' i hf
        have hInvSmul := block_propagation_reduction.full_block_across_edge hC hMLe2 K F D a z B C hz ha X x' x d' d
            (C.symm _ _ he) hx.1 i
          (hfl.2.2.2 d')
        exact (hNSpec2 K F D (C.S x) a z X hz ha hx.1 i hx.2.1 hx.2.2).2.1 d hInvSmul
      have := C.finite
      obtain ⟨x1, hxMaxMem, hx1⟩ := Set.exists_max_image {x | Z x} Φ (Set.toFinite _)
        ⟨x0, (hDataZ x0).2 ⟨hTopPos, hBlock4, hDistBound⟩⟩
      have hM : ∀ x, Z x ∧ Φ x = Φ x1 := by
        refine block_propagation_reduction.vertex_induction_of_edge C _ ?_ x1 ⟨hxMaxMem, rfl⟩
        rintro x d x' d' he ⟨hx, hAevalZero15⟩
        have hx' := (hDataZ x).1 hx
        have hMeasureZero := hNSpec2 K F D (C.S x) a z X hz ha hx'.1 i hx'.2.1 hx'.2.2
        have hdir : ∀ d, selectedPrimaryBoundSquared D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 →
            0 ≤ secondaryOrder (pairMaxRatio ((C.S x).w d) (reorderCoordinates (algebraMap K F z) i a) * f670928 D ((C.S x).w d) a) := by
          intro d hd
          rcases C.kinds x d with ⟨⟨x'', d''⟩, heBound2⟩ | hk | hk
          · have hNextStep3 := hnext x d x'' d'' hx heBound2 hd
            obtain ⟨len, hlen, hI⟩ := block_propagation_reduction.exists_edge_length_for_block_dims hMLe2 K F
                D a z B C hz ha x x'' d d'' heBound2
            have h2 := hx1 x'' hNextStep3
            rw [hΦ, hΦ] at h2
            rw [hΦ, hΦ] at hAevalZero15
            exact block_propagation_reduction.order_nonneg_of_maximal_dim hlen (hI i).1 h2 hAevalZero15
          · exact (block_propagation_reduction.block_orders_nonneg_of_boundary_or_step hF hN K F D
              (C.S x) a z B hz ha hm hb d (Or.inl hk) i).1
          · exact (block_propagation_reduction.block_orders_nonneg_of_boundary_or_step hF hN K F D
              (C.S x) a z B hz ha hm hb d (Or.inr hk) i).1
        obtain ⟨hxi, hTransport5⟩ := hMeasureZero.2.2 hdir d
        refine ⟨hnext x d x' d' hx he hxi, ?_⟩
        obtain ⟨len, -, hI⟩ := block_propagation_reduction.exists_edge_length_for_block_dims hMLe2 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).1
        rw [hTransport5] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [hΦ x', h1, ← hΦ x]
        exact hAevalZero15
      have hxm := (hDataZ originalWittFamily).1 (hM originalWittFamily).1
      exact (hNSpec2 K F D (C.S originalWittFamily) a z X hz ha hxm.1 i hxm.2.1 hxm.2.2).1 hTest

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
