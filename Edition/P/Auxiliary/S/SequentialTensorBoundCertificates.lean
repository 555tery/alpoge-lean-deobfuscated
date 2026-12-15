/- Reading edition
Defines certificates combining sequential bounds with conditions on flat valuations and
constructs them for diagonal products and tensors with controlled sums over coordinate
fibers.
-/

module

public import P.Auxiliary.I.IntegralGridTensorApproximation
public import P.Auxiliary.S.StabilizedPadicTensorValuation

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SequentialTensorBounds
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section FiniteFamilies2
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem symm3 (h : Equivalent S T) : Equivalent T S := ⟨h.2, h.1⟩

theorem equivalent_trans {U : (∀ v, Z v) → ℚ} (h : Equivalent S T) (h' : Equivalent T U) : Equivalent S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem tensor3 {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : Equivalent S T) (h' : Equivalent S' T') :
    Equivalent (tensor2 S S') (tensor2 T T') := ⟨h.1.tensor2 h'.1, h.2.tensor2 h'.2⟩

theorem ne_zero_of_equivalent (h : Equivalent S T) (hT : T ≠ 0) : S ≠ 0 := h.2.upper_companion.ne_zero_of_ne_zero hT

theorem flat_bound_of_reindex (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat} {y : V → EuclideanPlane} {c : ℝ}
    (hT : HasSpreadGain G T y c) : HasSpreadGain G S y c :=
  (HasSpreadGain.extend2 (fun v => e v) (fun v => (e v).injective) (fun x => (h x).symm)
    fun x _ v => (e v).surjective (x v)).1 hT

end FiniteFamilies2

def outputLogSize (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def HasSequentialCertificate (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (Input2 Wo : V → Type) (_ : ∀ v, Fintype (Input2 v)) (_ : ∀ v, Fintype (Wo v)) (O : (∀ v, Input2 v × Wo v) → ℚ),
    Equivalent O T ∧ HasSequentialBound O ord h ∧ ∀ G ∈ 𝒢, HasSpreadGain G O y (outputLogSize Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {ord : V → ℕ} {h h' j j' : ℝ} {𝒢 : Set Flat}

theorem HasSequentialCertificate.congr (hS : HasSequentialCertificate S y ord h j 𝒢) (e : Equivalent S T) :
    HasSequentialCertificate T y ord h j 𝒢 :=
  let ⟨Input2, Wo, i₁, i₂, O, hO, hc⟩ := hS
  ⟨Input2, Wo, i₁, i₂, O, equivalent_trans hO e, hc⟩

omit [DecidableEq V] in
private theorem output_log_size_prod {Wo OtherOutput : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (OtherOutput v)]
    (w : ∀ v, Wo v) (w' : ∀ v, OtherOutput v) : outputLogSize (fun v => Wo v × OtherOutput v) =
        outputLogSize Wo + outputLogSize OtherOutput := by
  rw [outputLogSize, outputLogSize, outputLogSize, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul]
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne'
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne'

theorem HasSequentialCertificate.tensor2 (hS : HasSequentialCertificate S y ord h j 𝒢) (hT :
    HasSequentialCertificate T y ord h' j' 𝒢) (hS0 : S ≠ 0) (hSizeNonneg2 : T ≠ 0) :
    HasSequentialCertificate (tensor2 S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨Input2, Wo, _, _, O, hO, hc, hSpreadGain⟩ := hS
  obtain ⟨hTBase, OtherOutput, _, _, O', hOAux, hc', hProdAux⟩ := hT
  have h0 := ne_zero_of_equivalent hO hS0
  have hAuxRelation := ne_zero_of_equivalent hOAux hSizeNonneg2
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 hAuxRelation
  have he : ∀ z, pairedTensor O O' z = AuxiliaryTheory.tensor2 O O' fun v => Equiv.prodProdProdComm _ _ _ _ (z v) := fun _ => rfl
  refine ⟨_, _, inferInstance, inferInstance, pairedTensor O O', equivalent_trans (Equivalent.of_equiv3 _ he) (tensor3 hO hOAux),
    hc.pairedTensor hc', fun G hG => flat_bound_of_reindex _ he ?_⟩
  rw [output_log_size_prod (fun v => (x v).2) fun v => (x' v).2, add_sub_add_comm]
  exact (hSpreadGain G hG).tensor2 h0 hAuxRelation (hProdAux G hG)

def propSplitEquiv (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem prop_split_equiv_of_not {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    propSplitEquiv p M x = x.1 h := dite_eq_right h

instance fintypePropArrow (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem card_prop_arrow_of_true {p : Prop} (h : p) (M : Type) [Fintype M] : Fintype.card (p → M) = Fintype.card M :=
  Fintype.card_congr ⟨fun f => f h, fun a _ => a, fun _ => rfl, fun _ => rfl⟩

theorem subsingleton_prop_arrow_of_false {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun h' => absurd h' h⟩

theorem card_prop_arrow_of_false {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  have := subsingleton_prop_arrow_of_false h M
  Fintype.card_eq_one_iff.2 ⟨fun h' => absurd h' h, fun _ => Subsingleton.elim ..⟩

omit [DecidableEq V] in
theorem output_log_size_eq_sum_filter (out : V → Prop) [DecidablePred out] :
    outputLogSize (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [outputLogSize, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hWitness
  · rw [card_prop_arrow_of_true hWitness]
  · simp [card_prop_arrow_of_false hWitness]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem sequential_bound_diagonal_indicator {U : Finset V} {s : V} (hs : s ∈ U) (hOrdInjective : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    HasSequentialBound (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) => diagonalIndicator U fun v =>
        propSplitEquiv _ M (x v))
      ord 0 := by
  refine ⟨fun v x => if v = s ∨ v ∉ U then 1 else if propSplitEquiv _ M (x v) = propSplitEquiv _ M (x s) then 1 else 0,
    fun v x => by positivity, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases hWitness : v = s ∨ v ∉ U
    · simp only [hWitness, ite_true]
    · obtain ⟨hvs, hvU⟩ := not_or.1 hWitness
      simp only [prop_split_equiv_of_not hWitness, h1, h2 s (hOrdInjective v (not_not.1 hvU) hvs)]
  · by_cases hWitness : v = s ∨ v ∉ U
    · simp only [ite_eq_left hWitness, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [card_prop_arrow_of_false (not_not.2 hWitness), Nat.cast_one]
    · simp only [ite_eq_right hWitness, Function.update_self, Function.update_of_ne (Ne.symm (not_or.1 hWitness).1),
        prop_split_equiv_of_not hWitness, sum_boole, Nat.cast_le_one, card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => funext fun _ => ha.trans hb.symm
  · simp only [Real.exp_zero, one_mul, diagonalIndicator]
    split_ifs with hx
    · rw [Rat.cast_one, abs_one]
      refine (prod_eq_one fun v _ => ?_).ge
      by_cases hWitness : v = s ∨ v ∉ U
      · exact ite_eq_left hWitness
      · rw [ite_eq_right hWitness, ite_eq_left (hx v (not_not.1 (not_or.1 hWitness).2) s hs)]
    · rw [Rat.cast_zero, abs_zero]
      positivity

theorem certificate_diagonal_indicator [Nonempty V] [Nonempty M] (hOrdInjective : Function.Injective ord) (U : Finset V) :
    HasSequentialCertificate (diagonalIndicator (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty
  · obtain ⟨t⟩ := ‹Nonempty V›
    have he : diagonalIndicator (A := M) U = diagonalIndicator {t} := funext fun z => by simp [diagonalIndicator,
        not_nonempty_iff_eq_empty.1 hU]
    exact he ▸ this hOrdInjective {t} (singleton_nonempty t)
  obtain ⟨s, hs, hOrdMin⟩ := exists_min_image U ord hU
  refine ⟨_, _, inferInstance, inferInstance, _, Equivalent.of_equiv3 (fun v => propSplitEquiv _ M) fun _ => rfl,
    sequential_bound_diagonal_indicator hs fun v hWitness hvs => (hOrdMin v hWitness).lt_of_ne fun h => hvs (hOrdInjective h).symm,
    fun G _ => flat_bound_of_reindex (fun v => propSplitEquiv _ M) (fun _ => rfl) ?_⟩
  have hout : (univ.filter fun v => v = s ∨ v ∉ U) = insert s Uᶜ := by ext; simp
  rw [sub_zero, output_log_size_eq_sum_filter (X := fun _ => M), hout, sum_const, card_insert_of_notMem (by simpa), nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_comm]
  exact diagonal_indicator_growth_bound G hU y

end unit

private theorem certificate_big_tensor [Nonempty V] (hOrdInjective : Function.Injective ord) {m : ℕ} {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, HasSequentialCertificate (T i) y ord 0 0 𝒢) : HasSequentialCertificate (bigTensor T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine (certificate_diagonal_indicator (M := Unit) hOrdInjective ∅).congr (Equivalent.of_equiv3 (fun v =>
        Equiv.ofUnique _ _) fun _ => ?_)
    simp [diagonalIndicator, bigTensor]
  | succ m ih =>
    have h := (hT 0).tensor2 (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0) (bigTensor_ne_zero fun i => h0 i.succ)
    rw [add_zero] at h
    refine h.congr (symm3 (Equivalent.of_equiv3 (fun v => (Fin.consEquiv fun i => X i v).symm) fun _ => ?_))
    exact Fin.prod_univ_succ _

theorem certificate_diagonal_product [Nonempty V] (hOrdInjective : Function.Injective ord) (z : DiagonalProductData V) :
    HasSequentialCertificate z.toTensor2 y ord 0 0 𝒢 :=
  certificate_big_tensor hOrdInjective (fun _ => diagonal_ne_zero _) fun _ => certificate_diagonal_indicator hOrdInjective _

theorem exists_injective_order_min (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else Fintype.equivFin V v + 1, fun u v h => ?_, fun v hWitness => by simp [hWitness]⟩
  by_cases hu : u = t <;> by_cases hWitness : v = t <;> simp_all [Fin.ext_iff.symm]

theorem certificate_of_fiber_sum_bound (hOrdInjective : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v) (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (hSpreadGain : ∀ G ∈ 𝒢, HasSpreadGain G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) : HasSequentialCertificate S y ord h j 𝒢 := by
  classical
  let B : ∀ v, Finset (X v) := Function.update (fun _ => univ) t A
  let e : ∀ v, (¬v = t → B v) × (v = t → B v) → X v := fun v a => (propSplitEquiv (v = t) (B v) a).1
  have he : ∀ v, Function.Injective (e v) := fun v => Subtype.val_injective.comp (propSplitEquiv _ _).injective
  have hrange : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v) := fun x hx v => by
    have hB : x v ∈ B v := by
      by_cases hWitness : v = t
      · subst hWitness
        simpa [B] using hA x hx
      · simp [B, hWitness]
    exact ⟨(propSplitEquiv _ _).symm ⟨x v, hB⟩, by simp [e]⟩
  have _ := subsingleton_prop_arrow_of_false (not_not.2 (rfl : t = t)) (B t)
  refine ⟨_, _, inferInstance, inferInstance, fun z => S fun v => e v (z v),
    ⟨IntRestricts.sub' e fun _ => rfl, IntRestricts.extend2 e he (fun _ => rfl) hrange⟩,
    sequential_bound_of_fiber_mass hOrdInjective t ht (fun v hWitness =>
        subsingleton_prop_arrow_of_false hWitness _) fun a => le_trans ?_ (hh (e t a)),
    fun G hG => (HasSpreadGain.extend2 e he (fun _ => rfl) hrange).1 ?_⟩
  · have hinj : Function.Injective fun (z : ∀ v, (¬v = t → B v) × (v = t → B v)) v => e v (z v) :=
      fun z z' h => funext fun v => he v (congrFun h v)
    rw [← sum_image (f := fun x => |(S x : ℝ)|) hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hz]
  · rw [output_log_size_eq_sum_filter (X := fun v => B v), filter_eq', ite_eq_left (mem_univ t), sum_singleton, Fintype.card_coe]
    simpa only [B, Function.update_self] using hSpreadGain G hG

end AuxiliaryTheory.PlanarValuation.SequentialTensorBounds
