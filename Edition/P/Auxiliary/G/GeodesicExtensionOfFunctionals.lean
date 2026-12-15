/- Reading edition
Extends a complexity functional by mixtures and rounded averages to add interpolation
points along each pair, then iterates over depth-indexed trees to embed it into a geodesic
version.
-/

module

public import P.Auxiliary.A.AsympMonotoneValuationExtension
public import P.Auxiliary.T.TensorRestrictionAndMixtureExtension

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

def satisfiesOpt (O : Option GrowthClass) (F : TensorValuation P) : Prop := ∀ O' ∈ O, F.AsympMonotone O'

private theorem satisfiesOpt.comap_preserves_optional_bound {Q : Type} {O : Option GrowthClass} {F :
    TensorValuation P} (hF : F.satisfiesOpt O) (f : Q → P) :
    (F.comap2 f).satisfiesOpt O := fun O' h => AsympMonotone.comap2 (hF O' h) f

private theorem exists_mixture_extension2 {Z Ω : Type} [Fintype Ω] {O : Option GrowthClass} (hF : F.satisfiesOpt O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.satisfiesOpt O ∧ G.comap2 Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  have ext : ∃ G : TensorValuation (P ⊕ Z), G.satisfiesOpt O ∧ G.comap2 Sum.inl = F ∧
      ∀ x : LabeledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comap2 (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.exists_mixture_extension w hw hw1 σ).imp fun _ h => ⟨by simp [satisfiesOpt], h⟩
    | some O =>
      exact (F.exists_asympMonotone_extension O (hF O rfl) w hw hw1 σ).imp fun _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, h.2⟩
  obtain ⟨G, hG, fiberSumTensor, hle⟩ := ext
  refine ⟨G, hG, fiberSumTensor, fun a b => ?_⟩
  refine (div_le_div_of_nonneg_right (hle (mkLabeled (diagonalIndicator (A := Bool) univ) ![a, b]))
    (Real.log_nonneg one_le_two)).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_div_assoc, ← F.comap_d]
  rfl

private noncomputable def roundedChoice (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem exists_rounded_average {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (mul_le_of_le_one_left hN'.le hr.2)
  refine ⟨⌈r * N⌉₊ / N, (le_div_iff₀ hN').2 (Nat.le_ceil _), ?_, fun a b => ?_⟩
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hr.1 hN'.le)).le
  · have hsplit : ∀ ω : Fin N, (if ω.val < ⌈r * N⌉₊ then a else b) =
        b + if ω.val < ⌈r * N⌉₊ then a - b else 0 := fun ω => by split_ifs <;> ring
    simp only [hsplit]
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, Fin.card_filter_val_lt, min_eq_right hk,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring

private def leftEndpoint : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def offset : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem d_base_choice_le (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (leftEndpoint a) (Sum.elim id (roundedChoice N ω) a) ≤ F.offset a := by
  rcases a with p | ⟨p, q, r⟩
  · simp [leftEndpoint, offset, F.d_self]
  · simp only [leftEndpoint, offset, roundedChoice, Sum.elim_inr]
    split_ifs
    exacts [le_rfl, (F.d_self p).trans_le (F.d_nonneg p q)]

private theorem exists_approx_interpolation {O : Option GrowthClass} (hF : F.satisfiesOpt O) {N : ℕ} (hN : 0 < N) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.satisfiesOpt O ∧ G.comap2 Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.offset a + F.d (leftEndpoint a) (leftEndpoint b) + F.offset b) ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw1 : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by simp [hN'.ne']
  obtain ⟨G, hG, fiberSumTensor, hle⟩ := F.exists_mixture_extension2 hF (fun _ : Fin N =>
      1 / N) (fun _ => by positivity) hw1 (roundedChoice N)
  refine ⟨G, hG, fiberSumTensor, fun a b => ?_, fun p q r hr => ?_⟩
  · refine ((hle a b).trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq
      (by rw [← sum_mul, hw1, one_mul])
    have ha := F.d_base_choice_le N ω a
    have hb := F.d_base_choice_le N ω b
    have t₁ := F.d_triangle (Sum.elim id (roundedChoice N ω) a) (leftEndpoint a) (Sum.elim id (roundedChoice N ω) b)
    have t₂ := F.d_triangle (leftEndpoint a) (leftEndpoint b) (Sum.elim id (roundedChoice N ω) b)
    rw [F.d_comm] at ha
    linarith
  · obtain ⟨s, hs₁, hs₂, hs⟩ := exists_rounded_average hN hr
    have h₁ := hle (.inl p) (.inr (p, q, r))
    have h₂ := hle (.inr (p, q, r)) (.inl q)
    simp only [Sum.elim_inl, Sum.elim_inr, id, roundedChoice, apply_ite (F.d p), apply_ite (F.d · q), F.d_self, hs] at h₁ h₂
    have hd := F.d_nonneg p q
    constructor <;> nlinarith

theorem exists_interpolation_extension (O : Option GrowthClass) (hF : F.satisfiesOpt O) :
    ∃ G : TensorValuation (P ⊕ P × P × ℝ), G.satisfiesOpt O ∧ G.comap2 Sum.inl = F ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG fiberSumTensor hPairBound6 log_house_one_div_le using fun n : ℕ => F.exists_approx_interpolation hF n.succ_pos
  obtain ⟨H, hH, hMod3⟩ := exists_ultralimit (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => hPairBound6 n a b⟩
  have hInlEq : H.comap2 Sum.inl = F := by
    ext x
    refine tendsto_nhds_unique (hH { x with y := Sum.inl ∘ x.y }) (tendsto_const_nhds.congr fun n => ?_)
    rw [← fiberSumTensor n]
    rfl
  refine ⟨H, fun O' h => hMod3 O' (.of_forall fun n => hG n O' h), hInlEq, fun p q r hr => ?_⟩
  have hTendsto : Tendsto (fun n : ℕ => (r + 1 / (n.succ : ℝ)) * F.d p q) (hyperfilter ℕ) (𝓝 ((r + 0) * F.d p q)) := by
    refine ((tendsto_const_nhds.add ?_).mul_const _).mono_left Nat.hyperfilter_le_atTop
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ := le_of_tendsto_of_tendsto' (tendsto_d hH _ _) hTendsto fun n => (log_house_one_div_le n p q r hr).1
  have h₂ := le_of_tendsto' (tendsto_d hH _ _) fun n => (log_house_one_div_le n p q r hr).2
  have hTriangle := H.d_triangle (.inl p) (.inr (p, q, r)) (.inl q)
  rw [← H.comap_d, hInlEq] at hTriangle
  constructor <;> linarith

private inductive InterpTree (P : Type) : Type
  | of (p : P)
  | interp (a b : InterpTree P) (r : ℝ)

private def InterpTree.depth : InterpTree P → ℕ
  | .of _ => 0
  | .interp a b _ => max a.depth b.depth + 1

private def InterpTree.leftLeaf : InterpTree P → P
  | .of p => p
  | .interp a _ _ => a.leftLeaf

private def InterpTree.splitAtDepth (n : ℕ) : InterpTree P → InterpTree P ⊕ InterpTree P × InterpTree P × ℝ
  | .of p => .inl (.of p)
  | .interp a b r => if max a.depth b.depth + 1 ≤ n then .inl (.interp a b r) else .inr (a, b, r)

private theorem InterpTree.truncate_of_depth_le {n : ℕ} {t : InterpTree P} (h : t.depth ≤ n) : t.splitAtDepth n = .inl t := by
  cases t with
  | of p => rfl
  | interp a b r => exact ite_eq_left h

private def AgreeThroughDepth (n : ℕ) (H K : TensorValuation (InterpTree P)) : Prop :=
  ∀ x : LabeledTensor (InterpTree P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem AgreeThroughDepth.d_eq2 {n : ℕ} {H K : TensorValuation (InterpTree P)} (h : AgreeThroughDepth n H K)
    {a b : InterpTree P} (ha : a.depth ≤ n)
    (hb : b.depth ≤ n) : H.d a b = K.d a b :=
  congrArg (· / Real.log 2) (h (mkLabeled _ ![a, b]) fun v => by fin_cases v <;> assumption)

private theorem exists_extension_interpolating_next_depth {O : Option GrowthClass} (n : ℕ) (H : {H :
    TensorValuation (InterpTree P) // H.satisfiesOpt O}) :
    ∃ K : {H : TensorValuation (InterpTree P) // H.satisfiesOpt O}, AgreeThroughDepth n K.1 H.1 ∧
      ∀ a b : InterpTree P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.interp a b r) = r * H.1.d a b ∧ K.1.d (.interp a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, fiberSumTensor, log_house_one_div_le⟩ := H.1.exists_interpolation_extension O H.2
  refine ⟨⟨G.comap2 (InterpTree.splitAtDepth n), hG.comap_preserves_optional_bound _⟩, fun x hx => ?_, fun a b hn r hr => ?_⟩
  · have hy : InterpTree.splitAtDepth n ∘ x.y = Sum.inl ∘ x.y := funext fun v => InterpTree.truncate_of_depth_le (hx v)
    rw [← fiberSumTensor]
    exact congrArg (fun y => G.val { x with y := y }) hy
  · have hnew : (InterpTree.interp a b r).splitAtDepth n = .inr (a, b, r) := ite_eq_right (by omega)
    simp only [comap_d, hnew, InterpTree.truncate_of_depth_le (show a.depth ≤ n by omega),
      InterpTree.truncate_of_depth_le (show b.depth ≤ n by omega)]
    exact log_house_one_div_le a b r hr

theorem exists_geodesic_embedding (O : Option GrowthClass) (hF : F.satisfiesOpt O) :
    ∃ (Q : Type) (G : GeodesicValuation Q) (i : P → Q), G.toTensorValuation.comap2 i = F ∧ G.toTensorValuation.satisfiesOpt O := by
  choose next hAgree log_house_one_div_le using exists_extension_interpolating_next_depth (P := P) (O := O)
  let S : ℕ → {H : TensorValuation (InterpTree P) // H.satisfiesOpt O} := Nat.rec ⟨F.comap2 InterpTree.leftLeaf,
      hF.comap_preserves_optional_bound _⟩ next
  have hMono : ∀ n m, n ≤ m → AgreeThroughDepth n (S m).1 (S n).1 := fun n m h x hx => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (hAgree m (S m) x fun v => (hx v).trans h).trans ih
  obtain ⟨G, hGProp, hMod3⟩ := exists_limit_of_tendsto (l := atTop) (fun n => (S n).1)
    (fun x => (S (univ.sup fun v => (x.y v).depth)).1.val x) fun x => tendsto_const_nhds.congr' <|
      (eventually_ge_atTop _).mono fun m hm =>
        (hMono _ m hm x fun v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  have hG : ∀ n, AgreeThroughDepth n G (S n).1 := fun n x hx => by
    rw [hGProp]
    exact (hMono _ n (Finset.sup_le fun v _ => hx v) x fun v =>
      le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  refine ⟨InterpTree P, ⟨G, InterpTree.interp, fun a b r hr => ?_⟩, InterpTree.of, ?_,
    fun O' h => hMod3 O' (.of_forall fun n => (S n).2 O' h)⟩
  · have ha := le_max_left a.depth b.depth
    have hb := le_max_right a.depth b.depth
    rw [(hG _).d_eq2 ha hb, (hG _).d_eq2 (b := .interp a b r) (Nat.le_succ_of_le ha) le_rfl,
      (hG _).d_eq2 (a := .interp a b r) le_rfl (Nat.le_succ_of_le hb)]
    exact log_house_one_div_le _ (S _) a b rfl r hr
  · ext x
    exact hG 0 { x with y := InterpTree.of ∘ x.y } fun _ => le_rfl

theorem hull2 : ∃ (Q : Type) (G : GeodesicValuation Q) (i : P → Q), G.toTensorValuation.comap2 i = F :=
  let ⟨Q, G, i, h, _⟩ := F.exists_geodesic_embedding none (by simp [satisfiesOpt]); ⟨Q, G, i, h⟩

theorem exists_geodesic_embedding_of {O : GrowthClass} (hF : F.AsympMonotone O) :
    ∃ (Q : Type) (G : GeodesicValuation Q) (i : P → Q), G.toTensorValuation.comap2 i = F ∧ G.AsympMonotone O :=
  let ⟨Q, G, i, h, h'⟩ := F.exists_geodesic_embedding (some O) (fun _ h => Option.some.inj h ▸ hF); ⟨Q, G, i, h, h' O rfl⟩

end TensorValuation

end AuxiliaryTheory
