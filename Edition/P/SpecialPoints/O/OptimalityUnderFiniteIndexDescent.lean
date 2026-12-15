/- Reading edition
Packages descent data for a subgroup acting with finitely many coset representatives and
shows irreducibility, chain lengths, defects and optimal counts transfer between a set and
its orbit.
-/

import Mathlib
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.B.LayeredIndex
open Set Pointwise

variable {G A : Type} [Group G] [MulAction G A]
section
variable (C S : Set A → Prop) (K : ℕ → Set A → Prop)
def ShiftedBaseIndex (W : Set A) : Prop := C W ∧ W.Nonempty ∧ ∀ Y Z, C Y → C Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def selectCoordinateBlock (W : Set A) : Set ℕ := {m | ∃ c : Fin (m + 1) → Set A, StrictMono c ∧ ∀ i, ShiftedBaseIndex C (c i) ∧ c i ⊆ W}
def logDetDefect (W : Set A) : ℤ := (sInf {m | ∃ Y, S Y ∧ W ⊆ Y ∧ sSup (selectCoordinateBlock C Y) = m} : ℕ) - ((sSup (selectCoordinateBlock C W) : ℕ) : ℤ)
def IsOptimal2 (V W : Set A) : Prop := ShiftedBaseIndex C W ∧ W ⊆ V ∧ ∀ W', ShiftedBaseIndex C W' → W ⊂ W' → W' ⊆ V → logDetDefect C S W < logDetDefect C S W'
def HasOptimalBound (F : ℕ → ℕ) : Prop := ∀ V, C V → (∃ δ, K δ V) ∧ ∀ δ, K δ V → {W | IsOptimal2 C S V W}.Finite ∧ {W | IsOptimal2 C S V W}.ncard ≤ F δ ∧
  ∀ W, IsOptimal2 C S V W → ∃ Z, K (F δ) Z ∧ Maximal (fun Y => ShiftedBaseIndex C Y ∧ Y ⊆ Z) W
structure MonotoneClosedSetBounds : Prop where
  hcAux7 : ∀ {δ V}, K δ V → C V
  hExistsDelta2 : ∀ {V}, C V → ∃ δ, K δ V
  km : ∀ {δ δ' V}, δ ≤ δ' → K δ V → K δ' V
end
def hbMem (Λ : Subgroup G) (W : Set A) : Set A := {y | ∃ γ ∈ Λ, ∃ y' ∈ W, y = γ • y'}
structure DescentData (Λ : Subgroup G) (T : Finset G) (j : ℕ) (C C' S S' : Set A → Prop) (K K' : ℕ → Set A → Prop) : Prop where
  c : MonotoneClosedSetBounds C K
  c' : MonotoneClosedSetBounds C' K'
  emp : C ∅
  un : ∀ Y Z, C Y → C Z → C (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, C Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  t : ∀ t ∈ T, t ∈ Λ
  fin : ∀ γ ∈ Λ, ∃ t ∈ T, ∀ Y, C Y → γ • Y = t • Y
  hKOfKPrime : ∀ {δ V}, K' δ V → K δ V
  interMem : ∀ {δ} {𝒱 : Set (Set A)}, 𝒱.Nonempty → (∀ V ∈ 𝒱, K δ V) → K δ (⋂₀ 𝒱)
  haAux7 : ∀ {δ V}, K δ V → (∀ γ ∈ Λ, K δ (γ • V)) ∧ K' (j * δ) (hbMem Λ V)
  inv : ∀ {V}, C' V → hbMem Λ V ⊆ V
  sp : ∀ Y, S' Y ↔ ∃ Y₀, S Y₀ ∧ Y = hbMem Λ Y₀
  stable_spec : ∀ {Y}, S Y → C Y ∧ ∀ γ ∈ Λ, S (γ • Y)
variable {Λ : Subgroup G} {T : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop} {K K' : ℕ → Set A → Prop} {V W W' Y Z : Set A} {γ : G} {F F' : ℕ → ℕ}
theorem HasOptimalBound.mono (c : MonotoneClosedSetBounds C K) (h : HasOptimalBound C S K F) (l : ∀ δ, F δ ≤ F' δ) : HasOptimalBound C S K F' := fun V a => ⟨(h V a).1, fun δ b =>
  have := (h V a).2 δ b; ⟨this.1, this.2.1.trans (l δ), fun W o => (this.2.2 W o).imp fun _ z => ⟨c.km (l δ) z.1, z.2⟩⟩⟩
theorem subset_gamma_orbit : W ⊆ hbMem Λ W := fun x h => ⟨1, one_mem _, x, h, (one_smul _ _).symm⟩
theorem gammaOrbit_mono (h : W ⊆ Y) : hbMem Λ W ⊆ hbMem Λ Y := fun _ ⟨γ, a, y, b, e⟩ => ⟨γ, a, y, h b, e⟩
theorem gammaOrbit_smul (g : γ ∈ Λ) : hbMem Λ (γ • W) = hbMem Λ W := Subset.antisymm (by
  rintro _ ⟨μ, a, _, ⟨y, b, rfl⟩, rfl⟩; exact ⟨μ * γ, mul_mem a g, y, b, (mul_smul _ _ _).symm⟩) (by
  rintro _ ⟨μ, a, y, b, rfl⟩; exact ⟨μ * γ⁻¹, mul_mem a (inv_mem g), _, smul_mem_smul_set b, by simp [mul_smul]⟩)
theorem smul_eq_of_inv_mul_mem {t : G} (e : hbMem Λ Y ⊆ Y) (u : t⁻¹ * γ ∈ Λ) : γ • Y = t • Y := by
  rw [← mul_inv_cancel_left t γ, mul_smul]
  exact congrArg _ (((subset_gamma_orbit.trans_eq (gammaOrbit_smul u)).trans e).antisymm (subset_smul_set_iff.2 ((subset_gamma_orbit.trans_eq (gammaOrbit_smul (inv_mem u))).trans e)))
namespace DescentData
variable (q : DescentData Λ T j C C' S S' K K')
include q
theorem hAgreement2 (g : γ ∈ Λ) (h : C Y) : C (γ • Y) := (q.c.hExistsDelta2 h).elim fun _ k => q.c.hcAux7 ((q.haAux7 k).1 γ g)
theorem co (h : C Y) : C' (hbMem Λ Y) := (q.c.hExistsDelta2 h).elim fun _ k => q.c'.hcAux7 (q.haAux7 k).2
theorem permutationTags (h : C' Y) : C Y := (q.c'.hExistsDelta2 h).elim fun _ k => q.c.hcAux7 (q.hKOfKPrime k)
theorem closed_inter (h : C Y) (k : C Z) : C (Y ∩ Z) := by
  obtain ⟨a, h⟩ := q.c.hExistsDelta2 h
  obtain ⟨b, k⟩ := q.c.hExistsDelta2 k
  rw [← sInter_pair]
  exact q.c.hcAux7 (q.interMem (δ := max a b) (insert_nonempty _ _) (by
    rintro _ (rfl | rfl); exacts [q.c.km (le_max_left a b) h, q.c.km (le_max_right a b) k]))
theorem selectionMatrix (w : ShiftedBaseIndex C W) (h : C Y) (l : W ⊆ hbMem Λ Y) : ∃ t ∈ T, W ⊆ t • Y := by
  classical
  have : ∀ s ⊆ T, C (⋃ t ∈ s, t • Y) ∧ (W ⊆ ⋃ t ∈ s, t • Y → ∃ t ∈ T, W ⊆ t • Y) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using ⟨q.emp, fun e => (w.2.1.ne_empty e).elim⟩
    | insert a s _ ih =>
      intro m
      rw [Finset.insert_subset_iff] at m
      rw [Finset.set_biUnion_insert]
      have c := q.hAgreement2 (q.t a m.1) h
      exact ⟨q.un _ _ c (ih m.2).1, fun l => (w.2.2 _ _ c (ih m.2).1 l).elim (fun l => ⟨a, m.1, l⟩) (ih m.2).2⟩
  refine (this T subset_rfl).2 (l.trans ?_)
  rintro _ ⟨γ, g, y, b, rfl⟩
  obtain ⟨t, m, e⟩ := q.fin γ g
  exact mem_biUnion m (e Y h ▸ smul_mem_smul_set b)
theorem preserves_pairing_of_additivity (g : γ ∈ Λ) (h : C Y) (l : Y ⊆ γ • Y) : γ • Y ⊆ Y := by
  obtain ⟨_, ⟨μ, m, rfl⟩, k⟩ := q.wf ((· • Y) '' (Λ : Set G)) ⟨_, γ, g, rfl⟩ (by rintro _ ⟨μ, m, rfl⟩; exact q.hAgreement2 m h)
  have := k ⟨μ * γ⁻¹, mul_mem m (inv_mem g), mul_smul _ _ _⟩ (smul_set_mono (subset_smul_set_iff.1 l))
  exact smul_set_subset_iff_subset_inv_smul_set.2 (smul_set_subset_smul_set_iff.1 this)
theorem irreducible_smul (g : γ ∈ Λ) (w : ShiftedBaseIndex C W) : ShiftedBaseIndex C (γ • W) := ⟨q.hAgreement2 g w.1, w.2.1.smul_set, fun Y Z a b l => by
  simp only [smul_set_subset_iff_subset_inv_smul_set, smul_set_union] at l ⊢
  exact w.2.2 _ _ (q.hAgreement2 (inv_mem g) a) (q.hAgreement2 (inv_mem g) b) l⟩
theorem sbo (w : ShiftedBaseIndex C W) : ShiftedBaseIndex C' (hbMem Λ W) := ⟨q.co w.1, w.2.1.mono subset_gamma_orbit, fun _ _ a b l =>
  (w.2.2 _ _ (q.permutationTags a) (q.permutationTags b) (subset_gamma_orbit.trans l)).imp (fun l => (gammaOrbit_mono l).trans (q.inv a)) fun l => (gammaOrbit_mono l).trans (q.inv b)⟩
theorem inj (w : ShiftedBaseIndex C W') (h : C W) (l : W ⊆ W') (o : hbMem Λ W' ⊆ hbMem Λ W) : W' ⊆ W :=
  (q.selectionMatrix w h (subset_gamma_orbit.trans o)).elim fun t k => k.2.trans (q.preserves_pairing_of_additivity (q.t t k.1) h (l.trans k.2))
theorem lowerTail (w : ShiftedBaseIndex C W') (h : C W) (l : W ⊂ W') : hbMem Λ W ⊂ hbMem Λ W' := ⟨gammaOrbit_mono l.1, fun o => l.2 (q.inj w h l.1 o)⟩
theorem composeLeft (w : ShiftedBaseIndex C' W) : ∃ Y, ShiftedBaseIndex C Y ∧ hbMem Λ Y = W := by
  obtain ⟨Y, ⟨a, rfl⟩, m⟩ := q.wf {Y | C Y ∧ hbMem Λ Y = W} ⟨W, q.permutationTags w.1, (q.inv w.1).antisymm subset_gamma_orbit⟩ fun _ => And.left
  have k : ∀ Z, C Z → hbMem Λ Y ⊆ hbMem Λ (Y ∩ Z) → Y ⊆ Z := fun Z c l =>
    (m ⟨q.closed_inter a c, (gammaOrbit_mono inter_subset_left).antisymm l⟩ inter_subset_left).trans inter_subset_right
  refine ⟨Y, ⟨a, w.2.1.elim fun _ ⟨_, _, y, b, _⟩ => ⟨y, b⟩, fun Z Z' c c' l =>
    (w.2.2 _ _ (q.co (q.closed_inter a c)) (q.co (q.closed_inter a c')) ?_).imp (k Z c) (k Z' c')⟩, rfl⟩
  exact fun _ ⟨γ, g, y, b, e⟩ => (l b).imp (fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩) fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩
theorem exists_irreducible_subset_orbit_eq (w : ShiftedBaseIndex C' W) (h : C Y) (l : W ⊆ hbMem Λ Y) : ∃ y, ShiftedBaseIndex C y ∧ y ⊆ Y ∧ hbMem Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.composeLeft w
  obtain ⟨t, m, b⟩ := q.selectionMatrix a h (subset_gamma_orbit.trans l)
  exact ⟨_, q.irreducible_smul (inv_mem (q.t t m)) a, subset_smul_set_iff.1 b, gammaOrbit_smul (inv_mem (q.t t m))⟩
theorem chainLengths_gammaOrbit (h : C Y) : selectCoordinateBlock C' (hbMem Λ Y) = selectCoordinateBlock C Y := by
  have : ∀ n (d : Fin n → Set A) Y, C Y → Monotone d → (∀ i, ShiftedBaseIndex C' (d i) ∧ d i ⊆ hbMem Λ Y) →
      ∃ c : Fin n → Set A, Monotone c ∧ ∀ i, (ShiftedBaseIndex C (c i) ∧ c i ⊆ Y) ∧ hbMem Λ (c i) = d i := fun n => by
    induction n with
    | zero => exact fun d _ _ m _ => ⟨d, m, fun i => i.elim0⟩
    | succ n ih =>
      intro d Y h m s
      obtain ⟨y, a, b, e⟩ := q.exists_irreducible_subset_orbit_eq (s (.last n)).1 h (s _).2
      obtain ⟨c, c1, c2⟩ := ih (d ∘ Fin.castSucc) y a.1 (m.comp Fin.strictMono_castSucc.monotone) fun i => ⟨(s _).1, e ▸ m (Fin.le_last _)⟩
      refine ⟨Fin.snoc c y, fun i l k => ?_, fun i => ?_⟩
      · induction l using Fin.lastCases <;> induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [le_rfl, (c2 _).1.2, absurd k (Fin.castSucc_lt_last _).not_ge, c1 (Fin.castSucc_le_castSucc_iff.1 k)]
      · induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [⟨⟨a, b⟩, e⟩, ⟨⟨(c2 _).1.1, (c2 _).1.2.trans b⟩, (c2 _).2⟩]
  refine Subset.antisymm (fun m ⟨d, a, b⟩ => ?_) fun m ⟨c, a, b⟩ =>
    ⟨fun i => hbMem Λ (c i), fun i l k => q.lowerTail (b l).1 (b i).1.1 (a k), fun i => ⟨q.sbo (b i).1, gammaOrbit_mono (b i).2⟩⟩
  obtain ⟨c, c1, c2⟩ := this _ d Y h a.monotone b
  exact ⟨c, c1.strictMono_of_injective fun i l e => a.injective (by rw [← (c2 i).2, e, (c2 l).2]), fun i => (c2 i).1⟩
theorem defect_gamma_orbit (w : ShiftedBaseIndex C W) : logDetDefect C' S' (hbMem Λ W) = logDetDefect C S W := by
  rw [logDetDefect, logDetDefect, q.chainLengths_gammaOrbit w.1]
  congr 3
  refine Subset.antisymm ?_ fun m ⟨Y, a, b, e⟩ => ⟨_, (q.sp _).2 ⟨Y, a, rfl⟩, gammaOrbit_mono b, by rwa [q.chainLengths_gammaOrbit (q.stable_spec a).1]⟩
  rintro _ ⟨_, a', b, rfl⟩
  obtain ⟨Y, a, rfl⟩ := (q.sp _).1 a'
  obtain ⟨t, m, b⟩ := q.selectionMatrix w (q.stable_spec a).1 (subset_gamma_orbit.trans b)
  exact ⟨_, (q.stable_spec a).2 t (q.t t m), b, by rw [← q.chainLengths_gammaOrbit (q.hAgreement2 (q.t t m) (q.stable_spec a).1), gammaOrbit_smul (q.t t m)]⟩
theorem hFirstCoord2 (k : K δ V) {B : Finset G} (l : B ⊆ T) (n : B.Nonempty) : K δ (⋂₀ ((· • V) '' (B : Set G))) :=
  q.interMem (n.to_set.image _) (by rintro _ ⟨t, m, rfl⟩; exact (q.haAux7 k).1 t (q.t t (l m)))
theorem change_support_weight_bound (k : K δ V) (w : ShiftedBaseIndex C W) (l : W ⊆ V) : ∃ B ⊆ T, B.Nonempty ∧ W ⊆ ⋂₀ ((· • V) '' (B : Set G)) ∧
    ∀ Y, ShiftedBaseIndex C' Y → hbMem Λ W ⊆ Y → Y ⊆ hbMem Λ (⋂₀ ((· • V) '' (B : Set G))) → ∃ y, ShiftedBaseIndex C y ∧ W ⊆ y ∧ y ⊆ V ∧ hbMem Λ y = Y := by
  classical
  have a : ∀ γ ∈ Λ, W ⊆ γ • V → γ • V ∈ (· • V) '' (T.filter (W ⊆ · • V) : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨m.1, m.2 V (q.c.hcAux7 k) ▸ l⟩), (m.2 V (q.c.hcAux7 k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have n : (T.filter (W ⊆ · • V)).Nonempty := o.imp fun _ => And.left
  have c := q.c.hcAux7 (q.hFirstCoord2 k (Finset.filter_subset _ _) n)
  refine ⟨_, Finset.filter_subset _ _, n, subset_sInter (by rintro _ ⟨t, m, rfl⟩; exact (Finset.mem_filter.1 m).2), fun Y s b d => ?_⟩
  obtain ⟨y, hyMem, rfl⟩ := q.composeLeft s
  obtain ⟨t, m, e⟩ := q.selectionMatrix w hyMem.1 (subset_gamma_orbit.trans b)
  obtain ⟨μ, m', e'⟩ := q.selectionMatrix (q.irreducible_smul (q.t t m) hyMem) c (subset_gamma_orbit.trans ((gammaOrbit_smul (q.t t m)).trans_subset d))
  refine ⟨_, q.irreducible_smul (q.t t m) hyMem, e, e'.trans ((q.preserves_pairing_of_additivity (q.t μ m') c (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _))), gammaOrbit_smul (q.t t m)⟩
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u (Finset.mem_filter.1 z).1))
    (((e.trans e').trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm))
theorem up (hjPos4 : 0 < j) (h : HasOptimalBound C S K F) : HasOptimalBound C' S' K' fun δ => j * F δ := fun V v => ⟨q.c'.hExistsDelta2 v, fun δ k => by
  obtain ⟨h1, h2, h3⟩ := (h V (q.permutationTags v)).2 δ (q.hKOfKPrime k)
  have l : {W | IsOptimal2 C' S' V W} ⊆ hbMem Λ '' {W | IsOptimal2 C S V W} := fun W o => by
    obtain ⟨y, a, rfl⟩ := q.composeLeft o.1
    exact ⟨y, ⟨a, subset_gamma_orbit.trans o.2.1, fun W' b c d => q.defect_gamma_orbit a ▸ q.defect_gamma_orbit b ▸ o.2.2 _ (q.sbo b) (q.lowerTail b a.1 c) ((gammaOrbit_mono d).trans (q.inv v))⟩, rfl⟩
  refine ⟨(h1.image _).subset l, (((ncard_le_ncard l (h1.image _)).trans (ncard_image_le h1)).trans h2).trans (Nat.le_mul_of_pos_left _ hjPos4),
    fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := l o
  obtain ⟨Z, z, m⟩ := h3 y a
  obtain ⟨B, b1, b2, first_index_card_le_two_pow_T, hDecompose5⟩ := q.change_support_weight_bound z a.1 m.1.2
  refine ⟨_, (q.haAux7 (q.hFirstCoord2 z b1 b2)).2, ⟨o.1, gammaOrbit_mono first_index_card_le_two_pow_T⟩, fun Y c d => ?_⟩
  obtain ⟨u, u1, hUSpec20, hUCond, rfl⟩ := hDecompose5 Y c.1 d c.2
  exact gammaOrbit_mono (m.2 ⟨u1, hUCond⟩ hUSpec20)⟩
theorem dropUnit (h : HasOptimalBound C' S' K' F) : HasOptimalBound C S K fun δ => 2 ^ T.card * (T.card * F (j * δ)) := fun V v => ⟨q.c.hExistsDelta2 v, fun δ k => by
  classical
  have H := fun B l n => have := (q.haAux7 (q.hFirstCoord2 (B := B) k l n)).2; (h _ (q.c'.hcAux7 this)).2 _ this
  have a : ∀ W, IsOptimal2 C S V W → ∃ B ⊆ T, B.Nonempty ∧ IsOptimal2 C' S' (hbMem Λ (⋂₀ ((· • V) '' (B : Set G)))) (hbMem Λ W) := fun W o => by
    obtain ⟨B, b1, b2, first_index_card_le_two_pow_T, hDecompose5⟩ := q.change_support_weight_bound k o.1 o.2.1
    refine ⟨B, b1, b2, q.sbo o.1, gammaOrbit_mono first_index_card_le_two_pow_T, fun Y c d e => ?_⟩
    obtain ⟨u, u1, hUSpec20, hUCond, rfl⟩ := hDecompose5 Y c d.1 e
    rw [q.defect_gamma_orbit o.1, q.defect_gamma_orbit u1]
    exact o.2.2 u u1 ⟨hUSpec20, fun z => d.2 (gammaOrbit_mono z)⟩ hUCond
  choose! f f1 f2 using fun W => q.composeLeft (W := W)
  choose! s hs using fun B l n => (H B l n).1.exists_finset_coe
  have l : {W | IsOptimal2 C S V W} ⊆ (T.powerset.filter (·.Nonempty)).biUnion fun B => T.image₂ (fun t W => t • f W) (s B) := fun W o => by
    obtain ⟨B, b1, b2, first_index_card_le_two_pow_T⟩ := a W o
    obtain ⟨t, m, e⟩ := q.selectionMatrix o.1 (f1 _ first_index_card_le_two_pow_T.1).1 (subset_gamma_orbit.trans_eq (f2 _ first_index_card_le_two_pow_T.1).symm)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 b1, b2⟩, Finset.mem_image₂.2 ⟨t, m, _,
      (hs B b1 b2).ge first_index_card_le_two_pow_T, (q.inj (q.irreducible_smul (q.t t m) (f1 _ first_index_card_le_two_pow_T.1)) o.1.1 e ((gammaOrbit_smul (q.t t m)).trans (f2 _ first_index_card_le_two_pow_T.1)).subset).antisymm e⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun B m =>
    (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq
      (Finset.card_powerset T)))), fun W o => ?_⟩
  · rw [Finset.mem_filter, Finset.mem_powerset] at m
    rw [← ncard_coe_finset, hs B m.1 m.2]
    exact (H B m.1 m.2).2.1
  obtain ⟨B, b1, b2, first_index_card_le_two_pow_T⟩ := a W o
  obtain ⟨Z, z, m⟩ := (H B b1 b2).2.2 _ first_index_card_le_two_pow_T
  exact ⟨Z, q.c.km ((Nat.le_mul_of_pos_left _ (b2.mono b1).card_pos).trans (Nat.le_mul_of_pos_left _ (by positivity))) (q.hKOfKPrime z),
    ⟨o.1, subset_gamma_orbit.trans m.1.2⟩, fun Y c d => q.inj c.1 o.1.1 d (m.2 ⟨q.sbo c.1, (gammaOrbit_mono c.2).trans (q.inv (q.c'.hcAux7 z))⟩ (gammaOrbit_mono d))⟩⟩
end DescentData

theorem normalize_with_positions {H Γ Λ : Subgroup G} {T T' : Finset G} (h : ∀ γ ∈ H, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) (h' : ∀ γ ∈ H, ∃ t ∈ T', t⁻¹ * γ ∈ Λ) :
    ∃ (N : Subgroup G) (U : Finset G), N ≤ Γ ∧ N ≤ Λ ∧ (∀ γ ∈ H, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) ∧ U.card ≤ (T.card * T'.card).factorial ∧
      ∀ γ ∈ H, ∃ t ∈ U, t⁻¹ * γ ∈ N := by
  classical
  let P := (Γ ⊓ Λ).subgroupOf H
  choose! r r1 r2 using h
  choose! r' hrPrimeMem hCycleSum using h'
  have i : Function.Injective fun x : H ⧸ P => ((⟨_, r1 _ x.out.2⟩, ⟨_, hrPrimeMem _ x.out.2⟩) : T × T') := fun x y e => by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    rw [← x.out_eq', ← y.out_eq', QuotientGroup.eq]
    exact ⟨by simpa [e.1, mul_assoc] using mul_mem (inv_mem (r2 _ x.out.2)) (r2 _ y.out.2),
      by simpa [e.2, mul_assoc] using mul_mem (inv_mem (hCycleSum _ x.out.2)) (hCycleSum _ y.out.2)⟩
  have := Fintype.ofInjective _ i
  let φ := MulAction.toPermHom H (H ⧸ P)
  have l : φ.ker.map H.subtype ≤ Γ ⊓ Λ := Subgroup.map_le_iff_le_comap.2 (P.normalCore_eq_ker ▸ P.normalCore_le)
  refine ⟨_, Finset.univ.image fun σ => (Function.invFun φ σ).1, l.trans inf_le_left, l.trans inf_le_right, ?_, Finset.card_image_le.trans ?_,
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (φ ⟨γ, g⟩)), (Function.invFun φ (φ ⟨γ, g⟩))⁻¹ * ⟨γ, g⟩, ?_, rfl⟩⟩
  · rintro γ g _ ⟨β, b, rfl⟩
    exact ⟨_, φ.normal_ker.conj_mem β b ⟨γ, g⟩, rfl⟩
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.factorial_le (by simpa using Fintype.card_le_of_injective _ i)
  · show φ _ = 1
    rw [map_mul, map_inv, Function.invFun_eq (f := φ) ⟨_, rfl⟩, inv_mul_cancel]
end PureShimuraBounds2.B.LayeredIndex
