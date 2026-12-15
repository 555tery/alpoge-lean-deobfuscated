/- Reading edition
Encodes finite tuples of natural numbers and complex form data into single codes, and uses
this to turn pointwise existence of witnesses into a computable bound uniform over bounded
parameters.
-/

import P.AdditionalResults.C.ComplexDefinabilityClosureAxioms
set_option autoImplicit false

noncomputable section
open Complexes.FirstOrder3 MvPolynomial
namespace ProjectiveVarieties2.E.UniformComputableBounds
open Nat.Partrec.Code in
theorem exists_primrec_step_evaluator {E : ℕ → ℕ → ℕ} (h : Computable₂ E) : ∃ R : ℕ → ℕ → ℕ, Primrec₂ R ∧ ∀ σ k, (∀ n, R n (σ.pair k) ≠ 0 → R n (σ.pair k) - 1 = E σ k) ∧ ∃ n, R n (σ.pair k) ≠ 0 := by
  obtain ⟨c, e⟩ := exists_code.1 (Partrec.nat_iff.1 (h.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)).partrec)
  have m : ∀ x σ k, x ∈ c.eval (σ.pair k) ↔ x = E σ k := fun x σ k => by
    rw [e]
    exact Part.mem_some_iff.trans (by simp only [Nat.unpair_pair])
  refine ⟨fun n b => Encodable.encode (evaln n c b), Primrec.encode.comp (primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c)).pair Primrec.snd)), fun σ k => ⟨fun n z => ?_, ?_⟩⟩
  · rcases (evaln n c (σ.pair k)).eq_none_or_eq_some with q | ⟨x, q⟩
    exacts [absurd (congrArg Encodable.encode q) z, (congrArg (Encodable.encode · - 1) q).trans ((m x σ k).1 (evaln_sound q))]
  · obtain ⟨n, q⟩ := evaln_complete.1 ((m _ σ k).2 rfl)
    exact ⟨n, (congrArg Encodable.encode (q : evaln n c (σ.pair k) = some (E σ k))).trans_ne (Nat.succ_ne_zero _)⟩
def unpairNth : ℕ → ℕ → ℕ
  | 0, c => c.unpair.1
  | i + 1, c => unpairNth i c.unpair.2
theorem primrec_unpair_fst3 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
theorem primrec_unpair_snd3 : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
theorem primrec_unpairNth : ∀ i, Primrec (unpairNth i)
  | 0 => primrec_unpair_fst3
  | i + 1 => (primrec_unpairNth i).comp primrec_unpair_snd3
theorem exists_primrec_tuple_code_bound (n : ℕ) : ∃ B, Primrec B ∧ ∀ (σ : ℕ) (v : ℕ → ℕ), (∀ i, v i ≤ σ) → ∃ c ≤ B σ, ∀ i < n, unpairNth i c = v i := by
  induction n with
  | zero => exact ⟨_, .const 0, fun _ _ _ => ⟨0, le_rfl, fun i l => absurd l i.not_lt_zero⟩⟩
  | succ n ih =>
    obtain ⟨B, p, h⟩ := ih
    have q : Primrec fun σ => σ + B σ + 1 := Primrec.succ.comp (Primrec.nat_add.comp .id p)
    refine ⟨_, Primrec.nat_mul.comp q q, fun σ v l => ?_⟩
    obtain ⟨c, a, b⟩ := h σ (fun i => v (i + 1)) fun i => l _
    have : max (v 0) c + 1 ≤ σ + B σ + 1 := by have := l 0; omega
    refine ⟨(v 0).pair c, (Nat.pair_lt_max_add_one_sq _ _).le.trans ((sq _).trans_le (Nat.mul_le_mul this this)), ?_⟩
    rintro (_ | i) l
    · rw [unpairNth, Nat.unpair_pair]
    · rw [unpairNth, Nat.unpair_pair]
      exact b i (by omega)
theorem up {Γ : EncodedContext} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {v : ∀ a, ι a} (h : Datum2 Γ v) : Datum2 (Γ.finiteIndex κ) fun z => v z.1 :=
  h.elim fun f h => ⟨fun e => f e.unpair.1, h.1.comp primrec_unpair_fst3, fun z => (h.2 z.1).trans (congrArg (fun p : ℕ × ℕ => f p.1) (Nat.unpair_pair _ _).symm)⟩
theorem exists_computable_uniform_bound (L : DefinabilityLogic) (K : GaloisBasis) (hUniformBound23 : UniformComputableBound) (Q : (ℕ → ℕ) → (ℕ → ℂ) → ℕ → ℕ → Prop)
    (hPrimrecClosed : ∀ (Γ : EncodedContext) (v : Γ.α → ℕ → ℕ) k E, (∀ i, bigN Γ (v · i)) → bigN Γ k → bigN Γ E → IsFormula Γ fun a => Q (v a) (Γ.arr a) (k a) (E a)) (co : ∀ v t, ∃ k, ∀ E, Q v t k E)
    {E : ℕ → ℕ → ℕ} (hE : Computable₂ E) (n : ℕ) : ∃ G, Computable G ∧ ∀ (σ : ℕ) (v : ℕ → ℕ), (∀ i, v i ≤ σ) → ∃ v' : ℕ → ℕ, (∀ i < n, v' i = v i) ∧ ∀ t, ∃ k ≤ G σ, Q v' t k (E (v' 0) k) := by
  obtain ⟨R, hRBound7, hR⟩ := exists_primrec_step_evaluator hE
  obtain ⟨B, pB, hB⟩ := exists_primrec_tuple_code_bound n
  have hFirstBound4 := fun u v a b => (K.num.1 (((top L).finiteIndex fun _ => ℕ).finiteIndex fun _ => ℕ) u v a b).1
  have c : bigN (((top L).finiteIndex fun _ => ℕ).finiteIndex fun _ => ℕ) fun w => w.1.1.1 := up (up (K.num.2.2.2.1 (top L)))
  have m : bigN (((top L).finiteIndex fun _ => ℕ).finiteIndex fun _ => ℕ) fun w => w.2 := (K.mor ((top L).finiteIndex fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have p : Primrec₂ fun c m : ℕ => R m.unpair.1 ((unpairNth 0 c).pair m.unpair.2) := hRBound7.comp (primrec_unpair_fst3.comp .snd) (Primrec₂.natPair.comp ((primrec_unpairNth 0).comp .fst) (primrec_unpair_snd3.comp .snd))
  have r := hFirstBound4 _ _ c m _ p
  have f := hPrimrecClosed (((top L).finiteIndex fun _ => ℕ).finiteIndex fun _ => ℕ) (fun w i => unpairNth i w.1.1.1) _ _ (fun i => hFirstBound4 _ _ c c (fun x _ => unpairNth i x) ((primrec_unpairNth i).comp .fst)) (hFirstBound4 _ _ m m (fun x _ => x.unpair.2) (primrec_unpair_snd3.comp .fst))
    (hFirstBound4 _ _ r r (fun x _ => x - 1) (Primrec.nat_sub.comp .fst (.const 1)))
  have z := (K.formula_closure_rules.1 _ _ (fun _ => True) (K.formula_closure_rules.2.1 _ _ ((K.num.1 _ _ _ r (hFirstBound4 _ _ r r (fun _ _ => 0) (.const 0))).2.2.2 _ Primrec.eq))).1
  have g := (K.bdd ((top L).finiteIndex fun _ => ℕ) (fun _ => Unit) (K.sort_closure_properties _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (K.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z m => R m.unpair.1 ((unpairNth 0 z.1.1).pair m.unpair.2) ≠ 0 ∧ Q (unpairNth · z.1.1) z.1.2 m.unpair.2 (R m.unpair.1 ((unpairNth 0 z.1.1).pair m.unpair.2) - 1)) ((K.formula_closure_rules.1 _ _ _ z).2 f)
  obtain ⟨G, cG, h⟩ := hUniformBound23 L (fun a M => ∃ m ≤ M, R m.unpair.1 ((unpairNth 0 a.1).pair m.unpair.2) ≠ 0 ∧ Q (unpairNth · a.1) a.2 m.unpair.2 (R m.unpair.1 ((unpairNth 0 a.1).pair m.unpair.2) - 1)) B pB g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, by
      obtain ⟨k, q⟩ := co (unpairNth · a.1) a.2
      obtain ⟨j, w⟩ := (hR (unpairNth 0 a.1) k).2
      exact ⟨_, j.pair k, le_rfl, by rw [Nat.unpair_pair]; exact ⟨w, q _⟩⟩⟩
  refine ⟨G, cG, fun σ v l => ?_⟩
  obtain ⟨x, a, b⟩ := hB σ v l
  refine ⟨(unpairNth · x), b, fun t => ?_⟩
  obtain ⟨j, l, w, q⟩ := h σ (x, t) a
  rw [(hR _ _).1 _ w] at q
  exact ⟨_, j.unpair_right_le.trans l, q⟩
abbrev I (σ s N T : ℕ) := (Fin (s + 1) × (Fin σ → Option (Fin N))) ⊕ Fin T ⊕ Fin N × Fin N
def coordinateValue (σ s N T : ℕ) (t : ℕ → ℂ) (i : I σ s N T) : ℂ := t (NatCoded.cd i)
theorem gatherAt_expansion_props (K : GaloisBasis) (Γ : EncodedContext) (σ s N T : Γ.α → ℕ) (hσ : bigN Γ σ) (hN : bigN Γ N) :
    (IsDefinablePolynomialFamily (Γ.finiteIndex fun a => Fin (s a + 1)) fun z => polyOfCoeffs9 fun w => coordinateValue (σ z.1) (s z.1) (N z.1) (T z.1) (Γ.arr z.1) (.inl (z.2, w))) ∧
      (Vec2 Γ fun a i => coordinateValue (σ a) (s a) (N a) (T a) (Γ.arr a) (.inr (.inl i))) ∧ Vec2 Γ fun a u => coordinateValue (σ a) (s a) (N a) (T a) (Γ.arr a) (.inr (.inr u)) := by
  have l : ∀ {Δ : EncodedContext} {ι : Δ.α → Type} [∀ a, NatCoded (ι a)] {v : ∀ a, ι a}, Datum2 Δ v → ∀ (κ : Δ.α → Type) [∀ a, NatCoded (κ a)],
      (Datum2 Δ fun a => (.inl (v a) : ι a ⊕ κ a)) ∧ Datum2 Δ fun a => (.inr (v a) : κ a ⊕ ι a) :=
    fun h κ _ => have q := ((K.sort_closure_properties _ _ κ 0).2.2.2.2.2.2.1 _ h).2; ⟨q.1, q.2.1⟩
  have p : ∀ {Δ : EncodedContext} {ι κ : Δ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {v : ∀ a, ι a} {w : ∀ a, κ a}, Datum2 Δ w → Datum2 Δ v → Datum2 Δ fun a => (v a, w a) :=
    fun h h' => ((K.sort_closure_properties _ _ _ 0).2.2.2.2.1 _).2 ⟨h', h⟩
  have t : ∀ (Δ : EncodedContext) (ι : Δ.α → Type) [∀ a, NatCoded (ι a)] (v : ∀ a, ι a), Datum2 Δ v → AdmissibleSubspaceSequence Δ fun a => Δ.arr a (NatCoded.cd (v a)) := fun Δ ι _ v h => K.termClosure_of_core.2.2.1 Δ (fun a => NatCoded.cd (v a)) h
  refine ⟨((K.right_base_of_compatible_forms (Γ.finiteIndex fun a => Fin (s a + 1)) (fun z => Fin (N z.1)) ((K.sort_closure_properties _ (fun _ => Unit) (fun _ => Unit) _).2.1 (up hN))).1 (fun z => σ z.1) (up hσ)).2.1 _ ?_, ?_, ?_⟩
  · have a := (K.mor (Γ.finiteIndex fun a => Fin (s a + 1)) fun z => Fin (σ z.1) → Option (Fin (N z.1))).2.2.2.1
    have b := p a (up (K.mor Γ fun a => Fin (s a + 1)).2.2.2.1)
    exact (t _ _ _ (l b fun w => Fin (T w.1.1) ⊕ Fin (N w.1.1) × Fin (N w.1.1)).1 :)
  · have a := (l (K.mor Γ fun a => Fin (T a)).2.2.2.1 fun w => Fin (N w.1) × Fin (N w.1)).1
    exact (t _ _ _ (l a fun w => Fin (s w.1 + 1) × (Fin (σ w.1) → Option (Fin (N w.1)))).2 :)
  · have a := (l (K.mor Γ fun a => Fin (N a) × Fin (N a)).2.2.2.1 fun w => Fin (T w.1)).2
    exact (t _ _ _ (l a fun w => Fin (s w.1 + 1) × (Fin (σ w.1) → Option (Fin (N w.1)))).2 :)
theorem jet_block_map_eq_top (L : DefinabilityLogic) (K : GaloisBasis) {σ s N T : ℕ} (G : Fin (s + 1) → MvPolynomial (Fin N) ℂ) (h : ∀ j, (G j).totalDegree ≤ σ) (y : Fin T → ℂ) (g : Fin N → Fin N → ℂ) :
    ∃ t, G = (fun j => polyOfCoeffs9 fun w => coordinateValue σ s N T t (.inl (j, w))) ∧ y = (fun i => coordinateValue σ s N T t (.inr (.inl i))) ∧ g = fun i j => coordinateValue σ s N T t (.inr (.inr (i, j))) := by
  have n : ∀ c : ℕ, bigN (top L) fun _ => c := fun c => ⟨_, .const c, fun _ => rfl⟩
  choose c e using fun j => (((K.right_base_of_compatible_forms (top L) (fun _ => Fin N) ((K.sort_closure_properties _ (fun _ => Unit) (fun _ => Unit) _).2.1 (n N))).1 _ (n σ)).1 (0, 0) (G j)).1 (h j)
  have q : ∀ x : I σ s N T → ℂ, coordinateValue σ s N T (Function.extend NatCoded.cd x 0) = x := fun x => funext fun i => NatCoded.inj.extend_apply x 0 i
  refine ⟨Function.extend NatCoded.cd (Sum.elim (fun p => c p.1 p.2) (Sum.elim y fun u => g u.1 u.2) : I σ s N T → ℂ) 0, ?_⟩
  rw [q]
  exact ⟨funext e, rfl, rfl⟩
end ProjectiveVarieties2.E.UniformComputableBounds
