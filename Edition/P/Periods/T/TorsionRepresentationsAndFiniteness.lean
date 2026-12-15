/- Reading edition
Establishes rigidity from congruences of torsion representations and combines auxiliary
bounds to derive uniform and dimension-dependent computable finiteness statements.
-/

import P.Periods.P.PolarizedEndomorphismTraceLemmas
import P.Periods.E.EffectivePeriodAndPolarizationConditions
import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace PeriodLatticeRealization

open Matrix AbelianVarietyGalois

section ConjugationLemmas
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j j' j'' : Matrix κ κ ℝ} {E E' a a' b b' f f' h : Matrix κ κ ℤ}
  {k k' : ℕ}

private theorem HasTraceDuality.of_dvd3 (hd : HasTraceDuality j k) (hk : k ∣ k') : HasTraceDuality j k' := fun φ => by
  obtain ⟨c, rfl⟩ := hk
  obtain ⟨b, hb⟩ := hd φ
  refine ⟨c • b, fun a => ?_⟩
  rw [AddSubmonoidClass.coe_nsmul, mul_smul_comm, trace_smul, hb a, nsmul_eq_mul]
  push_cast
  ring

private theorem IsPolarizationForm.of_dvd3 (hE : IsPolarizationForm j E k) (hk : k ∣ k') : IsPolarizationForm j E k' := by
  obtain ⟨c, rfl⟩ := hk
  obtain ⟨E', hEPrime⟩ := hE.exponent
  exact ⟨hE.alternating, hE.positive, c • E', by rw [smul_mul_assoc, hEPrime, smul_smul, mul_comm]⟩

omit [DecidableEq κ] in
private theorem map_intCast_mul4 (R : Type) [Ring R] (a b : Matrix κ κ ℤ) :
    (a * b).map ((↑) : ℤ → R) = a.map (↑) * b.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem map_intCast_mul_eq_one2 (R : Type) [Ring R] (hab : a * b = 1) :
    a.map ((↑) : ℤ → R) * b.map (↑) = 1 := by
  rw [← map_intCast_mul4, hab, Matrix.map_one _ Int.cast_zero Int.cast_one]

omit [DecidableEq κ] in
private theorem IntertwinesComplex.mul (ha : IntertwinesComplex j' j'' a) (hb : IntertwinesComplex j j' b) : IntertwinesComplex j j'' (a * b) := by
  unfold IntertwinesComplex at *
  rw [map_intCast_mul4, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

private theorem IntertwinesComplex.symm8 (ha : IntertwinesComplex j j' a) (hab : a * b = 1) : IntertwinesComplex j' j b := by
  unfold IntertwinesComplex at *
  have h1 := map_intCast_mul_eq_one2 ℝ hab
  have h2 := mul_eq_one_comm.1 h1
  calc b.map (↑) * j' = b.map (↑) * (j' * a.map (↑)) * b.map (↑) := by rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = j * b.map (↑) := by rw [← ha, ← mul_assoc, h2, one_mul]

private def reduceMatrixHom (κ : Type) [Fintype κ] [DecidableEq κ] (N : ℕ+) :
    Matrix κ κ ProfiniteIntegers2 →+* Matrix κ κ (ZMod N) :=
  (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N).mapMatrix

private theorem residue_embed_int_cast (N : ℕ+) (a : Matrix κ κ ℤ) : reduceMatrixHom κ N (a.map (↑)) = a.map (↑) := rfl

private theorem eq_of_conjugacy_and_mod_intertwining (hE : IsPolarizationForm j E k) (k₀ : k ≠ 0) (hf : h * f = 1) (hasCompatibleGaloisLift : IntertwinesComplex j j' f)
    (hIntertwines2 : IntertwinesComplex j j' f') (keep : fᵀ * E' * f = E) {r r' : Matrix κ κ ProfiniteIntegers2} (hr : IsUnit r) {c : ProfiniteIntegers2}
    (inv : ScalesPolarization r c E E) (inv' : ScalesPolarization r' c E' E') (conj : IntertwinesGalois r r' f f') {N : ℕ+}
    (hN : 3 ≤ (N : ℕ)) (table : reduceMatrixHom κ N r' * f.map (↑) = f.map (↑) * reduceMatrixHom κ N r) : f' = f := by
  have hf' : f * h = 1 := mul_eq_one_comm.1 hf
  unfold IntertwinesGalois at conj
  unfold ScalesPolarization at inv inv'
  have mod : f'.map ((↑) : ℤ → ZMod N) = f.map (↑) := by
    have := congrArg (reduceMatrixHom κ N) conj
    rw [map_mul, map_mul, residue_embed_int_cast, residue_embed_int_cast, table] at this
    exact ((hr.map (reduceMatrixHom κ N)).mul_right_cancel this).symm
  have hFormPreserved : f'ᵀ * E' * f' = E := by
    refine ProfiniteIntegers2.map_injective12 (hr.mul_right_cancel (((isUnit_transpose r).2 hr).mul_left_cancel ?_))
    have h1 : rᵀ * ((f'ᵀ * E' * f').map (↑) * r) =
        (f'.map (↑) * r)ᵀ * E'.map ((↑) : ℤ → ProfiniteIntegers2) * (f'.map (↑) * r) := by
      simp only [map_intCast_mul4, transpose_mul, transpose_map, mul_assoc]
    have h2 : (r' * f.map (↑))ᵀ * E'.map ((↑) : ℤ → ProfiniteIntegers2) * (r' * f.map (↑)) =
        (f.map (↑))ᵀ * (r'ᵀ * E'.map (↑) * r') * f.map (↑) := by
      simp only [transpose_mul, mul_assoc]
    rw [h1, ← conj, h2, inv', ← mul_assoc, inv, ← keep]
    simp only [map_intCast_mul4, transpose_map, mul_smul_comm, smul_mul_assoc]
  have back : hᵀ * E * h = E' := by
    calc hᵀ * E * h = (f * h)ᵀ * E' * (f * h) := by simp only [← keep, transpose_mul, mul_assoc]
      _ = E' := by rw [hf', transpose_one, one_mul, mul_one]
  have one : h * f' = 1 := hE.eq_one_of_map_zmod_eq_one k₀ (intertwines_self_iff_mem.1 ((hasCompatibleGaloisLift.symm8 hf').mul hIntertwines2))
    (by calc (h * f')ᵀ * E * (h * f') = f'ᵀ * (hᵀ * E * h) * f' := by simp only [transpose_mul, mul_assoc]
          _ = E := by rw [back, hFormPreserved])
    hN (by rw [map_intCast_mul4, mod, map_intCast_mul_eq_one2 _ hf])
  rw [← one_mul f', ← hf', mul_assoc, one, mul_one]

private def conjReductionHom {G : Type} [Group G] (ρ : G →* Matrix κ κ ProfiniteIntegers2) (N : ℕ+) (hab : a * b = 1) :
    G →* Matrix κ κ (ZMod N) where
  toFun s := a.map (↑) * reduceMatrixHom κ N (ρ s) * b.map (↑)
  map_one' := by rw [map_one, map_one, mul_one, map_intCast_mul_eq_one2 _ hab]
  map_mul' s t := by
    have := map_intCast_mul_eq_one2 (ZMod N) (mul_eq_one_comm.1 hab)
    rw [map_mul, map_mul]
    calc _ = a.map (↑) * reduceMatrixHom κ N (ρ s) * (b.map (↑) * a.map (↑)) * reduceMatrixHom κ N (ρ t) * b.map (↑) := by
          rw [this, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

private theorem conjugated_residue_eq_one {G : Type} [Group G] {ρ : G →* Matrix κ κ ProfiniteIntegers2} {N : ℕ+} (hab : a * b = 1) {s : G}
    (hs : (ρ s).map (· N) = 1) : conjReductionHom ρ N hab s = 1 := by
  change a.map (↑) * (ρ s).map (· N) * b.map (↑) = 1
  rw [hs, mul_one, map_intCast_mul_eq_one2 _ hab]

private theorem intertwine_of_conjugated_residue_eq {G : Type} [Group G] {ρ ρ' : G →* Matrix κ κ ProfiniteIntegers2} {N : ℕ+}
    (hab : a * b = 1) (hab' : a' * b' = 1) (h : conjReductionHom ρ N hab = conjReductionHom ρ' N hab') (s : G) :
    reduceMatrixHom κ N (ρ' s) * (b' * a).map (↑) = (b' * a).map (↑) * reduceMatrixHom κ N (ρ s) := by
  have h0 : a.map (↑) * reduceMatrixHom κ N (ρ s) * b.map (↑) = a'.map (↑) * reduceMatrixHom κ N (ρ' s) * b'.map (↑) :=
    DFunLike.congr_fun h s
  have h1 := map_intCast_mul_eq_one2 (ZMod N) (mul_eq_one_comm.1 hab)
  have h2 := map_intCast_mul_eq_one2 (ZMod N) (mul_eq_one_comm.1 hab')
  rw [map_intCast_mul4]
  calc _ = b'.map (↑) * (a'.map (↑) * reduceMatrixHom κ N (ρ' s) * b'.map (↑)) * a.map (↑) := by
        simp only [← mul_assoc, h2, one_mul]
    _ = _ := by rw [← h0]; simp only [mul_assoc, h1, mul_one]

end ConjugationLemmas

private theorem UniformizationData.law_mod_eq_one_of_good_reduction {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g : ℕ} (F : UniformizationData A e g)
    {w : FinitePlace6 K} (E : CoordinateRankEmbedding w) (good : GoodReduction3 A w) {N : ℕ+} (hN : (N : ℕ) < E.p) {s : absoluteGaloisGroup K} (hs : ActsByResiduePower E.e 1 s.1) :
    (F.law s).map (· N) = 1 := by
  have hw : ¬ placeDividesInt w (N : ℕ) := fun h => by
    have := (E.above _).1 h
    have e1 : E.e ((((N : ℕ) : ℤ) : NumberField.RingOfIntegers K) : K) = (((N : ℕ) : ℚ_[E.p]) : PadicAlgCl E.p) := by
      simp
    rw [e1, PadicAlgCl.norm_extends, Padic.norm_natCast_lt_one_iff] at this
    exact (Nat.le_of_dvd N.pos this).not_gt hN
  have zero : ∀ m : symplecticIndex g → ℤ, F.torsion (fun i => m i) = 0 := fun m => by
    have := (F.torsionSmulIff s 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [← this, show (fun _ : symplecticIndex g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero]
  refine ext_of_mulVec_single fun i => ?_
  have := (F.torsionSmulIff s N (Pi.single i 1) (Pi.single i 1)).1 (good s ⟨E, hs⟩ N _ hw (by
    rw [← map_nsmul, ← zero (Pi.single i 1)]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N.ne_zero)]))
  have e2 : (fun l => ((Pi.single i 1 : symplecticIndex g → ℤ) l : ZMod N)) = Pi.single i 1 := by
    funext l
    simp [Pi.single_apply]
  rwa [e2, ← one_mulVec (Pi.single i 1 : symplecticIndex g → ZMod N), mulVec_mulVec, mul_one] at this

variable {β : ℕ → ℕ}

theorem assemble_representation_bound (hβ : Computable β) (l : TateIsogenyStatement) (c : PolarizationGaloisCompatible) (b : EffectiveTraceDualAndPolarization β)
    (i : InvariantPolarizationBound) : EffectiveEquivariantPolarization β := by
  obtain ⟨H, hH, b⟩ := b
  obtain ⟨I, hI, i⟩ := i
  refine ⟨fun n => I (H n + 2 * β n), hI.comp (by fun_prop), fun n K _ A e g F hb hg hK good χ hχ => ?_⟩
  obtain ⟨hd, E, hE⟩ := b n K A e g F hb hg hK good
  have hdvd : (H n).factorial ∣ (H n + 2 * β n).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact i _ _ F.complex F.law χ E _ (by simp; omega) (hd.of_dvd3 hdvd) (hE.of_dvd3 hdvd) (c K A e g F χ hχ E _ hE)
    fun s a ha => (l K A A e g F F a ha).1 s

theorem assemble_computable_finiteness_bound (hβ : Computable β) (f : AdelicRepresentationExists) (l : TateIsogenyStatement) (r : EffectiveEquivariantPolarization β)
    (p : EffectivePolarizedRepresentatives β) (t : BoundedRamifiedRepresentations) : EffectiveGoodReductionFiniteness β := by
  classical
  obtain ⟨H, hH, r⟩ := r
  obtain ⟨P, hP, p⟩ := p
  obtain ⟨T, hT, t⟩ := t
  refine ⟨fun n => P n (H n) * T (3 ^ (2 * β n * (2 * β n)) + n + 3),
    Computable2.tailComplementSum.mul (hP.comp Computable.id hH) (hT.comp (by fun_prop)), fun n g hg K _ A hd hD hA good => ?_⟩
  obtain ⟨hBeta2, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := f K
  let e : AlgNumbers →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := AlgNumbers) (M := ℂ)).toRingHom
  have F : ∀ i, UniformizationData (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨S, hS, p⟩ := p n (H n)
  have hn : n + 3 ≤ 3 ^ (2 * β n * (2 * β n)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ := t (3 ^ (2 * β n * (2 * β n)) + n + 3) K (Matrix (symplecticIndex g) (symplecticIndex g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (symplecticIndex g) (symplecticIndex g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => r n K (A i) e g (F i) hBeta2 hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha hIntertwines hCancels using fun i => p K (A i) e g (F i) hBeta2 hg ⟨hd, hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, conjReductionHom (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z hDataZ s hs => conjugated_residue_eq_one _ (hDataZ s hs))
    fun w E s hp hs => conjugated_residue_eq_one _ ((F i).law_mod_eq_one_of_good_reduction E (good i w E ((le_of_add_le_left hn).trans_lt hp))
      (N := 3) ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, hNonzero, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := S g ×ˢ U)
    (f := fun i => (x i, conjReductionHom (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, hTMul⟩ := Prod.mk.inj heq
  have lin : IntertwinesComplex (F i).complex (F i').complex (b i' * a i) := ((hIntertwines i').symm8 (hb i')).mul (hxx ▸ hIntertwines i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← hCancels i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, hCancels i]
  obtain ⟨conj, iso⟩ := l K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', hIntertwines2, cf'⟩ := conj s
    rwa [eq_of_conjugacy_and_mod_intertwining (hE i) (Nat.factorial_ne_zero _) inv lin hIntertwines2 keep ((Group.isUnit s).map (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (intertwine_of_conjugated_residue_eq (hb i) (hb i') hTMul s)] at cf'
  exact ⟨i, i', hNonzero, u, φ, hφ⟩

theorem uniform_finiteness_of_id_bound (h : EffectiveGoodReductionFiniteness id) : UniformComputableFiniteness :=
  h.imp fun _ hB => ⟨hB.1, fun n g hg => by simpa using hB.2 n g hg⟩

theorem dimension_finiteness_of_const_bounds (h : ∀ b, EffectiveGoodReductionFiniteness fun _ => b) : ComputableFinitenessByDimension := fun g d => by
  obtain ⟨B, hB, h⟩ := h (g + d)
  exact ⟨fun n => B (n + d), hB.comp (by fun_prop), fun n K _ A hd hD hA good =>
    h (n + d) g (Nat.le_add_right _ _) K A (le_min (hd.trans (Nat.le_add_left _ _)) (by omega)) (by omega) hA
      fun i w E hp => good i w E (by omega)⟩

end PeriodLatticeRealization
