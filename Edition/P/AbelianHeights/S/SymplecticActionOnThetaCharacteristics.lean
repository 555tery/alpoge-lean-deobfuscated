/- Reading edition
Defines how an integral symplectic matrix permutes level M theta characteristics through
its inverse transpose plus a diagonal correction, and shows the action is bijective and
preserves complete systems of quarter characteristics.
-/

module
public import P.AbelianHeights.T.ThetaProductSurjectivityStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix

variable {g M : ℕ}

def characteristicActionMatrix (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks γ.toBlocks₂₂ (-γ.toBlocks₂₁) (-γ.toBlocks₁₂) γ.toBlocks₁₁

def symplecticDiagonalShift (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) j j)
    fun j => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) j j

def characteristicToIntVec (c : ThetaCharacteristic g M) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => ((c.1 j : ℕ) : ℤ)) fun j => ((c.2 j : ℕ) : ℤ)

def intResidueFin2 (hM : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % M).toNat, by
    have := Int.emod_lt_of_pos x (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

def intVecToCharacteristic (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) : ThetaCharacteristic g M :=
  (fun j => intResidueFin2 hM (v (Sum.inl j)), fun j => intResidueFin2 hM (v (Sum.inr j)))

def actOnCharacteristic (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hM : 0 < M)
    (c : ThetaCharacteristic g M) : ThetaCharacteristic g M :=
  intVecToCharacteristic hM
    (characteristicActionMatrix γ *ᵥ characteristicToIntVec c + ((M / 2 : ℕ) : ℤ) • symplecticDiagonalShift γ)

theorem intModFin_coe_eq_emod (hM : 0 < M) (x : ℤ) : (((intResidueFin2 hM x : Fin M) : ℕ) : ℤ) = x % M := by
  simp only [intResidueFin2]
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast hM.ne'))

theorem characteristicToIntVec_intVecToCharacteristic (hM : 0 < M) (v : Fin g ⊕ Fin g → ℤ) :
    characteristicToIntVec (intVecToCharacteristic hM v) = fun i => v i % M := by
  funext i
  rcases i with j | j <;>
    simp only [characteristicToIntVec, intVecToCharacteristic, Sum.elim_inl, Sum.elim_inr,
      intModFin_coe_eq_emod]

theorem characteristicToIntVec_bounds (c : ThetaCharacteristic g M) (i : Fin g ⊕ Fin g) :
    0 ≤ characteristicToIntVec c i ∧ characteristicToIntVec c i < M := by
  rcases i with j | j <;> simp only [characteristicToIntVec, Sum.elim_inl, Sum.elim_inr] <;>
    exact ⟨by positivity, by exact_mod_cast Fin.isLt _⟩

theorem characteristicToIntVec_injective :
    Function.Injective (characteristicToIntVec : ThetaCharacteristic g M → Fin g ⊕ Fin g → ℤ) := by
  intro c₁ c₂ h
  refine Prod.ext (funext fun j => Fin.ext ?_) (funext fun j => Fin.ext ?_)
  · have := congrFun h (Sum.inl j)
    simp only [characteristicToIntVec, Sum.elim_inl] at this
    exact_mod_cast this
  · have := congrFun h (Sum.inr j)
    simp only [characteristicToIntVec, Sum.elim_inr] at this
    exact_mod_cast this

theorem actionMatrix_eq_neg_J_mul_mul_J (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    characteristicActionMatrix γ = -(J (Fin g) ℤ * γ * J (Fin g) ℤ) := by
  conv_rhs => rw [← fromBlocks_toBlocks γ]
  simp [characteristicActionMatrix, J, fromBlocks_multiply, fromBlocks_neg]

theorem actionMatrix_mul_transpose_eq_one {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : characteristicActionMatrix γ * γᵀ = 1 := by
  have h := SymplecticGroup.mem_iff.mp hγ
  calc characteristicActionMatrix γ * γᵀ = -(J (Fin g) ℤ * (γ * J (Fin g) ℤ * γᵀ)) := by
        simp only [actionMatrix_eq_neg_J_mul_mul_J, Matrix.neg_mul, Matrix.mul_assoc]
    _ = 1 := by rw [h, J_squared, neg_neg]

theorem transpose_mul_actionMatrix_eq_one {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) : γᵀ * characteristicActionMatrix γ = 1 :=
  mul_eq_one_comm.mp (actionMatrix_mul_transpose_eq_one hγ)

private theorem mulVec_modEq_of_modEq {ι : Type*} [Fintype ι] {m : ℤ} (N : Matrix ι ι ℤ)
    {v w : ι → ℤ} (h : ∀ i, v i ≡ w i [ZMOD m]) (i : ι) :
    (N *ᵥ v) i ≡ (N *ᵥ w) i [ZMOD m] := by
  rw [Int.modEq_iff_dvd]
  simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
  exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (h j)) _

private theorem modEq_of_actionMatrix_mulVec_modEq {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {m : ℤ} {v w : Fin g ⊕ Fin g → ℤ}
    (h : ∀ i, (characteristicActionMatrix γ *ᵥ v) i ≡ (characteristicActionMatrix γ *ᵥ w) i [ZMOD m])
    (i : Fin g ⊕ Fin g) : v i ≡ w i [ZMOD m] := by
  have := mulVec_modEq_of_modEq γᵀ h i
  rwa [mulVec_mulVec, mulVec_mulVec, transpose_mul_actionMatrix_eq_one hγ, one_mulVec,
    one_mulVec] at this

theorem actOnCharacteristic_injective {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) :
    Function.Injective (actOnCharacteristic γ hM) := by
  intro c₁ c₂ h
  apply characteristicToIntVec_injective
  have h' := congrArg characteristicToIntVec h
  simp only [actOnCharacteristic, characteristicToIntVec_intVecToCharacteristic] at h'
  funext i
  have hModEq : characteristicToIntVec c₁ i ≡ characteristicToIntVec c₂ i [ZMOD M] :=
    modEq_of_actionMatrix_mulVec_modEq hγ (fun k => Int.ModEq.add_right_cancel' _ (congrFun h' k)) i
  have h₁ := characteristicToIntVec_bounds c₁ i
  have h₂ := characteristicToIntVec_bounds c₂ i
  unfold Int.ModEq at hModEq
  rwa [Int.emod_eq_of_lt h₁.1 h₁.2, Int.emod_eq_of_lt h₂.1 h₂.2] at hModEq

def characteristicActionEquiv {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) : ThetaCharacteristic g M ≃ ThetaCharacteristic g M :=
  Equiv.ofBijective _ (actOnCharacteristic_injective hγ hM).bijective_of_finite

theorem characteristicActionEquiv_apply {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (c : ThetaCharacteristic g M) :
    characteristicActionEquiv hγ hM c = actOnCharacteristic γ hM c := rfl


def intVecToNatPair (w : Fin g ⊕ Fin g → ℤ) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => (w (Sum.inl j)).toNat, fun j => (w (Sum.inr j)).toNat)

def characteristicIntVector (e : (Fin g → ℕ) × (Fin g → ℕ)) : Fin g ⊕ Fin g → ℤ :=
  Sum.elim (fun j => (e.1 j : ℤ)) fun j => (e.2 j : ℤ)

def actOnParityPair (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (e : (Fin g → ℕ) × (Fin g → ℕ)) : (Fin g → ℕ) × (Fin g → ℕ) :=
  intVecToNatPair fun i => (characteristicActionMatrix γ *ᵥ characteristicIntVector e) i % 2

private theorem encodePair_intVecToNatPair {w : Fin g ⊕ Fin g → ℤ} (hw : ∀ i, 0 ≤ w i) :
    characteristicIntVector (intVecToNatPair w) = w := by
  funext i
  rcases i with j | j <;> simp only [characteristicIntVector, intVecToNatPair, Sum.elim_inl, Sum.elim_inr] <;>
    exact Int.toNat_of_nonneg (hw _)

private theorem intVecToNatPair_encodePair (e : (Fin g → ℕ) × (Fin g → ℕ)) :
    intVecToNatPair (characteristicIntVector e) = e := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [intVecToNatPair, characteristicIntVector]

private theorem encodePair_bounds_of_binary {e : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (i : Fin g ⊕ Fin g) : 0 ≤ characteristicIntVector e i ∧ characteristicIntVector e i < 2 := by
  rcases i with j | j
  · simp only [characteristicIntVector, Sum.elim_inl]
    exact ⟨by positivity, by exact_mod_cast (he j).1⟩
  · simp only [characteristicIntVector, Sum.elim_inr]
    exact ⟨by positivity, by exact_mod_cast (he j).2⟩

private theorem eq_of_encodePair_modEq_two {e e' : (Fin g → ℕ) × (Fin g → ℕ)}
    (he : e ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (hEMem11 : e' ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2})
    (h : ∀ i, characteristicIntVector e i ≡ characteristicIntVector e' i [ZMOD 2]) : e = e' := by
  rw [← intVecToNatPair_encodePair e, ← intVecToNatPair_encodePair e']
  congr 1
  funext i
  have h₁ := encodePair_bounds_of_binary he i
  have h₂ := encodePair_bounds_of_binary hEMem11 i
  have := h i
  unfold Int.ModEq at this
  omega

theorem actOnParityPair_bijOn_binary {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    Set.BijOn (actOnParityPair γ) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}
      {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
  have hmaps : ∀ w : Fin g ⊕ Fin g → ℤ,
      intVecToNatPair (fun i => w i % 2) ∈ {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} := by
    intro w j
    simp only [intVecToNatPair]
    constructor <;> omega
  have hnn : ∀ (w : Fin g ⊕ Fin g → ℤ) (i : Fin g ⊕ Fin g), 0 ≤ w i % 2 := fun w i => by omega
  refine ⟨fun e _ => hmaps _, fun e he e' hEMem11 h => ?_, fun e he => ?_⟩
  · apply eq_of_encodePair_modEq_two he hEMem11
    refine modEq_of_actionMatrix_mulVec_modEq hγ fun i => ?_
    have := congrArg characteristicIntVector h
    simp only [actOnParityPair, encodePair_intVecToNatPair (hnn _)] at this
    exact congrFun this i
  · refine ⟨intVecToNatPair fun i => (γᵀ *ᵥ characteristicIntVector e) i % 2, hmaps _, ?_⟩
    apply eq_of_encodePair_modEq_two (hmaps _) he
    intro i
    simp only [encodePair_intVecToNatPair (hnn _)]
    have h₁ : (characteristicActionMatrix γ *ᵥ fun i => (γᵀ *ᵥ characteristicIntVector e) i % 2) i ≡
        (characteristicActionMatrix γ *ᵥ (γᵀ *ᵥ characteristicIntVector e)) i [ZMOD 2] :=
      mulVec_modEq_of_modEq _ (fun k => Int.mod_modEq _ _) i
    rw [mulVec_mulVec, actionMatrix_mul_transpose_eq_one hγ, one_mulVec] at h₁
    exact (Int.mod_modEq _ _).trans h₁

def quarterParityVec (M : ℕ) (v : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℤ :=
  fun i => 4 * v i / M % 2

theorem quarterCharacteristicParity_eq (c : ThetaCharacteristic g M) :
    quarterCharacteristicParity M c = intVecToNatPair (quarterParityVec M (characteristicToIntVec c)) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [quarterCharacteristicParity, intVecToNatPair, quarterParityVec, characteristicToIntVec, Sum.elim_inl,
      Sum.elim_inr] <;>
    · rw [← Int.toNat_natCast (_ / M % 2)]
      congr 1

theorem isQuarterCharacteristic_iff_dvd (c : ThetaCharacteristic g M) :
    isQuarterCharacteristic M c ↔ ∀ i, (M : ℤ) ∣ 4 * characteristicToIntVec c i := by
  simp only [isQuarterCharacteristic, Sum.forall, characteristicToIntVec, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h
    exact ⟨fun j => by exact_mod_cast (h j).1, fun j => by exact_mod_cast (h j).2⟩
  · intro h j
    exact ⟨by exact_mod_cast h.1 j, by exact_mod_cast h.2 j⟩

theorem action_preserves_quarter_parity {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : 0 < M) (h2 : 2 ∣ M) {c : ThetaCharacteristic g M} (hc : isQuarterCharacteristic M c) :
    isQuarterCharacteristic M (actOnCharacteristic γ hM c) ∧
      quarterCharacteristicParity M (actOnCharacteristic γ hM c) = actOnParityPair γ (quarterCharacteristicParity M c) := by
  rw [isQuarterCharacteristic_iff_dvd] at hc ⊢
  set v := characteristicToIntVec c
  set L := characteristicActionMatrix γ
  set s := symplecticDiagonalShift γ
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hMEven : (M : ℤ) = 2 * ((M / 2 : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' h2).symm
  set q : Fin g ⊕ Fin g → ℤ := fun i => 4 * v i / M
  have hq : ∀ i, 4 * v i = M * q i := fun i => (Int.mul_ediv_cancel' (hc i)).symm
  have hScaled : ∀ i, 4 * (L *ᵥ v) i = M * (L *ᵥ q) i := by
    intro i
    have h4 : (4 : ℤ) • v = (M : ℤ) • q := funext fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hq k
    have := congrFun (congrArg (L *ᵥ ·) h4) i
    rw [mulVec_smul, mulVec_smul] at this
    simpa only [Pi.smul_apply, smul_eq_mul] using this
  have hv' : ∀ i, characteristicToIntVec (actOnCharacteristic γ hM c) i =
      ((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) % M := by
    intro i
    simp only [actOnCharacteristic, characteristicToIntVec_intVecToCharacteristic, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, L, v, s]
  have hScaledW : ∀ i, 4 * characteristicToIntVec (actOnCharacteristic γ hM c) i =
      M * ((L *ᵥ q) i + 2 * s i - 4 * (((L *ᵥ v) i + ((M / 2 : ℕ) : ℤ) * s i) / M)) := by
    intro i
    rw [hv', Int.emod_def]
    linear_combination hScaled i - 2 * s i * hMEven
  refine ⟨fun i => ⟨_, hScaledW i⟩, ?_⟩
  rw [quarterCharacteristicParity_eq, quarterCharacteristicParity_eq, actOnParityPair,
    encodePair_intVecToNatPair (fun i => by simp only [quarterParityVec]; omega)]
  congr 1
  funext i
  simp only [quarterParityVec]
  rw [hScaledW i, Int.mul_ediv_cancel_left _ hM'.ne']
  have h₁ : (L *ᵥ fun i => q i % 2) i ≡ (L *ᵥ q) i [ZMOD 2] :=
    mulVec_modEq_of_modEq _ (fun k => Int.mod_modEq _ _) i
  unfold Int.ModEq at h₁
  change _ = (L *ᵥ fun i => q i % 2) i % 2
  omega

theorem completeSystem_map_actionEquiv {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (hM : 0 < M) (h2 : 2 ∣ M)
    (T : Finset (ThetaCharacteristic g M)) (hT : isCompleteCharacteristicSystem M T) :
    isCompleteCharacteristicSystem M (T.map (characteristicActionEquiv hγ hM).toEmbedding) := by
  obtain ⟨hq, hbij⟩ := hT
  have hΦ := actOnParityPair_bijOn_binary hγ
  have hact := fun c (hc : c ∈ T) => action_preserves_quarter_parity (γ := γ) hM h2 (hq c hc)
  refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hx
    exact (hact c hc).1
  · intro x hx
    rw [Finset.coe_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    simp only [Equiv.coe_toEmbedding, characteristicActionEquiv_apply, (hact c hc).2]
    exact hΦ.mapsTo (hbij.mapsTo hc)
  · intro x hx y hy hxy
    rw [Finset.coe_map] at hx hy
    obtain ⟨c, hc, rfl⟩ := hx
    obtain ⟨d, hd, rfl⟩ := hy
    simp only [Equiv.coe_toEmbedding, characteristicActionEquiv_apply, (hact c hc).2,
      (hact d hd).2] at hxy ⊢
    rw [hbij.injOn hc hd (hΦ.injOn (hbij.mapsTo hc) (hbij.mapsTo hd) hxy)]
  · intro e he
    obtain ⟨e', hEMem11, rfl⟩ := hΦ.surjOn he
    obtain ⟨c, hc, rfl⟩ := hbij.surjOn hEMem11
    refine ⟨characteristicActionEquiv hγ hM c, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact ⟨c, hc, rfl⟩
    · rw [characteristicActionEquiv_apply, (hact c hc).2]

end ArithmeticCore.AbelianHeights2
