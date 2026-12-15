/- Reading edition
Proves computability of the exponent, auxiliary parameter, required degree and height
threshold, then combines the reduction hypotheses to obtain effective uniform abc.
-/

module
public import P.Arithmetic.U.UniformHeightBoundsFromRuleExposure

@[expose] public section

noncomputable section
namespace ArithmeticCore
open HeightElimination

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem computable_nat_add (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem computable_nat_mul (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem computable_nat_pow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_nat_const (c : ℕ) : Computable fun _ : α => c := Computable.const c

theorem computable_exponent_r {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => exponentR (d a) (t a) :=
  computable_nat_mul (computable_nat_mul (computable_nat_const 22) (computable_nat_add ht (computable_nat_const 2))) (computable_nat_pow (computable_nat_const 2) (computable_nat_add hd (computable_nat_const 2)))
theorem computable_lambda (s : ℕ) {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => certificateScaleIndex s (d a) (t a) :=
  computable_nat_mul (computable_nat_mul (computable_nat_const (40 * (s + 1))) (computable_nat_add ht (computable_nat_const 2))) (computable_nat_pow (computable_nat_const 2) (computable_nat_add hd (computable_nat_const 2)))
theorem computable_required_degree (s : ℕ) {d r l m κ : α → ℕ} (hd : Computable d) (hr : Computable r) (hl : Computable l)
    (hm : Computable m) (hκ : Computable κ) : Computable fun a => requiredDegree (d a) (r a) s (l a) (m a) (κ a) :=
  computable_nat_mul (computable_nat_mul (computable_nat_mul (computable_nat_const 100) hd) (computable_nat_pow hr (computable_nat_const 4)))
    (computable_nat_add (computable_nat_mul (computable_nat_mul (computable_nat_const 8) (computable_nat_pow (computable_nat_add hm (computable_nat_const 1)) (computable_nat_const 2))) (computable_nat_add (computable_nat_add hl (computable_nat_const s)) (computable_nat_const 1)))
      (computable_nat_mul (computable_nat_pow (computable_nat_mul (computable_nat_const 8) hd) (computable_nat_add hd (computable_nat_const 1))) (computable_nat_add hκ (computable_nat_const 1))))
theorem computable_height_threshold {cF : ℕ → ℕ → ℕ} (hc : Computable₂ cF) {d t J Q : α → ℕ} (hd : Computable d) (ht : Computable t)
    (hIndexJ : Computable J) (hQ : Computable Q) : Computable fun a => auxiliaryBound4 cF (d a) (t a) (J a) (Q a) :=
  computable_nat_add (computable_nat_add (computable_nat_add (computable_nat_mul (computable_exponent_r hd ht) (hc.comp hd (computable_exponent_r hd ht))) hIndexJ) hQ) (computable_nat_const 1)
end Calculus

theorem effective_uniform_abc_of_reductions {importedConstantSizeC importedBlockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (growthScale : Computable importedConstantSizeC) (hBlockComputable : Computable importedBlockSize)
    (cc : Computable₂ cF) (hM : ComputableExposureThreshold) (hE : ComputableAuxiliaryCertificates) (hC : IntegerVanishingReduction importedConstantSizeC) (hO : numberFieldVanishingReduction importedBlockSize)
    (hF : IntegralTupleConstruction cF) (hA : nullMembershipStatement) (hG : HeightBoundReduction) : StatementData.EffectiveUniformAbc := by
  obtain ⟨B, hBSpec, hBBound, hB⟩ := hM
  obtain ⟨s, degFn, kf, cm, hCmSpec, hs⟩ := hE
  let k : ℕ → ℕ → ℕ := fun d t => requiredDegree d (exponentR d t) s (certificateScaleIndex s d t) (degFn (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t))
  have cl := computable_lambda s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => k a.1 a.2 :=
    computable_required_degree s Computable.fst (computable_exponent_r Computable.fst Computable.snd) cl (cm.comp cl) (hCmSpec.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => importedBlockSize (k a.1 a.2) := hBlockComputable.comp hk
  have h2 : Computable fun a : ℕ × ℕ => importedConstantSizeC (importedBlockSize (k a.1 a.2)) := growthScale.comp h1
  have h3 : Computable fun a : ℕ × ℕ => B (importedConstantSizeC (importedBlockSize (k a.1 a.2))) := hBSpec.comp h2
  refine ⟨fun d t => auxiliaryBound4 cF d t ((B (importedConstantSizeC (importedBlockSize (k d t))) + B (importedConstantSizeC (importedBlockSize (k d t))) + 1) * importedConstantSizeC (importedBlockSize (k d t)))
    (((B (importedConstantSizeC (importedBlockSize (k d t))) + 1) * importedConstantSizeC (importedBlockSize (k d t)) + 1) * importedBlockSize (k d t)),
    computable_height_threshold cc Computable.fst Computable.snd (computable_nat_mul (computable_nat_add (computable_nat_add h3 h3) (computable_nat_const 1)) h2)
      (computable_nat_mul (computable_nat_add (computable_nat_mul (computable_nat_add h3 (computable_nat_const 1)) h2) (computable_nat_const 1)) h1), fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact bound_of_zero _ _
  obtain ⟨𝒯, hT, h⟩ := height_bound_of_rule_list_exposure hC hO hF hA hG hd (hs (certificateScaleIndex s d t))
  exact h _ _ fun T hT' => (hB T (hT T hT').1).mono (hBBound (hT T hT').2) (hBBound (hT T hT').2)

end ArithmeticCore
