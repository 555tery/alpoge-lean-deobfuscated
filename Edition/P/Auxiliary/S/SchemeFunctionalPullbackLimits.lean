/- Reading edition
Extends binary scheme functionals to pair indices by pullback limits and transfers
renaming invariance, box estimates and prime defect bounds.
-/

module

public import P.Auxiliary.P.PairPathFiltrationLimits
import P.Auxiliary.H.HeightComparisonsAndIdentityAugmentation

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.BinaryToPair
open PartitionPath

variable {ρ κ ρ' κ' : Type}

def pullScheme (k : ℕ) (s : Scheme2 CoordSlot ρ κ) : Scheme2 BinaryIndex ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩

theorem is_standard_pull_scheme [DecidableEq ρ] {s : Scheme2 CoordSlot ρ κ} (h : s.IsStandard PartitionPath.ImportedChain) (k : ℕ) :
    (pullScheme k s).IsStandard PartitionPath.ImportedChain :=
  ⟨fun i => imported_chain_pull (h.1 i) k, h.2⟩

theorem pull_scheme_glue (k : ℕ) (s : Scheme2 CoordSlot ρ κ) (u : Matrix ρ κ' ℤ) (s' : Scheme2 CoordSlot ρ' κ') :
    pullScheme k (s.glue2 u s') = (pullScheme k s).glue2 u (pullScheme k s') := by
  simp only [Scheme2.glue2, pullScheme, Scheme2.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m : PointModel BinaryIndex}
  {f : Functional BinaryIndex} {f' : Functional CoordSlot}

theorem functional_dist_le_sum_dist (hf : NestedPowerBound PartitionPath.ImportedChain (integratedColumnDimension m.F) f)
    {v : Matrix ρ κ ℤ} (hWitness : HasStandardBasisColumns v)
    {x x' : κ → PartitionPath BinaryIndex} (hx : ∀ i, (x i).ImportedChain) (hx' : ∀ i, (x' i).ImportedChain) (β : κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have hChainCombine : ∀ {x x' : κ → PartitionPath BinaryIndex}, (∀ i, (x i).ImportedChain) → (∀ i, (x' i).ImportedChain) →
      f ⟨v, x, β⟩ - f ⟨v, x', β⟩ ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := fun hx hx' =>
    (hf.scheme_sub_le_sum_pair admissible_chain_closure m.isModelIff ⟨v, _, β⟩ _ ⟨hx, hWitness⟩ hx').trans (Finset.sum_le_sum fun i _ =>
      m.rep.tower_zero_bounds admissible_chain_closure m.isModelIff (hx i) (hx' i))
  exact abs_sub_le_iff.2 ⟨hChainCombine hx hx', by simpa only [dist_comm] using hChainCombine hx' hx⟩

structure IsPullbackLimit (f : Functional BinaryIndex) (f' : Functional CoordSlot) : Prop where
  tendsto : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Scheme2 CoordSlot ρ κ), s.IsStandard PartitionPath.ImportedChain →
    Tendsto (fun k => f (pullScheme k s)) atTop (𝓝 (f' s))

def limitFunctional (f : Functional BinaryIndex) : Functional CoordSlot := fun s => limUnder atTop fun k => f (pullScheme k s)

theorem is_pullback_limit_of_nested_power (hf : NestedPowerBound PartitionPath.ImportedChain
    (integratedColumnDimension m.F) f) : IsPullbackLimit f (limitFunctional f) where
  tendsto s hs := by
    refine CauchySeq.tendsto_limUnder (cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun p => functional_dist_le_sum_dist hf hs.2 (is_standard_pull_scheme hs p.1).1 (is_standard_pull_scheme hs p.2).1 s.β) ?_))
    simpa [pullScheme] using tendsto_finsetSum Finset.univ fun i _ =>
      cauchySeq_iff_tendsto_dist_atTop_0.1 (m.cauchySeq_map_pull (hs.1 i))

theorem integrated_dimension_pullback_limit (m : PointModel BinaryIndex) : IsPullbackLimit (integratedColumnDimension m.F)
    (integratedColumnDimension (limitFiltration m)) where
  tendsto s hs := by
    simp only [integrated_column_dimension_eq_integral]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => abs_column_integral_sub_le_sum_dist m.mass hs.2 _ _ s.β) ?_)
    simpa [pullScheme] using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_iff_dist_tendsto_zero.1 (tendsto_filtration_pull m (hs.1 i))

namespace IsPullbackLimit
variable (lim : IsPullbackLimit f f')
include lim

theorem eq {s : Scheme2 CoordSlot ρ κ} {s' : Scheme2 CoordSlot ρ' κ'} (hs : s.IsStandard PartitionPath.ImportedChain)
    (hs' : s'.IsStandard PartitionPath.ImportedChain)
    (h : ∀ k, f (pullScheme k s) = f (pullScheme k s')) : f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')

theorem le {s : Scheme2 CoordSlot ρ κ} {s' : Scheme2 CoordSlot ρ' κ'} (hs : s.IsStandard PartitionPath.ImportedChain)
    (hs' : s'.IsStandard PartitionPath.ImportedChain)
    (h : ∀ k, f (pullScheme k s) ≤ f (pullScheme k s')) : f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h

theorem move (hf : NestedPowerBound PartitionPath.ImportedChain (integratedColumnDimension m.F) f) (s :
    Scheme2 CoordSlot ρ κ) (g : Equiv.Perm (Config CoordSlot))
    (hs : s.IsStandard PartitionPath.ImportedChain) (hg : IsLocalRenaming g) : f' (s.mapPaths (PartitionPath.move g)) = f' s := by
  obtain ⟨h, hStep, approx⟩ := exists_renamings_approximating_move m hs.1 hg
  have valid : (s.mapPaths (PartitionPath.move g)).IsStandard PartitionPath.ImportedChain := ⟨fun i => (approx i).chain, hs.2⟩
  refine tendsto_nhds_unique (((lim.tendsto _ valid).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun k => functional_dist_le_sum_dist hf hs.2 (is_standard_pull_scheme valid k).1
      (fun i => admissible_chain_closure.move (imported_chain_pull (hs.1 i) k) (hStep k)) s.β) ?_)).congr
    fun k => hf.additionLawsExistIff.move _ (h k) (is_standard_pull_scheme hs k) (hStep k)) (lim.tendsto s hs)
  simpa [pullScheme, Scheme2.mapPaths] using tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_filtration_pull m (approx i).chain).dist (approx i).tendsto

theorem additionLawsExistIff (hf : NestedPowerBound PartitionPath.ImportedChain (integratedColumnDimension m.F) f) :
    BoxEstimates PartitionPath.ImportedChain f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (hs.sum2 hs')).congr fun k => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [Scheme2.sum2, pull_scheme_glue]
    exact hf.additionLawsExistIff.add _ _ (is_standard_pull_scheme hs k) (is_standard_pull_scheme hs' k)
  diag x β hx := tendsto_nhds_unique ((lim.tendsto _ (Scheme2.isStandard_diagonal hx β)).congr fun k =>
    hf.additionLawsExistIff.diag _ β fun j => imported_chain_pull (hx j) k) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hWitness hq := lim.le hs' hs fun k =>
    hf.additionLawsExistIff.mono _ _ p p' q (is_standard_pull_scheme hs k) (is_standard_pull_scheme hs' k) e e' hWitness fun i i' hi =>
      ⟨congrArg (pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  degree_blockSum_ge s u s' hs hs' hb := lim.le (hs.sum2 hs') hb fun k => by
    have valid := is_standard_pull_scheme hb k
    rw [pull_scheme_glue] at valid
    rw [Scheme2.sum2, pull_scheme_glue, pull_scheme_glue]
    exact hf.additionLawsExistIff.degree_blockSum_ge _ u _ (is_standard_pull_scheme hs k) (is_standard_pull_scheme hs' k) valid
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' hOnOther hd :=
    lim.eq ⟨fun i => admissible_chain_closure.add (hs.1 i) hx' (on i) hOnOther hd, hs.2⟩ hs fun k => by
      simpa only [pullScheme, Scheme2.mapPaths, pull_add] using hf.additionLawsExistIff.context _ _ _ _ (is_standard_pull_scheme hs k)
        (fun i => (pull_chain_and_adapted k (hs.1 i) (on i)).2) (imported_chain_pull hx' k)
            (pull_chain_and_adapted k hx' hOnOther).2 (disjoint_binary_index_sets k hd k)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.withShifts fun i => s.β i + c) hs).congr fun k => hf.additionLawsExistIff.raise _ c (is_standard_pull_scheme hs k))
    ((lim.tendsto s hs).add_const _)
end IsPullbackLimit

theorem prime_defects_limit_functional (m : PointModel BinaryIndex) : PrimeDefects PartitionPath.ImportedChain
    (integratedColumnDimension (limitFiltration m)) fun ℓ => limitFunctional (m.Δ ℓ) :=
  have lim := integrated_dimension_pullback_limit m
  have hPrimeGood : ∀ ℓ : ℕ, ℓ.Prime → IsPullbackLimit (m.Δ ℓ) (limitFunctional (m.Δ ℓ)) :=
    fun _ hℓ => is_pullback_limit_of_nested_power (m.isModelIff.nestedBound_at_prime hℓ)
  { additionLawsExistIff := fun ℓ hℓ => (hPrimeGood ℓ hℓ).additionLawsExistIff (m.isModelIff.nestedBound_at_prime hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (hPrimeGood ℓ hℓ).eq hs' hs fun k =>
      m.transfer_prime_family_laws.prime ℓ hℓ _ i (is_standard_pull_scheme hs k) (is_standard_pull_scheme hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((hPrimeGood ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.transfer_prime_family_laws.le ℓ hℓ _ (is_standard_pull_scheme hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, hWeight, hSupport⟩ := exists_support_of_tendsto atTop s.v s.β
        (fun k β => integratedColumnDimension m.F (pullScheme k (s.withShifts β))) (fun β =>
            integratedColumnDimension (limitFiltration m) (s.withShifts β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ * (integratedColumnDimension m.F (pullScheme k s) - m.Δ ℓ (pullScheme k s)))
        (∑ ℓ ∈ P, Real.log ℓ * (integratedColumnDimension (limitFiltration m) s - limitFunctional (m.Δ ℓ) s)) (fun β =>
            lim.tendsto (s.withShifts β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((hPrimeGood ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.transfer_prime_family_laws.star _ (is_standard_pull_scheme hs k) P hP)
      exact ⟨sh, w, share, hWeight, hSupport.trans (le_add_of_nonneg_right hε.le)⟩ }

end AuxiliaryTheory.BinaryToPair
