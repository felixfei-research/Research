import BoseShufflePartition

open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1300000

theorem sector_kernel_aemeasurable (Q : ℕ) (β U μ J : ℝ) (s t : MarkShape) :
    AEMeasurable (fun x : Times s.1 × Times t.1 =>
      bondKernel Q β U μ J ⟨s,x.1⟩ ⟨t,x.2⟩) ((sectorMeasure s).prod (sectorMeasure t)) := by
  classical
  let f (p : Equiv.Perm (Fin (s.1+t.1))) (x : Times s.1 × Times t.1) :=
    pathKernel Q β U μ J (joinEventsOn ⟨s,x.1⟩ ⟨t,x.2⟩ p)
  let g (x : Times s.1 × Times t.1) := ∑ p, (chamberOnSector s t p).indicator (f p) x
  have hg : Measurable g := Finset.measurable_sum _ fun p _ =>
    (measurable_fixed_merge_word Q β U μ J s t p).indicator (chamberOnSector_measurable s t p)
  refine hg.aemeasurable.congr ?_
  change ∀ᵐ x ∂_, g x = _
  unfold sectorMeasure
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem ((simplex_measurable _ _).prod (simplex_measurable _ _)),
      ae_restrict_of_ae (ae_join_injective s t)] with x hx hi
  let z := mergeTimeEquiv s.1 t.1 x
  let p := Tuple.sort z
  have hz : joinTimes ⟨s,x.1⟩ ⟨t,x.2⟩ = z := join_eq_merge _ _
  rw [hz] at hi
  have ht (i : Fin (s.1+t.1)) : z i ∈ Ioo (0:ℝ) 1 := by
    change mergeTimeEquiv s.1 t.1 (x.1,x.2) i ∈ _
    rw [← join_eq_merge (⟨s,x.1⟩ : BondHistory) (⟨t,x.2⟩ : BondHistory)]
    unfold joinTimes
    rcases h : finSumFinEquiv.symm i with k | l
    · simpa only [Function.comp_apply,h,Sum.elim_inl] using hx.1.2 k
    · simpa only [Function.comp_apply,h,Sum.elim_inr] using hx.2.2 l
  have hp : x ∈ chamberOnSector s t p := by
    exact ⟨(Tuple.monotone_sort z).strictMono_of_injective (hi.comp p.injective),fun i => ht _⟩
  unfold g bondKernel
  rw [hz,if_pos hi, Finset.sum_eq_single p, indicator_of_mem hp]
  · intro q _ hq
    have hn : x ∉ chamberOnSector s t q := fun hx =>
      Set.disjoint_left.mp (chamberOnSector_pairwise s t hq) hx hp
    simp [hn]
  · simp

theorem physical_kernel_aemeasurable (Q : ℕ) (β U μ J : ℝ) :
    AEMeasurable (fun x : BondHistory × BondHistory => bondKernel Q β U μ J x.1 x.2)
      (bondMeasure.prod bondMeasure) := by
  rw [bondMeasure,Measure.prod_sum,aemeasurable_sum_measure_iff]
  rintro ⟨s,t⟩
  rw [Measure.map_prod_map _ _ (measurable_history_mk _) (measurable_history_mk _)]
  exact (pairEmbedding s t).aemeasurable_map_iff.mpr (sector_kernel_aemeasurable Q β U μ J s t)

theorem physical_hs_square_limit (β U μ J : ℝ) :
    (∫⁻ x : BondHistory × BondHistory, infiniteBondKernel β U μ J x.1 x.2 ^ 2
      ∂(bondMeasure.prod bondMeasure)) =
    ⨆ Q : ℕ, ∫⁻ x : BondHistory × BondHistory,
      ENNReal.ofReal (bondKernel Q β U μ J x.1 x.2 * bondKernel Q β U μ J x.1 x.2)
      ∂(bondMeasure.prod bondMeasure) := by
  have hm Q := (physical_kernel_aemeasurable Q β U μ J).ennreal_ofReal
  let f (Q : ℕ) (x : BondHistory × BondHistory) := ENNReal.ofReal (bondKernel Q β U μ J x.1 x.2)
  have hl (x : BondHistory × BondHistory) : Monotone fun Q => f Q x :=
    fun m n h => ENNReal.ofReal_le_ofReal (bondKernel_monotone β U μ J x.1 x.2 h)
  have e (x : BondHistory × BondHistory) : infiniteBondKernel β U μ J x.1 x.2 ^ 2 =
      ⨆ Q, f Q x * f Q x := by
    rw [pow_two,infiniteBondKernel,ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    change (⨆ i, ⨆ j, f i x * f j x) = _
    apply le_antisymm
    · refine iSup_le fun i => iSup_le fun j => ?_
      exact (mul_le_mul' (hl x (le_max_left i j)) (hl x (le_max_right i j))).trans (le_iSup (fun k => f k x * f k x) (max i j))
    · exact iSup_le fun i => (le_iSup (fun j => f i x * f j x) i).trans (le_iSup (fun k => ⨆ j, f k x * f j x) i)
  simp_rw [e]
  have hM : Monotone (fun Q x => f Q x * f Q x) :=
    fun i j h x => mul_le_mul' (hl x h) (hl x h)
  rw [lintegral_iSup' (fun Q => (hm Q).mul (hm Q))
    (Filter.Eventually.of_forall (fun x i j hij => hM hij x))]
  congr 1
  funext Q
  simp only [f, ← ENNReal.ofReal_mul (bondKernel_nn Q β U μ J _ _)]

end BoseTransfer
