import FrohlichActualDensityTriangle
noncomputable section
set_option maxHeartbeats 700000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem actual_slice_mass_cont (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)(i:κ):
    Continuous (actualSliceMass u i):=by
  let μ:=particleVolume {j:κ//j≠i}
  let K:=(fun X:κ→PhysSpace=>(splitOne i X).2) '' tsupport u
  have hK:IsCompact K:=hc.isCompact.image (continuous_snd.comp (coordinate_split_continuous i))
  obtain ⟨C,hC⟩ : BddAbove ((fun X=>‖u X‖) '' tsupport u) := hc.isCompact.bddAbove_image hu.norm.continuousOn
  let D:=max C 0
  have hD(X:κ→PhysSpace):‖u X‖≤D:=by
    by_cases hx:X∈tsupport u
    · exact (hC ⟨_,hx,rfl⟩).trans (le_max_left _ _)
    · have H:u X=0:=by by_contra h;exact hx (subset_tsupport _ h)
      simp [H,D]
  have hDom:Integrable (K.indicator (fun _=>D^2)) μ:=
    (integrableOn_const (C:=D^2) hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  unfold actualSliceMass
  apply continuous_of_dominated (bound:=K.indicator (fun _=>D^2))
  · intro x
    exact ((actual_slice_continuous u hu i x).norm.pow 2).measurable.aestronglyMeasurable
  · intro x
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases ht:t∈K
    · rw [indicator_of_mem ht]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD _) _
    · rw [indicator_of_notMem ht]
      have H:actualSlice u i x t=0:=by
        by_contra hh
        apply ht
        exact ⟨(splitOne i).symm (x,t),subset_tsupport _ hh,by simp⟩
      simp [H]
  · exact hDom
  · exact Eventually.of_forall (fun t=>((hu.comp ((coordinate_split_inv_continuous i).comp
      (continuous_id.prodMk continuous_const))).norm.pow 2))

theorem actual_slice_mass_compact (u:(κ→PhysSpace)→E)(hc:HasCompactSupport u)(i:κ):
    HasCompactSupport (actualSliceMass u i):=by
  let K:=(fun X:κ→PhysSpace=>X i) '' tsupport u
  apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image (continuous_apply i))
  intro x hx
  by_contra H
  have hz(t:{j:κ//j≠i}→PhysSpace):actualSlice u i x t=0:=by
    by_contra h
    exact H ⟨_,subset_tsupport _ h,splitOne_symm_first i (x,t)⟩
  exact hx (by simp [actualSliceMass,hz])

theorem actual_ordinary_density_integrable_rpow (u:(κ→PhysSpace)→E)(hu:Continuous u)(hc:HasCompactSupport u)
    (p:ℝ)(hp:0<p):Integrable (fun x=>ordinaryParticleDensity u x^p) volume:=by
  have hC:Continuous (ordinaryParticleDensity u):=continuous_finset_sum _ (fun i _=>actual_slice_mass_cont u hu hc i)
  have hK:HasCompactSupport (ordinaryParticleDensity u):=by
    let T:=⋃ i:κ,tsupport (actualSliceMass u i)
    have hT:IsCompact T:=isCompact_iUnion (fun i=>(actual_slice_mass_compact u hc i).isCompact)
    apply HasCompactSupport.of_support_subset_isCompact hT
    intro x hx
    by_contra H
    have h0(i:κ):actualSliceMass u i x=0:=by
      by_contra h
      exact H (mem_iUnion.mpr ⟨i,subset_tsupport _ h⟩)
    exact hx (by change (∑ i:κ,actualSliceMass u i x)=0; simp [h0])
  have h0(x:PhysSpace):0≤ordinaryParticleDensity u x:=Finset.sum_nonneg (fun i _=>actual_slice_mass_nonneg u i x)
  exact (hC.rpow_const (fun x=>Or.inr hp.le)).integrable_of_hasCompactSupport
    (hK.comp_left (g:=fun x:ℝ=>x^p) (Real.zero_rpow hp.ne'))

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_ordinary_density_integrable_rpow
