import ScottCompactCutoffGraph
import ScottPhysicalWeakDerivative

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators FourierTransform LinearPMap
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1500000

theorem band_value_toLp (u:L)(n:ℕ):(band_physical_memLp u n).toLp _=bandPhysicalL2 u n:=by
  apply Lp.ext
  exact (band_physical_memLp u n).coeFn_toLp.trans (band_physical_ae u n).symm

theorem band_first_memLp (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i:Fin d)(n:ℕ):
    MemLp (realDir (bandPhysical (u:L) n) (kineticBasis i)) 2 volume:=
  MemLp.ae_eq (band_first_ae u i n) (Lp.memLp (bandFirstLp u i n))

theorem band_second_memLp (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i:Fin d)(n:ℕ):
    MemLp (realDir (realDir (bandPhysical (u:L) n) (kineticBasis i)) (kineticBasis i)) 2 volume:=
  MemLp.ae_eq (band_second_ae u i i n) (Lp.memLp (bandSecondLp u i i n))

theorem band_component_toLp (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain)(n:ℕ):
    (component_lap_memLp I (bandPhysical (u:L) n) (fun i=>band_second_memLp u i n)).toLp _=bandComponentLp I u n:=by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (band_component_ae I u n).symm

theorem compact_diagonal_memLp (G:Space d→H)(hC:ContDiff ℝ 2 G)(hS:HasCompactSupport G)(i:Fin d):
    MemLp (realDir (realDir G (kineticBasis i)) (kineticBasis i)) 2 volume:=by
  have hc:Continuous (realDir (realDir G (kineticBasis i)) (kineticBasis i)):=
    ((realDir_contDiff G hC (kineticBasis i)).continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact hc.memLp_of_hasCompactSupport (realDir_support _ (realDir_support _ hS _) _)

def compactComponentLp (I:Finset (Fin d))(G:Space d→H)(hC:ContDiff ℝ 2 G)(hS:HasCompactSupport G):L:=
  (component_lap_memLp I G (compact_diagonal_memLp G hC hS)).toLp _

theorem compact_component_ae (I:Finset (Fin d))(G:Space d→H)(hC:ContDiff ℝ 2 G)(hS:HasCompactSupport G):
    compactComponentLp I G hC hS=ᵐ[volume] componentNegLap I G:=
  MemLp.coeFn_toLp _

theorem band_cutoff_u_l2 (u:L)(m:ℕ):
    Tendsto (fun n=>compactSmoothL2 (cutoffField (bandPhysical u m) n)
      ((cutoff_field_smooth _ (band_physical_smooth u m) n).of_le (by norm_num)) (cutoff_field_support _ n))
      atTop (𝓝 (bandPhysicalL2 u m)):=by
  rw [←band_value_toLp u m]
  exact cutoff_field_l2 _ (band_physical_memLp u m)

theorem band_cutoff_component_l2 (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain)(m:ℕ):
    Tendsto (fun n=>compactComponentLp I (cutoffField (bandPhysical (u:L) m) n)
      (cutoff_field_smooth _ (band_physical_smooth _ m) n) (cutoff_field_support _ n))
      atTop (𝓝 (bandComponentLp I u m)):=by
  rw [←band_component_toLp I u m]
  exact cutoff_component_l2 I _ (band_physical_smooth _ m) (band_physical_memLp _ m)
    (fun i=>band_first_memLp u i m) (fun i=>band_second_memLp u i m)

/-- Actual C² compactly-supported physical fields are graph-dense for
 every Cartesian component of the full free kinetic domain. -/
theorem compact_component_graph_dense (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain)
    {ε:ℝ}(hε:0<ε):
    ∃ G:Space d→H,∃ hC:ContDiff ℝ 2 G,∃ hS:HasCompactSupport G,
      ‖compactSmoothL2 G (hC.of_le (by norm_num)) hS-(u:L)‖<ε ∧
      ‖compactComponentLp I G hC hS-componentOnFull I u‖<ε:=by
  have h1:=((tendsto_iff_norm_sub_tendsto_zero.mp (band_physical_l2 (u:L))).eventually
    (Iio_mem_nhds (show 0<ε/2 by linarith)))
  have h2:=((tendsto_iff_norm_sub_tendsto_zero.mp (band_component_l2 I u)).eventually
    (Iio_mem_nhds (show 0<ε/2 by linarith)))
  obtain ⟨m,hm1,hm2⟩:∃ m:ℕ,‖bandPhysicalL2 (u:L) m-(u:L)‖<ε/2 ∧
      ‖bandComponentLp I u m-componentOnFull I u‖<ε/2:=(h1.and h2).exists
  have h3:=((tendsto_iff_norm_sub_tendsto_zero.mp (band_cutoff_u_l2 (u:L) m)).eventually
    (Iio_mem_nhds (show 0<ε/2 by linarith)))
  have h4:=((tendsto_iff_norm_sub_tendsto_zero.mp (band_cutoff_component_l2 I u m)).eventually
    (Iio_mem_nhds (show 0<ε/2 by linarith)))
  obtain ⟨n,hn3,hn4⟩:∃ n:ℕ,
    ‖compactSmoothL2 (cutoffField (bandPhysical (u:L) m) n)
      ((cutoff_field_smooth _ (band_physical_smooth _ m) n).of_le (by norm_num)) (cutoff_field_support _ n)-bandPhysicalL2 (u:L) m‖<ε/2 ∧
    ‖compactComponentLp I (cutoffField (bandPhysical (u:L) m) n)
      (cutoff_field_smooth _ (band_physical_smooth _ m) n) (cutoff_field_support _ n)-bandComponentLp I u m‖<ε/2:=(h3.and h4).exists
  refine ⟨cutoffField (bandPhysical (u:L) m) n,cutoff_field_smooth _ (band_physical_smooth _ m) n,cutoff_field_support _ n,?_⟩
  constructor
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (bandPhysicalL2 (u:L) m) _).trans_lt (by linarith)
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (bandComponentLp I u m) _).trans_lt (by linarith)

structure CompactComponentGraphSeq (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain) where
  seq:ℕ→Space d→H
  smooth:∀ n,ContDiff ℝ 2 (seq n)
  compact:∀ n,HasCompactSupport (seq n)
  strongU:Tendsto (fun n=>compactSmoothL2 (seq n) ((smooth n).of_le (by norm_num)) (compact n)) atTop (𝓝 (u:L))
  strongComponent:Tendsto (fun n=>compactComponentLp I (seq n) (smooth n) (compact n)) atTop (𝓝 (componentOnFull I u))

/-- Explicit sequence existence by diagonal selection at reciprocal errors. -/
noncomputable def compact_component_graph_sequence (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain):
    CompactComponentGraphSeq I u:=by
  have h(n:ℕ):∃ G:Space d→H,∃ hC:ContDiff ℝ 2 G,∃ hS:HasCompactSupport G,
    ‖compactSmoothL2 G (hC.of_le (by norm_num)) hS-(u:L)‖<cutoffScale n ∧
    ‖compactComponentLp I G hC hS-componentOnFull I u‖<cutoffScale n:=
      compact_component_graph_dense I u (cutoff_scale_pos n)
  choose G hC hS hU hT using h
  have hzero:Tendsto cutoffScale atTop (𝓝 0):=by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨G,hC,hS,?_ ,?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hU n).le) hzero
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hT n).le) hzero

end
end ScottKinetic
#print axioms ScottKinetic.compact_component_graph_dense
#print axioms ScottKinetic.compact_component_graph_sequence
