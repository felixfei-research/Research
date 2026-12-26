import ScottCoordinateSliceGeometry
import ScottCoulombRelativeHardy

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "P" => Lp H 2 (Measure.prod (volume:Measure (Space d)) (volume:Measure (Space 3)))
set_option maxHeartbeats 1500000

theorem physical_slice_ae (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)(hG:MemLp G 2 volume):
    physicalCoordinateUnitary e (hG.toLp G)=ᵐ[(volume:Measure (Space d)).prod volume]
      (fun z=>coordinateSlice e G z.1 z.2):=by
  have hJ:=physical_coordinate_unitary_ae e (hG.toLp G)
  have hF:=(physical_coordinate_split_measure e).symm.quasiMeasurePreserving.ae_eq_comp hG.coeFn_toLp
  exact hJ.trans hF

theorem physical_compact_slice_ae (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)
    (hC:ContDiff ℝ 2 G)(hS:HasCompactSupport G):
    physicalCoordinateUnitary e (compactSmoothL2 G (hC.of_le (by norm_num)) hS)=ᵐ[(volume:Measure (Space d)).prod volume]
      (fun z=>coordinateSlice e G z.1 z.2):=
  physical_slice_ae e _ (hC.continuous.memLp_of_hasCompactSupport hS)

theorem physical_compact_component_ae (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)
    (hC:ContDiff ℝ 2 G)(hS:HasCompactSupport G):
    physicalCoordinateUnitary e (compactComponentLp (selectedTagIndices e) G hC hS)=ᵐ[(volume:Measure (Space d)).prod volume]
      (fun z=>ScottFourier.realNegLap (coordinateSlice e G z.1) z.2):=by
  have hJ:=(physical_coordinate_unitary_ae e (compactComponentLp (selectedTagIndices e) G hC hS)).trans
    ((physical_coordinate_split_measure e).symm.quasiMeasurePreserving.ae_eq_comp (compact_component_ae _ G hC hS))
  refine hJ.trans (ae_of_all _ ?_)
  intro z
  exact (coordinate_slice_laplacian e G hC z.1 z.2).symm

theorem lp_diff_norm_sq_integral {X:Type*}[MeasurableSpace X]{μ:Measure X}(u v:Lp H 2 μ):
    ‖u-v‖^2=∫ x,‖u x-v x‖^2 ∂μ:=by
  let hU:=Lp.memLp u
  let hV:=Lp.memLp v
  calc
    _=‖(hU.sub hV).toLp _‖^2:=by rw [MemLp.toLp_sub hU hV,Lp.toLp_coeFn u hU,Lp.toLp_coeFn v hV]
    _=_:=ScottFourier.real_l2_norm_sq_physical _ _

theorem actual_l2_integral_error {X:Type*}[MeasurableSpace X]{μ:Measure X}
    (u:Lp H 2 μ)(F:ℕ→Lp H 2 μ)(v:ℕ→X→H)
    (h:Tendsto F atTop (𝓝 u))(ha:∀ n,F n=ᵐ[μ] v n):
    Tendsto (fun n=>∫ x,‖v n x-u x‖^2 ∂μ) atTop (𝓝 0):=by
  have hn:=((tendsto_iff_norm_sub_tendsto_zero.mp h).pow 2)
  simp only [zero_pow (by norm_num:2≠0)] at hn
  apply hn.congr
  intro n
  rw [lp_diff_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [ha n] with x hx
  rw [hx]

/-- The actual physical Coulomb-coordinate graph on the full Euclidean
free kinetic domain: exact measure-preserving coordinate relabeling,
classical C∞ compact slice approximants, strong L² value and Laplacian
limits, and the true component energy bound. -/
theorem actual_cartesian_coulomb_coordinate_graph (e:Fin (d+3)≃Fin d⊕Fin 3)
    (u:(actualFreeKinetic (H:=H) (d:=d+3)).domain):
    ScottFourier.CoulombCoordinateGraph (V:=H) (volume:Measure (Space d)) (actualFreeKinetic (H:=H) (d:=d+3))
      (physicalCoordinateUnitary (H:=H) e) u:=by
  let J:L≃ₗᵢ[ℂ] P:=physicalCoordinateUnitary e
  let I:=selectedTagIndices e
  let q:=smooth_compact_component_graph_sequence I u
  let C : ℕ→L := fun n=>compactSmoothL2 (q.seq n) ((contDiff_infty.mp (q.smooth n)) 0) (q.compact n)
  let D : ℕ→L := fun n=>compactComponentLp I (q.seq n) ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)
  let T:P:=J (componentOnFull I u)
  let seq:=fun n y=>coordinateSlice e (q.seq n) y
  have hSeq(n:ℕ):J (C n)=ᵐ[(volume:Measure (Space d)).prod volume] fun z=>seq n z.1 z.2:=
    physical_compact_slice_ae e _ ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)
  have hSeqD(n:ℕ):J (D n)=ᵐ[(volume:Measure (Space d)).prod volume] fun z=>ScottFourier.realNegLap (seq n z.1) z.2:=
    physical_compact_component_ae e _ ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)
  have hu:Tendsto (fun n=>J (C n)) atTop (𝓝 (J (u:L))):=J.continuous.continuousAt.tendsto.comp q.strongU
  have ht:Tendsto (fun n=>J (D n)) atTop (𝓝 T):=J.continuous.continuousAt.tendsto.comp q.strongComponent
  refine ⟨T,seq,Lp.memLp T,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · intro n
    exact ae_of_all _ (fun y=>⟨coordinate_slice_smooth e _ ((contDiff_infty.mp (q.smooth n)) 2) y,
      coordinate_slice_support e _ (q.compact n) y⟩)
  · intro n
    exact MemLp.ae_eq (hSeq n) (Lp.memLp _)
  · intro n
    exact MemLp.ae_eq (hSeqD n) (Lp.memLp _)
  · exact actual_l2_integral_error (J (u:L)) _ _ hu hSeq
  · exact actual_l2_integral_error T _ _ ht hSeqD
  · change (∫ z, Complex.reCLM (⟪J (u:L) z,T z⟫_ℂ) ∂(volume:Measure (Space d)).prod volume)≤(⟪(u:L),actualFreeKinetic u⟫_ℂ).re
    calc
      _=Complex.reCLM (∫ z,⟪J (u:L) z,T z⟫_ℂ ∂(volume:Measure (Space d)).prod volume):=
        Complex.reCLM.integral_comp_comm (L2.integrable_inner (J (u:L)) T)
      _=(⟪J (u:L),T⟫_ℂ).re:=by rw [L2.inner_def];rfl
      _=(⟪(u:L),componentOnFull I u⟫_ℂ).re:=by change (⟪J (u:L),J (componentOnFull I u)⟫_ℂ).re=_;rw [J.inner_map_map]
      _≤_:=(component_energy_le I u).2

end
end ScottKinetic
#print axioms ScottKinetic.physical_compact_component_ae
#print axioms ScottKinetic.actual_l2_integral_error
#print axioms ScottKinetic.actual_cartesian_coulomb_coordinate_graph
