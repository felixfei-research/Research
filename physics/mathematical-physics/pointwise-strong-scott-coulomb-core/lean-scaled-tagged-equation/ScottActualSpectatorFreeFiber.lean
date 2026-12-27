import ScottActualTaggedEquation

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
local notation "B" => actualFreeKinetic (H:=H) (d:=d)
local notation "F" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 2000000

theorem physical_compact_spectator_component_ae (e:Fin (d+3)≃Fin d⊕Fin 3)(G:Space (d+3)→H)
    (hC:ContDiff ℝ 2 G)(hS:HasCompactSupport G):
    physicalCoordinateUnitary e (compactComponentLp (spectatorIndices e) G hC hS)=ᵐ[(volume:Measure (Space d)).prod volume]
      (fun z=>negLap (spectatorSlice e G z.2) z.1):=by
  have hJ:=(physical_coordinate_unitary_ae e (compactComponentLp (spectatorIndices e) G hC hS)).trans
    ((physical_coordinate_split_measure e).symm.quasiMeasurePreserving.ae_eq_comp (compact_component_ae _ G hC hS))
  refine hJ.trans (ae_of_all _ ?_)
  intro z
  exact (spectator_slice_laplacian e G hC z.1 z.2).symm

/-- Genuine spectator H² graph almost everywhere in the physical tag
coordinate, for every full molecular H² vector. This is derived from
actual compact smooth graph approximations, Fubini and closedness, not
assumed as a fibre regularity input. -/
theorem actual_spectator_free_fiber (e:Fin (d+3)≃Fin d⊕Fin 3)(u:(A).domain):
    let U:=physicalCoordinateUnitary (H:=H) e (u:L)
    let T:=physicalCoordinateUnitary (H:=H) e (componentOnFull (spectatorIndices e) u)
    ∀ᵐ x ∂(volume:Measure (Space 3)),
      ∃ hu:MemLp (fun y=>U (y,x)) 2 volume,∃ ht:MemLp (fun y=>T (y,x)) 2 volume,
        (hu.toLp _,ht.toLp _)∈(B).graph:=by
  intro U T
  let J:=physicalCoordinateUnitary (H:=H) e
  let q:=smooth_compact_component_graph_sequence (spectatorIndices e) u
  let C:=fun n=>J (compactSmoothL2 (q.seq n) ((contDiff_infty.mp (q.smooth n)) 0) (q.compact n))
  let D:=fun n=>J (compactComponentLp (spectatorIndices e) (q.seq n)
    ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n))
  have hC:Tendsto C atTop (𝓝 U):=J.continuous.continuousAt.tendsto.comp q.strongU
  have hD:Tendsto D atTop (𝓝 T):=J.continuous.continuousAt.tendsto.comp q.strongComponent
  obtain ⟨σ,hσ,hConv⟩:=actual_product_fiber_subsequence U T C D hC hD
  have hRawC (n:ℕ):C n=ᵐ[(volume:Measure (Space d)).prod volume]
    (fun z=>spectatorSlice e (q.seq n) z.2 z.1):=
      physical_compact_slice_ae e _ ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)
  have hRawD (n:ℕ):D n=ᵐ[(volume:Measure (Space d)).prod volume]
    (fun z=>negLap (spectatorSlice e (q.seq n) z.2) z.1):=
      physical_compact_spectator_component_ae e _ ((contDiff_infty.mp (q.smooth n)) 2) (q.compact n)
  have hSwap:MeasurePreserving (Prod.swap:Space 3×Space d→Space d×Space 3) (volume.prod volume) (volume.prod volume):=Measure.measurePreserving_swap
  have hSliceC:∀ᵐ x ∂(volume:Measure (Space 3)),∀ n,∀ᵐ y ∂(volume:Measure (Space d)),
      C n (y,x)=spectatorSlice e (q.seq n) x y:=ae_all_iff.mpr (fun n=>Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae_eq_comp (hRawC n)))
  have hSliceD:∀ᵐ x ∂(volume:Measure (Space 3)),∀ n,∀ᵐ y ∂(volume:Measure (Space d)),
      D n (y,x)=negLap (spectatorSlice e (q.seq n) x) y:=ae_all_iff.mpr (fun n=>Measure.ae_ae_of_ae_prod (hSwap.quasiMeasurePreserving.ae_eq_comp (hRawD n)))
  filter_upwards [actual_product_memLp_slice U,actual_product_memLp_slice T,hConv,hSliceC,hSliceD] with x hu ht hc hsc hsd
  refine ⟨hu,ht,?_⟩
  let f:=fun n=>spectatorSlice e (q.seq (σ n)) x
  have hf (n:ℕ):ContDiff ℝ 2 (f n):=spectator_slice_smooth e _ ((contDiff_infty.mp (q.smooth (σ n))) 2) x
  have hs (n:ℕ):HasCompactSupport (f n):=spectator_slice_support e _ (q.compact (σ n)) x
  have hfm(n:ℕ):MemLp (f n) 2 volume:=(hf n).continuous.memLp_of_hasCompactSupport (hs n)
  have htm(n:ℕ):MemLp (negLap (f n)) 2 volume:=(compact_negLap_continuous _ (hf n)).memLp_of_hasCompactSupport (compact_negLap_support _ (hs n))
  have hEU:Tendsto (fun n=>∫ y,‖f n y-U (y,x)‖^2) atTop (𝓝 0):=by
    apply hc.1.congr
    intro n
    apply integral_congr_ae
    filter_upwards [hsc (σ n)] with y hy
    rw [hy]
  have hET:Tendsto (fun n=>∫ y,‖negLap (f n) y-T (y,x)‖^2) atTop (𝓝 0):=by
    apply hc.2.congr
    intro n
    apply integral_congr_ae
    filter_upwards [hsd (σ n)] with y hy
    rw [hy]
  let w:=fun n=>compactFreeDom (f n) (hf n) (hs n)
  have hW:Tendsto (fun n=>(w n:F)) atTop (𝓝 (hu.toLp _)):=
    ScottFourier.actual_real_l2_convergence (fun y=>U (y,x)) f hu hfm hEU
  have hT:Tendsto (fun n=>B (w n)) atTop (𝓝 (ht.toLp _)):=by
    have hh:=ScottFourier.actual_real_l2_convergence (fun y=>T (y,x)) (fun n=>negLap (f n)) ht htm hET
    apply hh.congr
    intro n
    rw [compact_free_map]
    rfl
  have hB:IsSelfAdjoint (B):=actual_free_kinetic_selfadjoint
  exact hB.isClosed.mem_of_tendsto (hW.prodMk_nhds hT) (Eventually.of_forall (fun n=>(B).mem_graph (w n)))

end
end ScottKinetic
#print axioms ScottKinetic.actual_spectator_free_fiber
