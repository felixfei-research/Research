import RobinAnisotropicGraph
import RobinClosureTransfer
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem anisotropic_pull_smooth (c L e : ℝ) : ContDiff ℝ ∞ (anisotropicPull c L e) := by
  unfold anisotropicPull
  have hx : ContDiff ℝ ∞ (fun z : Point 2=>euclideanX z) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff
  have hy : ContDiff ℝ ∞ (fun z : Point 2=>euclideanY z) :=
    (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff
  exact robinPlaneCLE.symm.contDiff.comp ((contDiff_const.add (hx.const_smul L)).prodMk (hy.const_smul e))
theorem anisotropic_pull_axis_line (c L e : ℝ) (z : Point 2) (i : Fin 2) (t : ℝ) :
    anisotropicPull c L e (z+t•EuclideanSpace.single i 1)=
      anisotropicPull c L e z+(t*anisotropicFactor L e i)•EuclideanSpace.single i 1 := by
  unfold anisotropicPull anisotropicFactor
  ext j
  fin_cases i <;> fin_cases j <;> simp [planeCart,euclideanX,euclideanY,EuclideanSpace.single_apply,PiLp.add_apply,PiLp.smul_apply] <;> ring
theorem anisotropic_smooth_partial (c L e : ℝ) {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 2) (z : Point 2) :
    bulkPartial i (f∘anisotropicPull c L e) z=anisotropicFactor L e i*bulkPartial i f (anisotropicPull c L e z) := by
  have hp:=hf.comp ((anisotropic_pull_smooth c L e).of_le (by norm_num))
  unfold bulkPartial
  rw [←(hp.differentiable (by norm_num) z).lineDeriv_eq_fderiv,
    ←(hf.differentiable (by norm_num) (anisotropicPull c L e z)).lineDeriv_eq_fderiv]
  unfold lineDeriv
  simp_rw [Function.comp_apply,anisotropic_pull_axis_line]
  have hD : HasDerivAt (fun t : ℝ=>f (anisotropicPull c L e z+t•EuclideanSpace.single i 1))
      (deriv (fun t : ℝ=>f (anisotropicPull c L e z+t•EuclideanSpace.single i 1)) 0) 0 := by
    have hC : ContDiff ℝ 1 (fun t : ℝ=>f (anisotropicPull c L e z+t•EuclideanSpace.single i 1)) := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact (hC.differentiable (by norm_num) 0).hasDerivAt
  have hI : HasDerivAt (fun t : ℝ=>t*anisotropicFactor L e i) (anisotropicFactor L e i) 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const (anisotropicFactor L e i)
  have hD' : HasDerivAt (fun t : ℝ=>f (anisotropicPull c L e z + t • EuclideanSpace.single i 1)) (deriv (fun t : ℝ=>f (anisotropicPull c L e z+t•EuclideanSpace.single i 1)) 0) ((fun t : ℝ=>t*anisotropicFactor L e i) 0) := by simpa using hD
  have H:=hD'.comp 0 hI
  simpa [Function.comp_def,mul_comm] using H.deriv
theorem anisotropic_smooth_graph (K : Region 2) (c L e : ℝ) (hL : 0<L) (he : 0<e)
    {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f) :
    anisotropicBulkGraph K c L e hL he (regionJet K f hf)=
      regionJet (anisotropicRegion K c L e hL he) (f∘anisotropicPull c L e)
        (hf.comp ((anisotropic_pull_smooth c L e).of_le (by norm_num))) := by
  let D:=anisotropicRegion K c L e hL he
  let g:=f∘anisotropicPull c L e
  have hg:ContDiff ℝ 1 g:=hf.comp ((anisotropic_pull_smooth c L e).of_le (by norm_num))
  apply bulkGraph_ext
  · rw [anisotropic_graph_mass_map]
    apply Lp.ext
    change (anisotropicBulkPull K c L e hL he (massMap K.carrier (regionJet K f hf)):Point 2→ℝ)=ᵐ[BulkMeasure D.carrier] _
    have h1:=anisotropic_bulk_pull_ae K c L e hL he (massMap K.carrier (regionJet K f hf))
    have h2 : (massMap K.carrier (regionJet K f hf):Point 2→ℝ)=ᵐ[BulkMeasure K.carrier] f :=
      (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hf.continuous).coeFn_toLp
    have h2':=(measure_pull_congr _ _ _ (anisotropic_pull_cont c L e).measurable (anisotropic_bulk_map K c L e hL he) h2)
    have h3 : (massMap D.carrier (regionJet D g hg):Point 2→ℝ)=ᵐ[BulkMeasure D.carrier] g :=
      (cont_memLp_bounded_region D.compactClosure subset_closure D.open_carrier.measurableSet hg.continuous).coeFn_toLp
    exact h1.trans (h2'.trans h3.symm)
  · intro i
    rw [anisotropic_graph_partial_map]
    apply Lp.ext
    have h1:=anisotropic_bulk_pull_ae K c L e hL he (partialMap K.carrier i (regionJet K f hf))
    have h2 : (partialMap K.carrier i (regionJet K f hf):Point 2→ℝ)=ᵐ[BulkMeasure K.carrier] bulkPartial i f :=
      (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (partial_continuous hf i)).coeFn_toLp
    have h2':=(measure_pull_congr _ _ _ (anisotropic_pull_cont c L e).measurable (anisotropic_bulk_map K c L e hL he) h2)
    have h3 : (partialMap D.carrier i (regionJet D g hg):Point 2→ℝ)=ᵐ[BulkMeasure D.carrier] bulkPartial i g :=
      (cont_memLp_bounded_region D.compactClosure subset_closure D.open_carrier.measurableSet (partial_continuous hg i)).coeFn_toLp
    filter_upwards [Lp.coeFn_smul (anisotropicFactor L e i) (anisotropicBulkPull K c L e hL he (partialMap K.carrier i (regionJet K f hf))),h1,h2',h3] with z h0 hz hw hG
    rw [h0,Pi.smul_apply,smul_eq_mul,hz]
    change _=partialMap D.carrier i (regionJet D g hg) z
    rw [hG,anisotropic_smooth_partial c L e hf i z]
    exact congrArg (fun t=>anisotropicFactor L e i*t) hw
#print axioms anisotropic_pull_smooth
#print axioms anisotropic_pull_axis_line
#print axioms anisotropic_smooth_partial
#print axioms anisotropic_smooth_graph
end RobinFull
