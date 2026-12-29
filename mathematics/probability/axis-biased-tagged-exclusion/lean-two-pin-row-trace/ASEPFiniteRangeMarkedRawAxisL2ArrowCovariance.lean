import ASEPFiniteRangeMarkedRawAxisArrowCovariance
import ASEPFiniteRangeMarkedAxisL2ArrowLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000
theorem asepFiniteRangeMarkedRawAxisL2ArrowCovariance (D:Finset Site) (hD0:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k l:Fin 2) (T:NNReal):
    inner ℝ (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T)
      (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos l T)=
      (T:ℝ)*(inner ℂ (asepFiniteRangeRawTagArrowField ρ D p k) (asepFiniteRangeRawTagArrowField ρ D p l)).re:=by
  unfold asepFiniteRangeMarkedAxisRawMartingaleL2Vector
  rw [L2.inner_def]
  have hE:(fun a=>inner ℝ ((asepFiniteRangeMarkedAxisRawMartingaleL2 D ρ hρ hρ1 p hp hpos k T).toLp _ a)
      ((asepFiniteRangeMarkedAxisRawMartingaleL2 D ρ hρ hρ1 p hp hpos l T).toLp _ a))=ᶠ[ae (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)]
      (fun a=>asepFiniteRangeMarkedAxisRawMartingale D p k T a*asepFiniteRangeMarkedAxisRawMartingale D p l T a):=by
    filter_upwards [(asepFiniteRangeMarkedAxisRawMartingaleL2 D ρ hρ hρ1 p hp hpos k T).coeFn_toLp,
      (asepFiniteRangeMarkedAxisRawMartingaleL2 D ρ hρ hρ1 p hp hpos l T).coeFn_toLp] with a h1 h2
    rw [h1,h2]
    simp [RCLike.inner_apply,mul_comm]
  rw [integral_congr_ae hE]
  exact asepFiniteRangeMarkedRawAxisCovarianceExact D hD0 ρ hρ hρ1 p hp k l T

#print axioms asepFiniteRangeMarkedRawAxisL2ArrowCovariance
end
end ASEPTwoPin
