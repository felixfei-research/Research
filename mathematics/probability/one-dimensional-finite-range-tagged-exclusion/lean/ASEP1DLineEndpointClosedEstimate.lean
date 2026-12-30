import ASEP1DLineEndpointCylinderEstimate
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem lineEndpoint_closedEstimate (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1)
    (ha:a∈(lineGeneratorGraph m S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure) (t:NNReal):
    (lineEndpointNorm m S hS ρ hρ hρ1 p hp hpos a.1 t)^2≤4*(t:ℝ)*(-inner ℝ a.1 a.2)+4*(t:ℝ)^2*‖a.2‖^2:=by
  let V:=lineCylinderToLp ρ hρ hρ1
  let U:=lineGeneratorLinear m S hS p hp L hL hZ
  let P:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos t
  let Q:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0
  let C:Set (LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1):={a|‖P a.1-Q a.1‖^2≤4*(t:ℝ)*(-inner ℝ a.1 a.2)+4*(t:ℝ)^2*‖a.2‖^2}
  have hC:IsClosed C:=isClosed_le (((P.continuous.comp continuous_fst).sub (Q.continuous.comp continuous_fst)).norm.pow 2)
    ((continuous_const.mul ((continuous_fst.inner continuous_snd).neg)).add (continuous_const.mul (continuous_snd.norm.pow 2)))
  apply closure_minimal _ hC ha
  intro b hb
  obtain ⟨F,rfl⟩:=hb
  exact lineEndpoint_cylinderEstimate m S hS ρ hρ hρ1 p hp hpos L hL hZ F t
theorem lineEndpointNorm_sq_integral (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (f:LineL2 ρ hρ hρ1) (t:NNReal):
    (lineEndpointNorm m S hS ρ hρ hρ1 p hp hpos f t)^2=
      ∫a,(f (lineObserved m S a t)-f (lineObserved m S a 0))^2 ∂pathLaw S ρ hρ hρ1 p hp:=by
  let P:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos t
  let Q:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0
  unfold lineEndpointNorm
  change ‖P f-Q f‖^2=_
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (P f) (Q f),Lp.coeFn_compMeasurePreserving f (lineObservedMP m S hS ρ hρ hρ1 p hp hpos t),
    Lp.coeFn_compMeasurePreserving f (lineObservedMP m S hS ρ hρ hρ1 p hp hpos 0)] with a h1 h2 h3
  change inner ℝ ((P f-Q f) a) ((P f-Q f) a)=_
  rw [h1]
  change inner ℝ ((P f) a-(Q f) a) ((P f) a-(Q f) a)=_
  change (P f) a=f (lineObserved m S a t) at h2
  change (Q f) a=f (lineObserved m S a 0) at h3
  rw [h2,h3]
  simp [pow_two]
#print axioms lineEndpoint_closedEstimate
#print axioms lineEndpointNorm_sq_integral
end
end ASEP1D
