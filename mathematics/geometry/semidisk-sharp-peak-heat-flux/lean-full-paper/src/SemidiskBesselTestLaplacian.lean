import SemidiskBesselRadialTest
noncomputable section
open Set Filter MeasureTheory Metric SemidiskModel
open scoped NNReal ENNReal Topology ContDiff
namespace SemidiskPhysical

theorem besselTestProfile_deriv (k:ℝ) {η:ℝ→ℝ} (hη:ContDiff ℝ ∞ η) {r:ℝ} (hr:r≠0) :
    HasDerivAt (besselTestProfile k η) (profileD k r*η r+profile k r*deriv η r) r :=
  (profile_deriv k hr).mul ((hη.differentiable (by simp) _).hasDerivAt)

theorem besselTestProfile_second (k:ℝ) {η:ℝ→ℝ} (hη:ContDiff ℝ ∞ η) {r:ℝ} (hr:r≠0) :
    HasDerivAt (deriv (besselTestProfile k η))
      (profileDD k r*η r+2*profileD k r*deriv η r+profile k r*deriv (deriv η) r) r := by
  have hD:=((profileD_deriv k hr).mul ((hη.differentiable (by simp) _).hasDerivAt)).add
    ((profile_deriv k hr).mul (((contDiff_infty_iff_deriv.mp hη).2.differentiable (by simp) _).hasDerivAt))
  have hE:(deriv (besselTestProfile k η))=ᶠ[𝓝 r](fun t=>profileD k t*η t+profile k t*deriv η t):=by
    filter_upwards [isOpen_ne.mem_nhds hr] with t ht
    exact (besselTestProfile_deriv k hη ht).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hE
  convert hD using 1
  ring

theorem besselRadialTest_lap (k:ℝ) {η:ℝ→ℝ} (hη:ContDiff ℝ ∞ η) {R:ℝ}
    (hs:tsupport η⊆Ioo 0 R) {x y:ℝ} (hr:0<radius (x,y)) :
    let r:=radius (x,y)
    planarLaplacian (besselRadialTest k η) (x,y)+k^2*besselRadialTest k η (x,y)=
      (y/r)*(scaledJ k r*deriv (deriv η) r+(2*scaledJ₁ k r+scaledJ k r/r)*deriv η r) := by
  let r:=radius (x,y)
  have hr0:r≠0:=hr.ne'
  have h0:∀ᶠ t in 𝓝 (0:ℝ),η t=0:=notMem_tsupport_iff_eventuallyEq.mp (fun H=>(lt_irrefl 0) (hs H).1)
  have hF:=besselTestProfile_smooth k hη h0
  have hS:=besselRadialTest_smooth k hη hs
  change planarLaplacian (radialY (besselTestProfile k η)) (x,y)+k^2*besselRadialTest k η (x,y)=_
  rw [radialY_lap hF hS hr]
  change y*(deriv (deriv (besselTestProfile k η)) r+3/r*deriv (besselTestProfile k η) r)+
    k^2*(y*(profile k r*η r))= (y/r)*(scaledJ k r*deriv (deriv η) r+(2*scaledJ₁ k r+scaledJ k r/r)*deriv η r)
  rw [(besselTestProfile_second k hη hr0).deriv,(besselTestProfile_deriv k hη hr0).deriv]
  calc
    _=y*η r*(profileDD k r+3/r*profileD k r+k^2*profile k r)+
      y*(profile k r*deriv (deriv η) r+(2*profileD k r+3/r*profile k r)*deriv η r):=by ring
    _=_:=by
      rw [profile_ode k hr0,mul_zero,zero_add]
      unfold profileD profile scaledJ scaledJ₁
      field_simp [hr0]
      <;> ring

#print axioms besselTestProfile_deriv
#print axioms besselTestProfile_second
#print axioms besselRadialTest_lap
end SemidiskPhysical
