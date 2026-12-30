import ASEP1DLineDynkinL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2000000
theorem lineJumpVector_smul (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (L:ℤ) (hZ:∀z∈S,|z|≤L) (c:ℝ) (F:LineCylinderSpace):
    lineJumpVector m ρ hρ hρ1 S hS p L hZ (c•F)=c•lineJumpVector m ρ hρ hρ1 S hS p L hZ F:=by
  apply lp.ext
  funext e
  rw [lp.coeFn_smul,Pi.smul_apply]
  change lineJumpCoord m ρ hρ hρ1 p (c•F) e.2 e.1=c•lineJumpCoord m ρ hρ hρ1 p F e.2 e.1
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (lineJumpRaw_memLp m ρ hρ hρ1 p (c•F) e.2 e.1),MemLp.coeFn_toLp (lineJumpRaw_memLp m ρ hρ hρ1 p F e.2 e.1),Lp.coeFn_smul c (lineJumpCoord m ρ hρ hρ1 p F e.2 e.1)] with η h1 h2 h3
  rw [h3]
  change (lineJumpCoord m ρ hρ hρ1 p (c•F) e.2 e.1) η=_ at h1
  change (lineJumpCoord m ρ hρ hρ1 p F e.2 e.1) η=_ at h2
  change (lineJumpCoord m ρ hρ hρ1 p (c•F) e.2 e.1) η=c*(lineJumpCoord m ρ hρ hρ1 p F e.2 e.1) η
  rw [h1,h2]
  cases m <;> simp only [lineJumpRaw,Bool.false_eq_true,if_false,if_true,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul] <;> ring
theorem lineDynkinIncrement_smul (m:Bool) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (c:ℝ) (F:LineCylinderSpace) (s t:NNReal)
    (ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    lineDynkinIncrement m S hS p hp L hL hZ (c•F) s t ω=c*lineDynkinIncrement m S hS p hp L hL hZ F s t ω:=by
  unfold lineDynkinIncrement
  rw [map_smul]
  simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul]
  ring
theorem lineDynkinL2_smul (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (c:ℝ) (F:LineCylinderSpace) (T:NNReal):
    lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ (c•F) T=c•lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T:=by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp (lineDynkinIncrement_memLp m S hS ρ hρ hρ1 p hp L hL hZ (c•F) 0 T),MemLp.coeFn_toLp (lineDynkinIncrement_memLp m S hS ρ hρ hρ1 p hp L hL hZ F 0 T),Lp.coeFn_smul c (lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T)] with ω h1 h2 h3
  rw [h3]
  change lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ (c•F) T ω=_ at h1
  change lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T ω=_ at h2
  rw [h1,Pi.smul_apply,h2]
  exact lineDynkinIncrement_smul m S hS p hp L hL hZ c F 0 T ω
def lineJumpLinear (m:Bool) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (L:ℤ) (hZ:∀z∈S,|z|≤L):
    LineCylinderSpace→ₗ[ℝ] LineJumpL2 ρ hρ hρ1 S where
  toFun:=lineJumpVector m ρ hρ hρ1 S hS p L hZ
  map_add' F G:=by
    rw [show F+G=F-(-G) by abel,lineJumpVector_sub,show -G=(-1:ℝ)•G by exact (neg_one_smul ℝ G).symm,lineJumpVector_smul]
    rw [neg_one_smul,sub_neg_eq_add]
  map_smul' c F:=lineJumpVector_smul m ρ hρ hρ1 S hS p L hZ c F
def lineDynkinLinear (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (T:NNReal):LineCylinderSpace→ₗ[ℝ] LinePathL2 S ρ hρ hρ1 p hp where
  toFun F:=lineDynkinL2 m S hS ρ hρ hρ1 p hp L hL hZ F T
  map_add' F G:=by
    rw [show F+G=F-(-G) by abel,lineDynkinL2_sub,show -G=(-1:ℝ)•G by exact (neg_one_smul ℝ G).symm,lineDynkinL2_smul]
    rw [neg_one_smul,sub_neg_eq_add]
  map_smul' c F:=lineDynkinL2_smul m S hS ρ hρ hρ1 p hp L hL hZ c F T
#print axioms lineJumpVector_smul
#print axioms lineDynkinIncrement_smul
#print axioms lineDynkinL2_smul
#print axioms lineJumpLinear
#print axioms lineDynkinLinear
end
end ASEP1D
