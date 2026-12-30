import ASEP1DWeakEndpointCylinderApprox
import ASEP1DRankDriftSymmetricApproxGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem lineWeakEndpoint_cylinderApprox_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hControl:RankControlAll S p δ)
    (F:ℕ→ℕ→LineCylinderSpace) (U V:ℕ→LineL2 ρ hρ hρ1) (J:ℕ→LineJumpL2 ρ hρ hρ1 S)
    (j:LineJumpL2 ρ hρ hρ1 S) (χ:NNReal→LinePathL2 S ρ hρ hρ1 p hp)
    (hF:∀n,Tendsto (fun k=>(lineCylinderToLp ρ hρ hρ1 (F n k),lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS p hp L hL hZ (F n k)))) atTop (𝓝 (U n,V n)))
    (hG:∀n,Tendsto (fun k=>lineJumpVector true ρ hρ hρ1 S hS p L hZ (F n k)) atTop (𝓝 (J n)))
    (hV:∀w,Tendsto (fun n=>inner ℝ w (V n)) atTop (𝓝 (inner ℝ w (-(lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L hL hZ))))))
    (hJ:∀w,Tendsto (fun n=>inner ℝ w (J n)) atTop (𝓝 (inner ℝ w j)))
    (hχ:∀T:NNReal,∀w,Tendsto (fun n=>inner ℝ w
      (lineObservedPullback true S hS ρ hρ hρ1 p hp hpos T (U n)-lineObservedPullback true S hS ρ hρ hρ1 p hp hpos 0 (U n))) atTop (𝓝 (inner ℝ w (χ T))))
    (ε:ℝ) (hε:0<ε):
    ∃A B:LineCylinderSpace,∀T:NNReal,0<T→
      ‖χ T-(lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ A T+
        lineCylinderIntegralL2 true S ρ hρ hρ1 p hp (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ B) T)‖
        ≤(1+3*Real.sqrt 2+2)*ε*Real.sqrt (T:ℝ):=by
  obtain ⟨A,hA⟩:=hilbertWeakRangeApprox (lineJumpLinear true ρ hρ hρ1 S hS p L hZ) F J j hG hJ ε hε
  obtain ⟨B,hB⟩:=rankDrift_symmetricApprox_general ρ hρ hρ1 S hS hsym p hp hpos L hL hZ δ hδ hControl ε hε
  refine ⟨A,B,?_⟩
  intro T hT
  let b:=rankDriftCylinderVector S hS p hp L hL hZ
  let c:=lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ B
  let P:=lineCylinderToLp ρ hρ hρ1
  obtain ⟨K,I,hKB,hK,hI,hE⟩:=lineWeakEndpoint_factorExact true S hS ρ hρ hρ1 p hp hpos L hL hZ T F U V J (-(P b)) j (χ T) hF hG hV hJ (hχ T)
  have hL1:1≤L:=by
    obtain ⟨z,hz,hpZ⟩:∃z∈S,0<p z:=by by_contra! H;exact (not_le_of_gt hpos) (Finset.sum_nonpos H)
    have hz0:z≠0:=fun h=>hS (h ▸ hz)
    have H:=hZ z hz
    have H1:0 < |z| :=abs_pos.mpr hz0
    omega
  have hR:=lineMarkedDual_diffusiveNorm ρ hρ hρ1 S hS p hp L hL1 hZ hpos (b+c) ε hε.le hB T hT
  change ‖lineCylinderIntegralL2 true S ρ hρ hρ1 p hp (b+c) T‖≤_ at hR
  rw [←hI (b+c),map_add] at hR
  rw [hE,←hK A,←hI c,map_neg]
  change ‖K j + -I (P b)-(K (lineJumpVector true ρ hρ hρ1 S hS p L hZ A)+I (P c))‖≤_
  rw [show K j + -I (P b)-(K (lineJumpVector true ρ hρ hρ1 S hS p L hZ A)+I (P c))=
    K (j-lineJumpVector true ρ hρ hρ1 S hS p L hZ A)-(I (P b)+I (P c)) by rw [map_sub];abel]
  have hR':‖I (P b)+I (P c)‖≤(3*Real.sqrt 2+2)*ε*Real.sqrt (T:ℝ):=by
    change ‖I (P b+P c)‖≤_ at hR
    rw [map_add] at hR
    have E1:Real.sqrt (2*ε^2)=Real.sqrt 2*ε:=by rw [Real.sqrt_mul (by norm_num:0≤(2:ℝ)),Real.sqrt_sq_eq_abs,abs_of_pos hε]
    have E2:Real.sqrt (4*ε^2)=2*ε:=by rw [Real.sqrt_mul (by norm_num:0≤(4:ℝ)),Real.sqrt_sq_eq_abs,abs_of_pos hε,show Real.sqrt 4=2 by norm_num]
    rw [E1,E2] at hR
    convert hR using 1 <;> ring
  have hA':‖j-lineJumpVector true ρ hρ hρ1 S hS p L hZ A‖≤ε:=hA.le
  calc
    _≤‖K (j-lineJumpVector true ρ hρ hρ1 S hS p L hZ A)‖+‖I (P b)+I (P c)‖:=norm_sub_le _ _
    _≤Real.sqrt (T:ℝ)*ε+(3*Real.sqrt 2+2)*ε*Real.sqrt (T:ℝ):=add_le_add ((hKB _).trans (mul_le_mul_of_nonneg_left hA' (Real.sqrt_nonneg _))) hR'
    _=_:=by ring
#print axioms lineWeakEndpoint_cylinderApprox_general
end
end ASEP1D
