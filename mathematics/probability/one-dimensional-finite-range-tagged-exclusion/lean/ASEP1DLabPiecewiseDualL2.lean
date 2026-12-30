import ASEP1DLabMovingCrudeL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem labPieceActual_memLp2 (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (F:ℕ→LineCylinderSpace) (T:NNReal):
    MemLp (labPieceActual S (fun i=>(F i).1) τ n T) 2 (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let G:=fun i=>(F i).1
  have hGM(i:ℕ):Measurable (G i):=(F i).2.1
  have H:∀i,∃C:ℝ,∀η,|G i η|≤C:=fun i=>(F i).2.2.1
  choose C hC using H
  let B:=∑i∈Finset.range n,C i
  have hC0(i:ℕ):0≤C i:=(abs_nonneg _).trans (hC i default)
  have hB:0≤B:=Finset.sum_nonneg fun i _=>hC0 i
  have hB1:∀i∈Finset.range n,∀η,|G i η|≤B:=fun i hi η=>(hC i η).trans (Finset.single_le_sum (fun j _=>hC0 j) hi)
  let f:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:ℝ)=>labPieceStepState τ n G v (actualLabOccupation S a v.toNNReal)
  have hf:Measurable (Function.uncurry f):=by
    have Hm:Measurable (fun q:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(q.1,q.2.toNNReal)):=measurable_fst.prodMk ((show Measurable Real.toNNReal by fun_prop).comp measurable_snd)
    exact (labPieceStepState_measurable τ n G hGM).comp (measurable_snd.prodMk ((actualLabOccupation_jointMeasurable S).comp Hm))
  have he(a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):labPieceActual S G τ n T a=∫v in (0:ℝ)..(T:ℝ),f a v:=labPieceActual_stepIntegral S G hGM C hC τ hτ n T a
  change MemLp (labPieceActual S G τ n T) 2 μ
  rw [show labPieceActual S G τ n T = (fun a=>∫v in (0:ℝ)..(T:ℝ),f a v) from funext he]
  apply MemLp.of_bound (C:=B*(T:ℝ))
  · simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
    exact (StronglyMeasurable.integral_prod_right (ν:=volume.restrict (Ioc (0:ℝ) (T:ℝ))) hf.stronglyMeasurable).aestronglyMeasurable
  · exact Eventually.of_forall fun a=>by
      have HH:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(T:ℝ)) (C:=B) (f:=f a) (fun v hv=>by rw [Real.norm_eq_abs];exact labPieceStepState_bound τ hτ n G B hB hB1 _ _)
      simpa only [sub_zero,abs_of_nonneg (NNReal.coe_nonneg T)] using HH
#print axioms labPieceActual_memLp2
theorem labPieceDual_terminalL2 (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (F:ℕ→LineCylinderSpace) (C:ℕ→ℝ) (hC:∀i,0≤C i)
    (hDual:∀i (G:LineCylinderSpace),(inner ℝ (lineCylinderToLp ρ hρ hρ1 (F i)) (lineCylinderToLp ρ hρ hρ1 G))^2≤(C i)^2*labCylinderEnergy S p L ρ hρ hρ1 G)
    (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ):
    ρ*(∫a,(labPieceActual S (fun i=>(F i).1) τ n (τ n) a)^2∂pathLaw S ρ hρ hρ1 p hp)≤
      8*(∑i∈Finset.range n,((τ (i+1):ℝ)-(τ i:ℝ))*(C i)^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let E:=∑i∈Finset.range n,((τ (i+1):ℝ)-(τ i:ℝ))*(C i)^2
  let D:=∑i∈Finset.range n,((τ (i+1):ℝ)-(τ i:ℝ))
  have hτ0(i:ℕ):0≤(τ (i+1):ℝ)-(τ i:ℝ):=sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ i)))
  have hE:0≤E:=Finset.sum_nonneg fun i _=>mul_nonneg (hτ0 i) (sq_nonneg _)
  have hD:0≤D:=Finset.sum_nonneg fun i _=>hτ0 i
  have H(d:ℝ)(hd:0<d):ρ*(∫a,(labPieceActual S (fun i=>(F i).1) τ n (τ n) a)^2∂μ)≤2*((τ n:ℝ)^2*d^2)+2*(4*E+d*D):=by
    have ha:∀i,∃G:LineCylinderSpace,‖lineCylinderToLp ρ hρ hρ1 (F i+labGeneratorLinear S (lineSymRate p) (lineSymRate_nonneg p hp) L (by omega) hZ G)‖<d∧labCylinderEnergy S p L ρ hρ hρ1 G<4*(C i)^2+d:=fun i=>labSymmetricDual_approxCylinder ρ hρ hρ1 S hS hSym p hp hpos L hL hZ (F i) (C i) (hC i) (hDual i) d hd
    choose G hG using ha
    let P:=fun i=>labGeneratorLinear S (lineSymRate p) (lineSymRate_nonneg p hp) L (by omega) hZ (G i)
    let R:=fun i=>physicalCylinderRadius (G i)
    have hR(i:ℕ):0≤R i:=(physicalCylinderRadius_spec (G i)).1
    have hSup(i:ℕ):labPhysicalSupport (R i) (G i).1:=orderSupport_to_labSupport _ _ (physicalCylinderRadius_spec (G i)).2
    have hGM(i:ℕ):Measurable (G i).1:=(G i).2.1
    have hC':∀i,∃K:ℝ,∀η,|(G i).1 η|≤K:=fun i=>(G i).2.2.1
    choose K hK using hC'
    have hEq(i:ℕ):(P i).1=labEnvGenerator S (lineSymRate p) (R i) L (G i).1:=labGeneratorLinear_evalRadius S (lineSymRate p) (lineSymRate_nonneg p hp) L (R i) (by omega) (hR i) hZ (G i) (hSup i)
    have hEn:labPieceEnergy S ρ hρ hρ1 p R L (fun i=>(G i).1) τ n≤4*E+d*D:=by
      unfold labPieceEnergy E D
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      have H:=mul_le_mul_of_nonneg_left (hG i).2.le (hτ0 i)
      change ((τ (i+1):ℝ)-(τ i:ℝ))*labCylinderEnergy S p L ρ hρ hρ1 (G i)≤_ 
      linarith only [H]
    have hAdd(t:NNReal)(a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
        labPieceActual S (fun i=>(F i+P i).1) τ n t a=labPieceActual S (fun i=>(F i).1) τ n t a+labPieceActual S (fun i=>(P i).1) τ n t a:=by
      have hF0:∀i,∃A:ℝ,∀η,|(F i).1 η|≤A:=fun i=>(F i).2.2.1
      have hP0:∀i,∃A:ℝ,∀η,|(P i).1 η|≤A:=fun i=>(P i).2.2.1
      choose A hA using hF0;choose B hB using hP0
      exact labPieceActual_add S (fun i=>(F i).1) (fun i=>(P i).1) (fun i=>(F i).2.1) (fun i=>(P i).2.1) A B hA hB τ n t a

    have h1:ρ*(∫a,(labPieceActual S (fun i=>(P i).1) τ n (τ n) a)^2∂μ)≤4*E+d*D:=by
      simp_rw [hEq]
      exact (labPieceSymmetric_terminalL2 S hS hSym ρ hρ hρ1 p hp hpos R hR L hL hZ (fun i=>(G i).1) hSup hGM K hK τ hτ n).trans hEn
    have h2:=labPieceActual_terminalCrudeL2 S hS hSym ρ hρ hρ1 p hp hpos τ hτ n (fun i=>F i+P i) d hd.le (fun i hi=>(hG i).1.le) (τ n)
    let X:=labPieceActual S (fun i=>(F i).1) τ n (τ n)
    let Y:=labPieceActual S (fun i=>(P i).1) τ n (τ n)
    let Z:=labPieceActual S (fun i=>(F i+P i).1) τ n (τ n)
    have hX:=labPieceActual_memLp2 S ρ hρ hρ1 p hp τ hτ n F (τ n)
    have hY:=labPieceActual_memLp2 S ρ hρ hρ1 p hp τ hτ n P (τ n)
    have hZ':=labPieceActual_memLp2 S ρ hρ hρ1 p hp τ hτ n (fun i=>F i+P i) (τ n)
    have hx:Integrable (fun a=>X a^2) μ:=by simpa only [pow_two] using hX.integrable_mul hX
    have hy:Integrable (fun a=>Y a^2) μ:=by simpa only [pow_two] using hY.integrable_mul hY
    have hz:Integrable (fun a=>Z a^2) μ:=by simpa only [pow_two] using hZ'.integrable_mul hZ'
    have hBound:∀a,X a^2≤2*(Z a^2)+2*(Y a^2):=by
      intro a
      have he:Z a=X a+Y a:=hAdd (τ n) a
      rw [he]
      nlinarith [sq_nonneg (X a+2*Y a)]
    have hInt:=integral_mono hx ((hz.const_mul 2).add (hy.const_mul 2)) hBound
    change (∫a,X a^2∂μ)≤∫a,2*(Z a^2)+2*(Y a^2)∂μ at hInt
    rw [integral_add (hz.const_mul 2) (hy.const_mul 2),integral_const_mul,integral_const_mul] at hInt
    have hh:=mul_le_mul_of_nonneg_left hInt hρ.le
    change ρ*(∫a,Y a^2∂μ)≤4*E+d*D at h1
    change ρ*(∫a,Z a^2∂μ)≤(τ n:ℝ)^2*d^2 at h2
    linarith only [hh,h1,h2]
  have hc:Continuous (fun d:ℝ=>2*((τ n:ℝ)^2*d^2)+2*(4*E+d*D)):=by fun_prop
  have hLim:=hc.continuousAt (x:=(0:ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  change Tendsto (fun d:ℝ=>2*((τ n:ℝ)^2*d^2)+2*(4*E+d*D)) (𝓝[>] 0) (𝓝 (2*((τ n:ℝ)^2*0^2)+2*(4*E+0*D))) at hLim
  rw [show 2*((τ n:ℝ)^2*0^2)+2*(4*E+0*D)=8*E by ring] at hLim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim (by filter_upwards [self_mem_nhdsWithin] with d hd;exact H d hd)
#print axioms labPieceDual_terminalL2
end
end ASEP1D
