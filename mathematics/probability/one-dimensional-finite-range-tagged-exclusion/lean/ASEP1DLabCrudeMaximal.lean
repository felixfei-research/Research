import ASEP1DLabSymmetricDualApprox
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def labCylinderIntegral (S:Finset ℤ) (F:LineCylinderSpace) (T:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∫v in (0:ℝ)..(T:ℝ),F.1 (actualLabOccupation S a v.toNNReal)
theorem labCylinderIntegral_add (S:Finset ℤ) (F G:LineCylinderSpace) (T:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    labCylinderIntegral S (F+G) T a=labCylinderIntegral S F T a+labCylinderIntegral S G T a:=by
  have hMap:Measurable (fun v:NNReal=>((a,v):PathTime S)):=measurable_const.prodMk measurable_id
  have hState:=(actualLabOccupation_jointMeasurable S).comp hMap
  change Measurable (fun v:NNReal=>actualLabOccupation S a v) at hState
  have hI(H:LineCylinderSpace):IntervalIntegrable (fun v:ℝ=>H.1 (actualLabOccupation S a v.toNNReal)) volume 0 (T:ℝ):=by
    obtain ⟨C,hC⟩:=H.2.2.1
    let g:=fun v:NNReal=>H.1 (actualLabOccupation S a v)
    have hg:Measurable g:=H.2.1.comp hState
    have H0:=boundedTime_intervalIntegrable g hg C (fun v=>hC (actualLabOccupation S a v)) 0 T
    simpa only [NNReal.coe_zero] using H0
  unfold labCylinderIntegral
  change (∫v in 0..(T:ℝ),F.1 (actualLabOccupation S a v.toNNReal)+G.1 (actualLabOccupation S a v.toNNReal))=_
  exact intervalIntegral.integral_add (hI F) (hI G)
theorem labCylinder_crudeMaximal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (F:LineCylinderSpace) (T:NNReal) (ε:ℝ) (hε:0<ε):
    ENNReal.ofReal ρ*(pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |labCylinderIntegral S F t a|}≤
      ENNReal.ofReal ((T:ℝ)^2*‖lineCylinderToLp ρ hρ hρ1 F‖^2/ε^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let A:=‖lineCylinderToLp ρ hρ hρ1 F‖^2
  obtain ⟨C,hC⟩:=F.2.2.1
  let Q:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))=>(T:ℝ)*(∫v in (0:ℝ)..(T:ℝ),F.1 (actualLabOccupation S a v.toNNReal)^2)
  have hQ:∀a,0≤Q a:=fun a=>mul_nonneg (NNReal.coe_nonneg T) (intervalIntegral.integral_nonneg (NNReal.coe_nonneg T) (fun _ _=>sq_nonneg _))
  have hQI:Integrable Q μ:=by
    have h:=particleLabTimeIntegral_integrable S ρ hρ hρ1 p hp 0 T (zero_le _) (fun η=>F.1 η^2) (F.2.1.pow_const 2) (C^2) (fun η=>by
      change |F.1 η^2|≤C^2
      rw [abs_of_nonneg (sq_nonneg _),←sq_abs (F.1 η)]
      exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hC η))).mpr (hC η))
    simp only [NNReal.coe_zero] at h
    exact h.const_mul _
  have H:=particleLab_movingSqBound S hS hSym ρ hρ hρ1 p hp hpos T (fun _ η=>F.1 η) (F.2.1.comp measurable_snd) C A (fun _=>hC) (fun _=>by rw [←lineCylinderLp_normSq])
  have hE:ρ*(∫a,Q a∂μ)≤(T:ℝ)^2*A:=by
    unfold Q
    rw [integral_const_mul,←mul_assoc,mul_comm ρ (T:ℝ),mul_assoc]
    calc
      _≤(T:ℝ)*((T:ℝ)*A):=mul_le_mul_of_nonneg_left H (NNReal.coe_nonneg T)
      _=_:=by ring
  have hInc:{a|∃t:NNReal,t≤T∧ε < |labCylinderIntegral S F t a|}⊆{a|ε^2≤Q a}:=by
    intro a ha
    obtain ⟨t,ht,h⟩:=ha
    let g:=fun v:ℝ=>F.1 (actualLabOccupation S a v.toNNReal)
    have hMap:Measurable (fun v:ℝ=>((a,v.toNNReal):PathTime S)):=measurable_const.prodMk (show Measurable Real.toNNReal by fun_prop)
    have hState:=(actualLabOccupation_jointMeasurable S).comp hMap
    change Measurable (fun v:ℝ=>actualLabOccupation S a v.toNNReal) at hState
    have hg:Measurable g:=F.2.1.comp hState
    have Hv:=bounded_movingIntegral_envelope T g hg C (fun v=>hC _) t ht
    change (labCylinderIntegral S F t a)^2≤Q a at Hv
    change ε^2≤Q a
    exact ((sq_le_sq₀ hε.le (abs_nonneg _)).mpr h.le).trans (by simpa only [sq_abs] using Hv)
  have H:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hQ) hQI (ε^2)
  have Hm:ρ*(μ.real {a|ε^2≤Q a})≤(T:ℝ)^2*A/ε^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    have H1:=mul_le_mul_of_nonneg_left H hρ.le
    have H2:=H1.trans hE
    nlinarith only [H2]
  apply (mul_le_mul_left' (measure_mono hInc) _).trans
  have HH:=ENNReal.ofReal_le_ofReal Hm
  rw [ENNReal.ofReal_mul hρ.le,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at HH
  exact HH
#print axioms labCylinderIntegral_add
#print axioms labCylinder_crudeMaximal
end
end ASEP1D
