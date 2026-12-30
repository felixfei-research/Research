import ASEP1DLineStationaryL1Distance
import ASEP1DMarkedCylinderIntegralAdapted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem rankCorrectedLimitIntegral_distance (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1)
    (Q:Lp ℝ 1 (palmMeasure ρ hρ hρ1)) (T:NNReal):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let G:=rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF
    let A:=rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp R L hR hL hZ F hF
    let W:=lineL1TimeIntegral true S (fun η=>|G.1 η-Q η|) T
    Integrable W μ∧(∫a,W a∂μ)=(T:ℝ)*‖A-Q‖∧
    ∀ᵐa∂μ,∀t≤T,|markedLineCylinderAdaptedIntegral S G t a-lineL1TimeIntegral true S Q t a|≤W a:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let G:=rankCorrectedLineCylinder S hS p hp R L hR hL hZ F hF
  let A:=rankCorrectedCoefficientL1 S hS ρ hρ hρ1 p hp R L hR hL hZ F hF
  let W:=lineL1TimeIntegral true S (fun η=>|G.1 η-Q η|) T
  have hG:Measurable (G.1:(ℤ→Bool)→ℝ):=G.2.1
  have hQ:Measurable (Q: (ℤ→Bool)→ℝ):=(Lp.stronglyMeasurable Q).measurable
  have hGI:Integrable G.1 (palmMeasure ρ hρ hρ1):=boundedMeasurable_integrable ρ hρ hρ1 _ hG G.2.2.1.choose G.2.2.1.choose_spec
  have hQI:Integrable Q (palmMeasure ρ hρ hρ1):=memLp_one_iff_integrable.mp (Lp.memLp Q)
  have hDiff:Measurable (fun η=>|G.1 η-Q η|):=by
    simp_rw [←Real.norm_eq_abs];exact (hG.sub hQ).norm
  have hDI:Integrable (fun η=>|G.1 η-Q η|) (palmMeasure ρ hρ hρ1):=(hGI.sub hQI).abs
  have H:=lineStationaryL1_integral_mean true S hS ρ hρ hρ1 p hp hpos (fun η=>|G.1 η-Q η|) hDiff hDI 0 T (zero_le _)
  have hN:‖A-Q‖=∫η,|G.1 η-Q η|∂palmMeasure ρ hρ hρ1:=by
    have hA:∀ᵐη∂palmMeasure ρ hρ hρ1,A η=G.1 η:=by unfold A rankCorrectedCoefficientL1 G rankCorrectedLineCylinder;exact MemLp.coeFn_toLp _
    have H:=actualPalmRealLpOneIntegral (palmMeasure ρ hρ hρ1) (fun η=>(A-Q) η) (Lp.memLp (A-Q))
    rw [Lp.toLp_coeFn (A-Q) (Lp.memLp (A-Q))] at H
    rw [H]
    apply integral_congr_ae
    filter_upwards [hA,Lp.coeFn_sub A Q] with η ha hb
    rw [hb,Pi.sub_apply,ha]
  refine ⟨H.1,?_,?_⟩
  · change (∫a,W a∂μ)=(T:ℝ)*‖A-Q‖
    have H2:=H.2
    change (∫a,W a∂μ)=((T:ℝ)-(0:NNReal))*(∫η,|G.1 η-Q η|∂palmMeasure ρ hρ hρ1) at H2
    rw [NNReal.coe_zero,sub_zero,←hN] at H2
    exact H2
  · filter_upwards [markedLineCylinderAdaptedIntegral_exactAllAE S ρ hρ hρ1 p hp G,
      lineL1TimeIntegral_supDifferenceAE true S hS ρ hρ hρ1 p hp hpos G.1 Q hG hQ hGI hQI] with a ha hb
    intro t ht
    rw [ha t]
    exact hb T t ht
#print axioms rankCorrectedLimitIntegral_distance
end
end ASEP1D
