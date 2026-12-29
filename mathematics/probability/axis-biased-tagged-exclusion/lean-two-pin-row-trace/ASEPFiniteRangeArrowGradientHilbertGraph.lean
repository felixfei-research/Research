import ASEPFiniteRangeArrowGradientGraphBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

abbrev ASEPFiniteRangeArrowL2 (D:Finset Site):=lp (fun _ : ASEPFiniteRangeArrowIndex D=>ℂ) 2

def asepFiniteRangeArrowGradientGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):ASEPFiniteRangeArrowL2 D:=
  ⟨asepFiniteRangeArrowGradientCoeff ρ D p a.1,memℓp_gen (by
    have h:=asepFiniteRangeArrowGradientClosedGraphMassUpper ρ hρ hρ1 D hD p hp hpos a ha
    have hfin:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfin)⟩

theorem asepFiniteRangeArrowGradientGraphMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ENNReal.ofReal (‖asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a ha‖^2)=
      ∑'e:ASEPFiniteRangeArrowIndex D,ENNReal.ofReal (‖asepFiniteRangeArrowGradientCoeff ρ D p a.1 e‖^2):=by
  let G:=asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a ha
  have hG:Summable fun e:ASEPFiniteRangeArrowIndex D=>‖G e‖^2:=by simpa using (lp.memℓp G).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  rw [show ‖G‖^2=∑'e:ASEPFiniteRangeArrowIndex D,‖G e‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) G,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hG]
  rfl

theorem asepFiniteRangeArrowGradientGraphSub (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (hb:b∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos (a-b) (Submodule.sub_mem _ ha hb)=
      asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a ha-asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos b hb:=by
  apply lp.ext
  funext e
  rw [lp.coeFn_sub,Pi.sub_apply]
  change asepFiniteRangeArrowGradientCoeff ρ D p (a.1-b.1:GlobalCloudL2) e=_
  rw [lp.coeFn_sub]
  exact asepFiniteRangeArrowGradientCoeffSub ρ D p a.1 b.1 e

theorem asepFiniteRangeArrowGradientGraphEnergyUpper (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ‖asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a ha‖^2≤2*actualPalmGraphEnergy a:=by
  apply (ENNReal.ofReal_le_ofReal_iff (by have h:=neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos a ha);positivity)).mp
  rw [asepFiniteRangeArrowGradientGraphMass]
  exact asepFiniteRangeArrowGradientClosedGraphMassUpper ρ hρ hρ1 D hD p hp hpos a ha

theorem asepFiniteRangeArrowGradientGraphNormDifference (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (hb:b∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ‖asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos a ha-asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos b hb‖^2
      ≤2*‖a-b‖^2:=by
  rw [←asepFiniteRangeArrowGradientGraphSub ρ hρ hρ1 D hD p hp hpos a b ha hb]
  exact (asepFiniteRangeArrowGradientGraphEnergyUpper ρ hρ hρ1 D hD p hp hpos (a-b) (Submodule.sub_mem _ ha hb)).trans
    (mul_le_mul_of_nonneg_left (actualPalmGraphEnergyNormUpper _) (by norm_num))

#print axioms asepFiniteRangeArrowGradientGraphMass
#print axioms asepFiniteRangeArrowGradientGraphSub
#print axioms asepFiniteRangeArrowGradientGraphEnergyUpper
#print axioms asepFiniteRangeArrowGradientGraphNormDifference
end
end ASEPTwoPin
