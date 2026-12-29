import ASEPActualPalmArrowGradientGraphBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1000000

abbrev ActualPalmArrowL2:=lp (fun _ : ActualPalmArrowIndex=>ℂ) 2

def actualPalmArrowGradientGraph (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):ActualPalmArrowL2:=
  ⟨actualPalmArrowGradientCoeff ρ p a.1,memℓp_gen (by
    have h:=actualPalmArrowGradientClosedGraphMassUpper ρ hρ hρ1 p hp hpos a ha
    have hfin:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hfin)⟩

theorem actualPalmArrowGradientGraphMass (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ENNReal.ofReal (‖actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha‖^2)=
      ∑'e:ActualPalmArrowIndex,ENNReal.ofReal (‖actualPalmArrowGradientCoeff ρ p a.1 e‖^2):=by
  let G:=actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha
  have hG:Summable fun e:ActualPalmArrowIndex=>‖G e‖^2:=by simpa using (lp.memℓp G).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  rw [show ‖G‖^2=∑'e:ActualPalmArrowIndex,‖G e‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ℝ≥0∞).toReal) G,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hG]
  rfl

theorem actualPalmArrowGradientGraphSub (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hb:b∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (a-b) (Submodule.sub_mem _ ha hb)=
      actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha-actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos b hb:=by
  apply lp.ext
  funext e
  rw [lp.coeFn_sub,Pi.sub_apply]
  change actualPalmArrowGradientCoeff ρ p (a.1-b.1:GlobalCloudL2) e=_
  rw [lp.coeFn_sub]
  exact actualPalmArrowGradientCoeffSub ρ p a.1 b.1 e

theorem actualPalmArrowGradientGraphEnergyUpper (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ‖actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha‖^2≤2*actualPalmGraphEnergy a:=by
  apply (ENNReal.ofReal_le_ofReal_iff (by have h:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos a ha;positivity)).mp
  rw [actualPalmArrowGradientGraphMass]
  exact actualPalmArrowGradientClosedGraphMassUpper ρ hρ hρ1 p hp hpos a ha

theorem actualPalmArrowGradientGraphNormDifference (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (a b:GlobalCloudL2×GlobalCloudL2)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (hb:b∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ‖actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos a ha-actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos b hb‖^2
      ≤2*‖a-b‖^2:=by
  rw [←actualPalmArrowGradientGraphSub ρ hρ hρ1 p hp hpos a b ha hb]
  exact (actualPalmArrowGradientGraphEnergyUpper ρ hρ hρ1 p hp hpos (a-b) (Submodule.sub_mem _ ha hb)).trans
    (mul_le_mul_of_nonneg_left (actualPalmGraphEnergyNormUpper _) (by norm_num))

#print axioms actualPalmArrowGradientGraphMass
#print axioms actualPalmArrowGradientGraphSub
#print axioms actualPalmArrowGradientGraphEnergyUpper
#print axioms actualPalmArrowGradientGraphNormDifference
end
end ASEPTwoPin
