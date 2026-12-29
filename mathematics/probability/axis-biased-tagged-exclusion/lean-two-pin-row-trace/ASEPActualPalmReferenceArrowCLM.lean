import ASEPActualPalmPlateauCompletedGraph
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPalmArrowGradientCLM (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i):
    (actualPalmCylinderGraph ρ p).topologicalClosure→L[ℂ] ActualPalmArrowL2:=
  (actualPalmArrowGradientLinear ρ hρ hρ1 p hp hpos).mkContinuous (Real.sqrt 2) (by
    intro a
    have h:=actualPalmArrowGradientGraphEnergyUpper ρ hρ hρ1 p hp hpos a.1 a.2
    have h':actualPalmGraphEnergy a.1≤‖a‖^2:=actualPalmGraphEnergyNormUpper _
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
    exact h.trans (mul_le_mul_of_nonneg_left h' (by norm_num)))

def actualPalmArrowGradientToCompletion (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i):
    (actualPalmCylinderGraph ρ p).topologicalClosure→L[ℂ] actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos:=
  (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos).codRestrict _ (fun a=>actualPalmTrueEnergyHilbertMem ρ hρ hρ1 p hp hpos a.1 a.2)

def actualGlobalReferenceArrowCLM (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3):
    (actualPalmCylinderGraph ρ p).topologicalClosure→L[ℂ] ActualGlobalReferenceArrowL2:=
  (actualGlobalReferenceArrowLinear ρ hρ hρ1 p hp hpos hx hy).mkContinuous
    (Real.sqrt (500/min ((p 0+p 1)/8) ((p 2+p 3)/8))) (by
    intro a
    let r:=min ((p 0+p 1)/8) ((p 2+p 3)/8)
    have hr:0<r:=lt_min (div_pos hx (by norm_num)) (div_pos hy (by norm_num))
    have h:= (actualPalmClosedGraphReferenceEnergyReal ρ hρ hρ1 p hp hpos hx hy a.1 a.2).2
    change r*(∑'n,complexExchangeEnergy n (actualCloudDegreeRestriction a.1.1 n)).toReal≤500*actualPalmGraphEnergy a.1 at h
    have h':actualPalmGraphEnergy a.1≤‖a‖^2:=actualPalmGraphEnergyNormUpper _
    have he:=actualGlobalReferenceArrowGraphNormSq ρ hρ hρ1 p hp hpos hx hy a.1 a.2
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖actualGlobalReferenceArrowGraph ρ hρ hρ1 p hp hpos hx hy a.1 a.2‖^2≤(Real.sqrt (500/r)*‖a‖)^2
    rw [he,mul_pow,Real.sq_sqrt (by positivity:0≤500/r),div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith)

theorem actualGlobalReferenceArrowSamePositiveDegrees (g h:GlobalCloudL2)
    (he:∀B:Finset Site,B.Nonempty→g B=h B):
    actualGlobalReferenceArrowCoeff g=actualGlobalReferenceArrowCoeff h:=by
  funext e
  unfold actualGlobalReferenceArrowCoeff
  split_ifs with hE
  · by_cases hB:e.2.2.Nonempty
    · have hs:(swapSet e.2.1.1 e.2.1.2 e.2.2).Nonempty:=Finset.card_pos.mp (by rw [swapSet_card];exact Finset.card_pos.mpr hB)
      rw [he _ hB,he _ hs]
    · have hb:e.2.2=∅:=Finset.not_nonempty_iff_eq_empty.mp hB
      simp [hb,swapSet]
  · rfl

#print axioms actualPalmArrowGradientCLM
#print axioms actualPalmArrowGradientToCompletion
#print axioms actualGlobalReferenceArrowCLM
#print axioms actualGlobalReferenceArrowSamePositiveDegrees
end
end ASEPTwoPin
