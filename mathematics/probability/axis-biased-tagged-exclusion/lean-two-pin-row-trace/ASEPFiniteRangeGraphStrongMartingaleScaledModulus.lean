import ASEPActualPalmScaledGridModulusTransfer
import ASEPFiniteRangeMarkedCylinderScaledGridModulus
import ASEPFiniteRangeGraphStrongMartingalePathApproximation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeGraphStrongMartingaleScaledModulus (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (Q:ℕ→GlobalCloudL2×GlobalCloudL2) (hQ:∀n,Q n∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (u:ASEPFiniteRangeArrowL2 D) (b:GlobalCloudL2)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p hp hpos (Q n) (hQ n)) atTop (𝓝 u))
    (hL:Tendsto (fun n=>(Q n).2) atTop (𝓝 b)) (δ:ℝ) (hδ:0<δ):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let X:=fun n=>asepFiniteRangeCloudGraphM D hD ρ hρ hρ1 p hp hpos (Q n)
      (hQ n)
    ∃C:ℝ,0≤C∧∀ᶠn:ℕ in atTop,∀T:NNReal,0<T→∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      μ (actualPalmScaledGridModulusEvent (X n) T m ε)≤
        ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/(ε/2)^4)+ENNReal.ofReal (δ/(ε/4)^2):=by
  intro μ X
  obtain ⟨V,g,hg,hR,H⟩:=asepFiniteRangeGraphStrongMartingalePathApproximation D hD ρ hρ hρ1 p hp hpos Q hQ u b hU hL δ hδ
  obtain ⟨C,hC,HC⟩:=asepFiniteRangeMarkedCylinderScaledGridModulus D hD ρ hρ hρ1 p hp hpos V g hg hR
  let Y:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n Hn
  intro T hT m hm ε hε
  have ht:0<(T:ℝ):=by exact_mod_cast hT
  apply (actualPalmScaledGridModulusTransfer μ (X n) Y T m ε).trans
  apply add_le_add (HC T hT m hm (ε/2) (by positivity))
  apply (Hn T (ε/4*Real.sqrt (T:ℝ)) (by positivity)).trans_eq
  congr 1
  rw [mul_pow,Real.sq_sqrt ht.le]
  field_simp

#print axioms asepFiniteRangeGraphStrongMartingaleScaledModulus
end
end ASEPTwoPin
