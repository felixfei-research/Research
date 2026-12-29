import ASEPActualPalmScaledGridModulusTransfer
import ASEPActualPalmSymmetricCylinderScaledGridModulus
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmTaggedResidualScaledModulus (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (hx:0<p 0+p 1) (hy:0<p 2+p 3) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0) (δ:ℝ) (hδ:0<δ):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let b:=actualPalmRealLp (actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv)
    let X:=actualPalmCloudEnvAdditive ρ hρ hρ1 b
    ∃C:ℝ,0≤C∧∀T:NNReal,0<T→∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      μ (actualPalmScaledGridModulusEvent X T m ε)≤
        ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/(ε/2)^4)+ENNReal.ofReal (128*δ^2/(ε/4)^2):=by
  intro μ b X
  obtain ⟨V,g,hg,hR,H⟩:=actualPalmTaggedResidualSymmetricPathApproximation ρ hρ hρ1 p hp hpos hx hy k hv δ hδ
  obtain ⟨C,hC,HC⟩:=actualPalmSymmetricCylinderScaledGridModulus ρ hρ hρ1 p hp hpos V g hg hR
  let Y:=actualPalmSymmetricCylinderAdditive ρ p V g
  refine ⟨C,hC,?_⟩
  intro T hT m hm ε hε
  have ht:0<(T:ℝ):=by exact_mod_cast hT
  apply (actualPalmScaledGridModulusTransfer μ X Y T m ε).trans
  apply add_le_add (HC T hT m hm (ε/2) (by positivity))
  apply (H T (ε/4*Real.sqrt (T:ℝ)) (by positivity)).trans_eq
  congr 1
  rw [mul_pow,Real.sq_sqrt ht.le]
  field_simp

#print axioms actualPalmTaggedResidualScaledModulus
end
end ASEPTwoPin
