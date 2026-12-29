import ASEPActualPalmScaledGridModulusTransfer
import ASEPActualPalmMarkedCylinderScaledGridModulus
import ASEPActualPalmTaggedProxyMartingalePathApproximation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmTaggedProxyMartingaleScaledModulus (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0) (δ:ℝ) (hδ:0<δ):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let Q:=actualPalmTaggedCorrectorGridPair ρ hρ hρ1 p hp hpos k
    let X:=fun n=>actualPalmCloudGraphM ρ hρ hρ1 p hp hpos (Q n)
      (actualPalmTaggedCorrectorGridPairClosed ρ hρ hρ1 p hp hpos k n)
    ∃C:ℝ,0≤C∧∀ᶠn:ℕ in atTop,∀T:NNReal,0<T→∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      μ (actualPalmScaledGridModulusEvent (X n) T m ε)≤
        ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/(ε/2)^4)+ENNReal.ofReal (δ/(ε/4)^2):=by
  intro μ Q X
  obtain ⟨V,g,hg,hR,H⟩:=actualPalmTaggedProxyMartingalePathApproximation ρ hρ hρ1 p hp hpos k hv δ hδ
  obtain ⟨C,hC,HC⟩:=actualPalmMarkedCylinderScaledGridModulus ρ hρ hρ1 p hp hpos V g hg hR
  let Y:=actualPalmMarkedEnvMartingale ρ p V g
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

#print axioms actualPalmTaggedProxyMartingaleScaledModulus
end
end ASEPTwoPin
