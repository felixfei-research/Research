import ASEPActualPalmMarkedCompletedEnvMaximalDistance
import ASEPActualPalmMarkedCylinderScaledGridModulus
import ASEPActualPalmScaledGridModulusTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmMarkedCompletedEnvScaledModulus (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (M:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hM:actualPalmMarkedNaturalMartingaleProperty (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) M)
    (hL:∀t,∃hG:MemLp (M t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))
    (hRc:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))
    (δ:ℝ) (hδ:0<δ):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    ∃C:ℝ,0≤C∧∀T:NNReal,0<T→∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      μ (actualPalmScaledGridModulusEvent M T m ε)≤
        ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/(ε/2)^4)+ENNReal.ofReal (δ^2/(ε/4)^2):=by
  intro μ
  let G:=fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))
  have H:∀ᶠn:ℕ in atTop,‖G n-u‖<δ:=by simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp hU δ hδ)
  obtain ⟨n,hn⟩:=H.exists
  obtain ⟨C,hC,HC⟩:=actualPalmMarkedCylinderScaledGridModulus ρ hρ hρ1 p hp hpos (V n) (g n) (hg n) (hR n)
  let Y:=actualPalmMarkedEnvMartingale ρ p (V n) (g n)
  refine ⟨C,hC,?_⟩
  intro T hT m hm ε hε
  have ht:0<(T:ℝ):=by exact_mod_cast hT
  apply (actualPalmScaledGridModulusTransfer μ M Y T m ε).trans
  apply add_le_add (HC T hT m hm (ε/2) (by positivity))
  have hB:=actualPalmMarkedCompletedEnvMaximalDistance ρ hρ hρ1 p hp hpos V g hg hR u hU M hM hL hRc n T
    (ε/4*Real.sqrt (T:ℝ)) (by positivity)
  have hE:actualPalmScaledPathDifferenceEvent M Y T (ε/4)={a|∃s:NNReal,s≤T∧ε/4*Real.sqrt (T:ℝ)< |Y s a-M s a|}:=by
    unfold actualPalmScaledPathDifferenceEvent
    ext a
    simp only [Set.mem_setOf_eq,abs_sub_comm]
  rw [hE]
  apply hB.trans
  apply ENNReal.ofReal_le_ofReal
  change (T:ℝ)*‖G n-u‖^2/(ε/4*Real.sqrt (T:ℝ))^2≤δ^2/(ε/4)^2
  calc
    _≤(T:ℝ)*δ^2/(ε/4*Real.sqrt (T:ℝ))^2:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hδ.le).mpr hn.le) ht.le) (sq_nonneg _)
    _=_:=by rw [mul_pow,Real.sq_sqrt ht.le];field_simp

#print axioms actualPalmMarkedCompletedEnvScaledModulus
end
end ASEPTwoPin
