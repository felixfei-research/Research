import ASEPActualPalmMarkedCylinderMartingaleSub
import ASEPActualPalmMarkedWeightedCompletedCorrectedBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmMarkedCylinderMartingaleL2UnionSub (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0) (T:NNReal):
    actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V∪W) (fun B=>g B-h B) T=
      actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos V g T-
      actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos W h T:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  have he:actualPalmMarkedEnvMartingale ρ p (V∪W) (fun B=>g B-h B) T=ᵐ[μ]
      actualPalmMarkedEnvMartingale ρ p V g T-actualPalmMarkedEnvMartingale ρ p W h T:=by
    filter_upwards [actualPalmMarkedEnvMartingaleUnionSubAE ρ hρ hρ1 p hp hpos V W g h hg hh] with a ha
    exact ha T
  unfold actualPalmMarkedCylinderMartingaleL2Vector
  rw [←MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ he

theorem actualPalmMarkedEnvMartingaleLimitSub (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V W:ℕ→Finset Site) (g h:ℕ→Finset Site→ℂ)
    (hg:∀n B,¬B⊆V n→g n B=0) (hh:∀n B,¬B⊆W n→h n B=0)
    (M N D:NNReal→ActualPalmMarkedRealTimePath→ℝ):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    ∀T:NNReal,
    ∀hM:MemLp (M T) 2 μ,∀hN:MemLp (N T) 2 μ,∀hD:MemLp (D T) 2 μ,
    Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 (hM.toLp _))→
    Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (W n) (h n) T) atTop (𝓝 (hN.toLp _))→
    Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n∪W n) (fun B=>g n B-h n B) T) atTop (𝓝 (hD.toLp _))→
    D T=ᵐ[μ]fun a=>M T a-N T a:=by
  intro μ T hM hN hD HM HN HD
  have H: Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n∪W n) (fun B=>g n B-h n B) T) atTop
    (𝓝 (hM.toLp _-hN.toLp _)):=by
    apply (HM.sub HN).congr'
    filter_upwards [] with n
    exact (actualPalmMarkedCylinderMartingaleL2UnionSub ρ hρ hρ1 p hp hpos (V n) (W n) (g n) (h n) (hg n) (hh n) T).symm
  have he:=tendsto_nhds_unique HD H
  rw [←MemLp.toLp_sub] at he
  filter_upwards [hD.coeFn_toLp,(hM.sub hN).coeFn_toLp] with a ha hb
  have he':(hD.toLp (D T)) a=((hM.sub hN).toLp (M T-N T)) a:=congrArg (fun x:Lp ℝ 2 μ=>x a) he
  rw [ha,hb] at he'
  exact he'

#print axioms actualPalmMarkedCylinderMartingaleL2UnionSub
#print axioms actualPalmMarkedEnvMartingaleLimitSub
end
end ASEPTwoPin
