import ASEPFiniteRangeMarkedCylinderMartingaleSub
import ASEPFiniteRangeMarkedWeightedCompletedCorrectedBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeMarkedCylinderMartingaleL2UnionSub (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0) (T:NNReal):
    asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V∪W) (fun B=>g B-h B) T=
      asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos V g T-
      asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos W h T:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have he:asepFiniteRangeMarkedEnvMartingale D ρ p (V∪W) (fun B=>g B-h B) T=ᵐ[μ]
      asepFiniteRangeMarkedEnvMartingale D ρ p V g T-asepFiniteRangeMarkedEnvMartingale D ρ p W h T:=by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleUnionSubAE D ρ hρ hρ1 p hp hpos V W g h hg hh] with a ha
    exact ha T
  unfold asepFiniteRangeMarkedCylinderMartingaleL2Vector
  rw [←MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ he

theorem asepFiniteRangeMarkedEnvMartingaleLimitSub (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V W:ℕ→Finset Site) (g h:ℕ→Finset Site→ℂ)
    (hg:∀n B,¬B⊆V n→g n B=0) (hh:∀n B,¬B⊆W n→h n B=0)
    (M N W0:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    ∀T:NNReal,
    ∀hM:MemLp (M T) 2 μ,∀hN:MemLp (N T) 2 μ,∀hD:MemLp (W0 T) 2 μ,
    Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 (hM.toLp _))→
    Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (W n) (h n) T) atTop (𝓝 (hN.toLp _))→
    Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n∪W n) (fun B=>g n B-h n B) T) atTop (𝓝 (hD.toLp _))→
    W0 T=ᵐ[μ]fun a=>M T a-N T a:=by
  intro μ T hM hN hD HM HN HD
  have H: Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n∪W n) (fun B=>g n B-h n B) T) atTop
    (𝓝 (hM.toLp _-hN.toLp _)):=by
    apply (HM.sub HN).congr'
    filter_upwards [] with n
    exact (asepFiniteRangeMarkedCylinderMartingaleL2UnionSub D ρ hρ hρ1 p hp hpos (V n) (W n) (g n) (h n) (hg n) (hh n) T).symm
  have he:=tendsto_nhds_unique HD H
  rw [←MemLp.toLp_sub] at he
  filter_upwards [hD.coeFn_toLp,(hM.sub hN).coeFn_toLp] with a ha hb
  have he':(hD.toLp (W0 T)) a=((hM.sub hN).toLp (M T-N T)) a:=congrArg (fun x:Lp ℝ 2 μ=>x a) he
  rw [ha,hb] at he'
  exact he'

#print axioms asepFiniteRangeMarkedCylinderMartingaleL2UnionSub
#print axioms asepFiniteRangeMarkedEnvMartingaleLimitSub
end
end ASEPTwoPin
