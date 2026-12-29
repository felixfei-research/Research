import ASEPFiniteRangeActualSectorFormFactor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeArrowGradientGraphCLM (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i):
    (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure→L[ℂ] ASEPFiniteRangeArrowL2 D:=
  (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos).mkContinuous 2 (fun a=>by
    have h:=asepFiniteRangeArrowGradientGraphEnergyUpper ρ hρ hρ1 D hD p hp hpos a.1 a.2
    have h':‖asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos a‖^2≤2*‖a‖^2:=
      h.trans (mul_le_mul_of_nonneg_left (actualPalmGraphEnergyNormUpper a.1) (by norm_num))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
    nlinarith only [h',sq_nonneg ‖a‖])

theorem asepFiniteRangeActualEnergyDualGraphExtension (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (b:ASEPFiniteRangeArrowL2 D)
    (hdual:∀g:asepFiniteRangeCommonCylinderCore,inner ℂ f g.1=
      inner ℂ b (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g))
    (a:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    inner ℂ f a.1.1=inner ℂ b (asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos a):=by
  let V:=asepFiniteRangeCylinderGraph ρ D p
  let G:=asepFiniteRangeArrowGradientGraphCLM ρ hρ hρ1 D hD p hp hpos
  have hcl:a.1∈closure (V:Set _):=a.2
  have hApprox:∀n:ℕ,∃q∈V,dist a.1 q<((n:ℝ)+1)⁻¹:=fun n=>Metric.mem_closure_iff.mp hcl _ (inv_pos.mpr (by positivity))
  choose q hq hdist using hApprox
  have hinv:Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hqT:Tendsto q atTop (𝓝 a.1):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h:=hinv (Iio_mem_nhds hε)
    filter_upwards [h] with n hn
    exact (dist_comm a.1 (q n) ▸ hdist n).trans hn
  let Q(n:ℕ):V.topologicalClosure:=⟨q n,V.le_topologicalClosure (hq n)⟩
  have hQT:Tendsto Q atTop (𝓝 a):=tendsto_subtype_rng.mpr hqT
  have hL:Tendsto (fun n=>inner ℂ f (q n).1) atTop (𝓝 (inner ℂ f a.1.1)):=
    tendsto_const_nhds.inner ((continuous_fst.tendsto a.1).comp hqT)
  have hR:Tendsto (fun n=>inner ℂ b (G (Q n))) atTop (𝓝 (inner ℂ b (G a))):=
    tendsto_const_nhds.inner (G.continuous.tendsto a |>.comp hQT)
  have he:∀n,inner ℂ f (q n).1=inner ℂ b (G (Q n)):=by
    intro n
    obtain ⟨g,hg⟩:=asepFiniteRangeCommonCylinderGraphLiftOntoCore ρ hρ hρ1 D hD p hp hpos (q n) (hq n)
    have h1:g.1=(q n).1:=by rw [←hg,asepFiniteRangeCommonCylinderGraphLiftFirst]
    have h2:asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos g=Q n:=Subtype.ext hg
    rw [←h1,hdual]
    change inner ℂ b (G (asepFiniteRangeCommonCylinderGraphLift ρ hρ hρ1 D hD p hp hpos g))=_
    rw [h2]
  exact tendsto_nhds_unique (hL.congr' (Eventually.of_forall he)) hR

#print axioms asepFiniteRangeArrowGradientGraphCLM
#print axioms asepFiniteRangeActualEnergyDualGraphExtension
end
end ASEPTwoPin
