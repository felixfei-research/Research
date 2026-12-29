import ASEPFiniteRangeCoreDualLimitAdd
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeCoreDualRepresentativeLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (r:ℕ→GlobalCloudL2) (u:GlobalCloudL2)
    (b:ℕ→asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (v:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hb:Tendsto b atTop (𝓝 v))
    (hr:∀n (g:asepFiniteRangeCommonCylinderCore),inner ℂ (r n) g.1=inner ℂ (b n).1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g))
    (hu:∀g:asepFiniteRangeCommonCylinderCore,inner ℂ u g.1=inner ℂ v.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g)):
    (∃C:ℝ,0≤C∧∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ u g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)∧
    ∀ε:ℝ,0<ε→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ (r n-u) g.1‖≤ε*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖:=by
  constructor
  · refine ⟨‖v‖,norm_nonneg _,?_⟩
    intro g
    rw [hu]
    exact norm_inner_le_norm _ _
  · intro ε hε
    have H:Tendsto (fun n=>‖b n-v‖) atTop (𝓝 0):=by
      simpa only [sub_self,norm_zero] using (hb.sub (tendsto_const_nhds (x:=v))).norm
    filter_upwards [H.eventually (gt_mem_nhds hε)] with n hn
    intro g
    rw [inner_sub_left,hr,hu,←inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _))

#print axioms asepFiniteRangeCoreDualRepresentativeLimit
end
end ASEPTwoPin
