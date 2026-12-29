import ASEPFiniteRangeReferenceResidualCoreDual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeCoreDualLimitAdd (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (r s:ℕ→GlobalCloudL2) (u v w:GlobalCloudL2)
    (hr:Tendsto r atTop (𝓝 u)) (hs:Tendsto s atTop (𝓝 v))
    (hu:∃C:ℝ,0≤C∧∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ u g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (hv:∃C:ℝ,0≤C∧∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ v g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (hw:∃C:ℝ,0≤C∧∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ w g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (hru:∀ε:ℝ,0<ε→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
       ‖inner ℂ (r n-u) g.1‖≤ε*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)
    (hsv:∀ε:ℝ,0<ε→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
       ‖inner ℂ (s n-v) g.1‖≤ε*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖):
    Tendsto (fun n=>r n+s n+w) atTop (𝓝 (u+v+w))∧
    (∃C:ℝ,0≤C∧∀g:asepFiniteRangeCommonCylinderCore,‖inner ℂ (u+v+w) g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖)∧
    ∀ε:ℝ,0<ε→∀ᶠn in atTop,∀g:asepFiniteRangeCommonCylinderCore,
       ‖inner ℂ (r n+s n+w-(u+v+w)) g.1‖≤ε*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖:=by
  refine ⟨(hr.add hs).add tendsto_const_nhds,?_,?_⟩
  · obtain ⟨C,hC,HC⟩:=hu
    obtain ⟨E,hE,HE⟩:=hv
    obtain ⟨F,hF,HF⟩:=hw
    refine ⟨C+E+F,by positivity,?_⟩
    intro g
    rw [inner_add_left,inner_add_left]
    calc
      _≤‖inner ℂ u g.1+inner ℂ v g.1‖+‖inner ℂ w g.1‖:=norm_add_le _ _
      _≤(‖inner ℂ u g.1‖+‖inner ℂ v g.1‖)+‖inner ℂ w g.1‖:=add_le_add_right (norm_add_le _ _) _
      _≤_:=by rw [add_mul,add_mul]; exact add_le_add (add_le_add (HC g) (HE g)) (HF g)
  · intro ε hε
    filter_upwards [hru (ε/2) (by positivity),hsv (ε/2) (by positivity)] with n H J
    intro g
    rw [show r n+s n+w-(u+v+w)=(r n-u)+(s n-v) by abel,inner_add_left]
    calc
      _≤‖inner ℂ (r n-u) g.1‖+‖inner ℂ (s n-v) g.1‖:=norm_add_le _ _
      _≤_:=by
        calc
          _≤(ε/2)*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖+(ε/2)*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖:=add_le_add (H g) (J g)
          _=_:=by ring

#print axioms asepFiniteRangeCoreDualLimitAdd
end
end ASEPTwoPin
