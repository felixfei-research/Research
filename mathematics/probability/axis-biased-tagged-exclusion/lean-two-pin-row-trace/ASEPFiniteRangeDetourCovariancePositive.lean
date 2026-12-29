import ASEPFiniteRangeDetourStrictPositive
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeDetourCovariancePositive (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f g:ℕ→(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure) (u v:ASEPFiniteRangeArrowL2 D)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos (f n)) atTop (𝓝 u))
    (hV:Tendsto (fun n=>asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos (g n)) atTop (𝓝 v))
    (a b:ℝ) (i j:{z:Site // z∈D}) (hi:0<p i.val) (hj:0<p j.val)
    (hew:i.val+j.val≠0) (hwe:j.val-i.val≠0)
    (hab:a*(actualPalmSiteAxis 0 i.val:ℝ)+b*(actualPalmSiteAxis 1 i.val:ℝ)≠0):
    let U:=asepFiniteRangeRawTagArrowField ρ D p 0+u
    let V:=asepFiniteRangeRawTagArrowField ρ D p 1+v
    0<a^2*‖U‖^2+2*a*b*(inner ℂ U V).re+b^2*‖V‖^2:=by
  intro U V
  have H:asepFiniteRangeDetourReadout D p i j ((a:ℂ) • U+(b:ℂ) • V)=
       ((a:ℂ)*(actualPalmSiteAxis 0 i.val:ℂ)+(b:ℂ)*(actualPalmSiteAxis 1 i.val:ℂ))*(1-(ρ:ℂ)):=by
    unfold U V
    simp only [map_add,map_smul,smul_eq_mul,asepFiniteRangeDetourRawExact ρ D p i j hi,
      asepFiniteRangeDetourGradientLimitZero ρ hρ hρ1 D hD p hp hpos i j hi hj (hD _ i.2) (hD _ j.2) hew hwe f u hU,
      asepFiniteRangeDetourGradientLimitZero ρ hρ hρ1 D hD p hp hpos i j hi hj (hD _ i.2) (hD _ j.2) hew hwe g v hV,add_zero]
    ring
  have hρC:(1:ℂ)-(ρ:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr hρ1).ne'
  have habC:(a:ℂ)*(actualPalmSiteAxis 0 i.val:ℂ)+(b:ℂ)*(actualPalmSiteAxis 1 i.val:ℂ)≠0:=by exact_mod_cast hab
  have hz:(a:ℂ) • U+(b:ℂ) • V≠0:=by
    intro heq
    rw [heq,map_zero] at H
    exact mul_ne_zero habC hρC H.symm
  have h:=sq_pos_of_pos (norm_pos_iff.mpr hz)
  simp only [norm_add_sq (𝕜:=ℂ),norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,inner_smul_left,inner_smul_right] at h
  change 0<a^2*‖U‖^2+2*((b:ℂ)*(star (a:ℂ)*inner ℂ U V)).re+b^2*‖V‖^2 at h
  simp only [Complex.star_def,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero] at h
  linarith only [h]

#print axioms asepFiniteRangeDetourCovariancePositive
end
end ASEPTwoPin
