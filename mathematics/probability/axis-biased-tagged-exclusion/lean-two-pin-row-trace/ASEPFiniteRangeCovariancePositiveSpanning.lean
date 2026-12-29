import ASEPFiniteRangeDetourCovariancePositive
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeIndependentDetour (e w:Site) (hd:e.1*w.2-e.2*w.1≠0):
    e+w≠0∧w-e≠0∧w+e≠0∧e-w≠0:=by
  have h1:e+w≠0:=by
    intro h
    have hx:=congrArg Prod.fst h
    have hy:=congrArg Prod.snd h
    change e.1+w.1=0 at hx
    change e.2+w.2=0 at hy
    apply hd
    rw [show w.1= -e.1 by omega,show w.2= -e.2 by omega]
    ring
  have h2:w-e≠0:=by
    intro h
    have hx:=congrArg Prod.fst h
    have hy:=congrArg Prod.snd h
    change w.1-e.1=0 at hx
    change w.2-e.2=0 at hy
    apply hd
    rw [show w.1=e.1 by omega,show w.2=e.2 by omega]
    ring
  exact ⟨h1,h2,by simpa [add_comm] using h1,by intro h;apply h2; exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm⟩

theorem asepFiniteRangeIndependentDirectionSelect (e w:Site) (hd:e.1*w.2-e.2*w.1≠0)
    (a b:ℝ) (hab:a≠0∨b≠0):
    a*(actualPalmSiteAxis 0 e:ℝ)+b*(actualPalmSiteAxis 1 e:ℝ)≠0∨
    a*(actualPalmSiteAxis 0 w:ℝ)+b*(actualPalmSiteAxis 1 w:ℝ)≠0:=by
  simp [actualPalmSiteAxis]
  by_contra! H
  have hdR:(e.1:ℝ)*(w.2:ℝ)-(e.2:ℝ)*(w.1:ℝ)≠0:=by exact_mod_cast hd
  have hA:a*((e.1:ℝ)*(w.2:ℝ)-(e.2:ℝ)*(w.1:ℝ))=0:=by
    linear_combination (w.2:ℝ)*H.1-(e.2:ℝ)*H.2
  have hB:b*((e.1:ℝ)*(w.2:ℝ)-(e.2:ℝ)*(w.1:ℝ))=0:=by
    linear_combination (e.1:ℝ)*H.2-(w.1:ℝ)*H.1
  exact hab.elim (fun h=>mul_ne_zero h hdR hA) (fun h=>mul_ne_zero h hdR hB)

theorem asepFiniteRangeCovariancePositiveSpanning (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f g:ℕ→(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure) (u v:ASEPFiniteRangeArrowL2 D)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos (f n)) atTop (𝓝 u))
    (hV:Tendsto (fun n=>asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos (g n)) atTop (𝓝 v))
    (i j:{z:Site // z∈D}) (hi:0<p i.val) (hj:0<p j.val)
    (hd:i.val.1*j.val.2-i.val.2*j.val.1≠0)
    (a b:ℝ) (hab:a≠0∨b≠0):
    let U:=asepFiniteRangeRawTagArrowField ρ D p 0+u
    let V:=asepFiniteRangeRawTagArrowField ρ D p 1+v
    0<a^2*‖U‖^2+2*a*b*(inner ℂ U V).re+b^2*‖V‖^2:=by
  obtain ⟨h1,h2,h3,h4⟩:=asepFiniteRangeIndependentDetour i.val j.val hd
  rcases asepFiniteRangeIndependentDirectionSelect i.val j.val hd a b hab with h|h
  · exact asepFiniteRangeDetourCovariancePositive ρ hρ hρ1 D hD p hp hpos f g u v hU hV a b i j hi hj h1 h2 h
  · exact asepFiniteRangeDetourCovariancePositive ρ hρ hρ1 D hD p hp hpos f g u v hU hV a b j i hj hi h3 h4 h

#print axioms asepFiniteRangeIndependentDetour
#print axioms asepFiniteRangeIndependentDirectionSelect
#print axioms asepFiniteRangeCovariancePositiveSpanning
end
end ASEPTwoPin
