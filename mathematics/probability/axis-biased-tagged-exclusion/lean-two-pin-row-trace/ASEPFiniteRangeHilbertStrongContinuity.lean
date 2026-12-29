import ASEPFiniteRangeHilbertSemigroupLaws
import ASEPActualPalmHilbertStrongContinuity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeHilbertSemigroupRealAdd (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp (t+u)=
      asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp t * asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp u:=by
  rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp _ (add_nonneg ht hu),asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp t ht,
    asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp u hu,asepFiniteRangeHilbertSemigroupAdd]

theorem asepFiniteRangeHilbertSemigroupRealContract (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (f:GlobalCloudL2):
    ‖asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp t f‖≤‖f‖:=by
  rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp t ht]
  exact asepFiniteRangeHilbertSemigroupContract ρ hρ hρ1 D hD p hp t ht f

theorem asepFiniteRangeHilbertSemigroupRealStrongContinuous (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (f:GlobalCloudL2):
    ContinuousOn (fun t:ℝ=>asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp t f) (Set.Ici 0):=by
  intro s hs
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hinc⟩:=asepFiniteRangeHilbertSemigroupStrongZero ρ hρ hρ1 D hD p hp hpos f ε hε
  refine ⟨δ,hδ,?_⟩
  intro t ht hts
  change 0≤t at ht
  change 0≤s at hs
  let P:=asepFiniteRangeHilbertSemigroupReal ρ hρ hρ1 D hD p hp
  rw [Real.dist_eq] at hts
  rw [dist_eq_norm]
  change ‖P t f-P s f‖<ε
  by_cases h:t≥s
  · have h0:0≤t-s:=sub_nonneg.mpr h
    have hlt:t-s<δ:=lt_of_le_of_lt (le_abs_self _) hts
    have hsmall:‖P (t-s) f-f‖<ε:=by unfold P;rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp _ h0];exact hinc _ h0 hlt
    have he:P t=P s*P (t-s):=by
      have hh:=asepFiniteRangeHilbertSemigroupRealAdd ρ hρ hρ1 D hD p hp s (t-s) hs h0
      simpa only [add_sub_cancel] using hh
    rw [he,ContinuousLinearMap.mul_apply,←map_sub]
    exact (asepFiniteRangeHilbertSemigroupRealContract ρ hρ hρ1 D hD p hp s hs _).trans_lt hsmall
  · have h0:0≤s-t:=sub_nonneg.mpr (le_of_not_ge h)
    have hlt:s-t<δ:=by have h1:=neg_le_abs (t-s);linarith
    have hsmall:‖P (s-t) f-f‖<ε:=by unfold P;rw [asepFiniteRangeHilbertSemigroupRealEq ρ hρ hρ1 D hD p hp _ h0];exact hinc _ h0 hlt
    have he:P s=P t*P (s-t):=by
      have hh:=asepFiniteRangeHilbertSemigroupRealAdd ρ hρ hρ1 D hD p hp t (s-t) ht h0
      simpa only [add_sub_cancel] using hh
    rw [norm_sub_rev,he,ContinuousLinearMap.mul_apply,←map_sub]
    exact (asepFiniteRangeHilbertSemigroupRealContract ρ hρ hρ1 D hD p hp t ht _).trans_lt hsmall

#print axioms asepFiniteRangeHilbertSemigroupRealStrongContinuous
end
end ASEPTwoPin
