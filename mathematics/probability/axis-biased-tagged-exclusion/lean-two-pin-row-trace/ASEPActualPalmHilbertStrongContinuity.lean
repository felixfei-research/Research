import ASEPActualPalmHilbertSemigroupLaws
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmHilbertSemigroupRealAdd (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp (t+u)=
      actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp t * actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp u:=by
  rw [actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp _ (add_nonneg ht hu),actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp t ht,
    actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp u hu,actualPalmHilbertSemigroupAdd]

theorem actualPalmHilbertSemigroupRealContract (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (f:GlobalCloudL2):
    ‖actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp t f‖≤‖f‖:=by
  rw [actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp t ht]
  exact actualPalmHilbertSemigroupContract ρ hρ hρ1 p hp t ht f

theorem actualPalmHilbertSemigroupRealStrongContinuous (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2):
    ContinuousOn (fun t:ℝ=>actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp t f) (Set.Ici 0):=by
  intro s hs
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hinc⟩:=actualPalmHilbertSemigroupStrongZero ρ hρ hρ1 p hp hpos f ε hε
  refine ⟨δ,hδ,?_⟩
  intro t ht hts
  change 0≤t at ht
  change 0≤s at hs
  let P:=actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp
  rw [Real.dist_eq] at hts
  rw [dist_eq_norm]
  change ‖P t f-P s f‖<ε
  by_cases h:t≥s
  · have h0:0≤t-s:=sub_nonneg.mpr h
    have hlt:t-s<δ:=lt_of_le_of_lt (le_abs_self _) hts
    have hsmall:‖P (t-s) f-f‖<ε:=by unfold P;rw [actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp _ h0];exact hinc _ h0 hlt
    have he:P t=P s*P (t-s):=by
      have hh:=actualPalmHilbertSemigroupRealAdd ρ hρ hρ1 p hp s (t-s) hs h0
      simpa only [add_sub_cancel] using hh
    rw [he,ContinuousLinearMap.mul_apply,←map_sub]
    exact (actualPalmHilbertSemigroupRealContract ρ hρ hρ1 p hp s hs _).trans_lt hsmall
  · have h0:0≤s-t:=sub_nonneg.mpr (le_of_not_ge h)
    have hlt:s-t<δ:=by have h1:=neg_le_abs (t-s);linarith
    have hsmall:‖P (s-t) f-f‖<ε:=by unfold P;rw [actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp _ h0];exact hinc _ h0 hlt
    have he:P s=P t*P (s-t):=by
      have hh:=actualPalmHilbertSemigroupRealAdd ρ hρ hρ1 p hp t (s-t) ht h0
      simpa only [add_sub_cancel] using hh
    rw [norm_sub_rev,he,ContinuousLinearMap.mul_apply,←map_sub]
    exact (actualPalmHilbertSemigroupRealContract ρ hρ hρ1 p hp t ht _).trans_lt hsmall

#print axioms actualPalmHilbertSemigroupRealStrongContinuous
end
end ASEPTwoPin
