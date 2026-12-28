import ASEPActualPalmSemigroupGeneratorIntegral
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmContractionGeneratorDissipative (P:ℝ→GlobalCloudL2→L[ℝ] GlobalCloudL2)
    (hP:∀t≥0,∀u,‖P t u‖≤‖u‖) (hP0:∀u,P 0 u=u)
    (u v:GlobalCloudL2) (h0:HasDerivWithinAt (fun x=>P x u) v (Ici 0) 0):
    (inner ℂ u v).re≤0:=by
  let L:GlobalCloudL2→L[ℝ] ℝ:=Complex.reCLM.comp ((innerSL ℂ u).restrictScalars ℝ)
  have hd:=L.hasFDerivAt.comp_hasDerivWithinAt 0 h0
  let f:=fun t:ℝ=>(inner ℂ u (P t u)).re
  have hf:HasDerivWithinAt f (inner ℂ u v).re (Ici 0) 0:=hd
  have hsl:=hasDerivWithinAt_iff_tendsto_slope.mp hf
  rw [Ici_diff_left] at hsl
  apply le_of_tendsto hsl
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t ht
  have ht':0<t:=ht
  rw [slope_def_field,sub_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ ht'.le
  apply sub_nonpos.mpr
  unfold f
  rw [hP0]
  have hs:(inner ℂ u u).re=‖u‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) u
  rw [hs]
  calc
    _≤‖inner ℂ u (P t u)‖:=Complex.re_le_norm _
    _≤‖u‖*‖P t u‖:=norm_inner_le_norm _ _
    _≤‖u‖*‖u‖:=mul_le_mul_of_nonneg_left (hP t ht'.le u) (norm_nonneg _)
    _=_:=by ring
#print axioms actualPalmContractionGeneratorDissipative
end
end ASEPTwoPin
