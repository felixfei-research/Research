import ChasmanBallGrid

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1000000

def plateCellMean {d:ℕ}(S:Set (Fin d→ℝ))(F:(Fin d→ℝ)→ℝ):ℝ:=
  (∫x in S,F x)/volume.real S

lemma plate_cell_integral_mean_err {d:ℕ}{S:Set (Fin d→ℝ)}
    (hb:Bornology.IsBounded S)(F:(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict S)):
    (∫x in S,(F x-plateCellMean S F)^2)=
      (∫x in S,F x^2)-volume.real S*(plateCellMean S F)^2:=by
  let μ:=volume.restrict S
  let V:=volume.real S
  let m:=plateCellMean S F
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact hb.measure_lt_top⟩
  have hs:Integrable (fun x=>F x^2) μ:=hF.integrable_sq
  have h1:Integrable F μ:=hF.integrable (by norm_num)
  have hc:Integrable (fun _:Fin d→ℝ=>m^2) μ:=integrable_const _
  have hV:0≤V:=measureReal_nonneg
  have hVm:V*m=(∫x,F x ∂μ):=by
    change V*((∫x,F x ∂μ)/V)=_
    by_cases h:V=0
    · have hS:volume S=0:=by
        have H: (volume S).toReal=0:=h
        by_contra hn
        exact (ENNReal.toReal_pos hn hb.measure_lt_top.ne).ne' H
      have H:μ=0:=Measure.restrict_eq_zero.mpr hS
      simp [h,H]
    · field_simp
  change (∫x,(F x-m)^2 ∂μ)=(∫x,F x^2 ∂μ)-V*m^2
  have E:(fun x:Fin d→ℝ=>(F x-m)^2)=fun x=>F x^2-2*m*F x+m^2:=by funext x;ring
  rw [E]
  change (∫x,((fun x:Fin d→ℝ=>F x^2)-(fun x=>2*m*F x)) x+(fun _:Fin d→ℝ=>m^2) x ∂μ)=_
  rw [integral_add (hs.sub (h1.const_mul _)) hc]
  simp only [Pi.sub_apply]
  rw [integral_sub hs (h1.const_mul _),integral_const_mul,integral_const]
  simp only [smul_eq_mul]
  rw [show μ.real univ=V from measureReal_restrict_apply_univ S]
  change (∫x,F x^2 ∂μ)-2*m*(∫x,F x ∂μ)+V*m^2=_
  rw [←hVm];ring

theorem plate_cell_mean_mass_bound {d:ℕ}{S:Set (Fin d→ℝ)}
    (hb:Bornology.IsBounded S)(F:(Fin d→ℝ)→ℝ)(hF:MemLp F 2 (volume.restrict S)):
    volume.real S*(plateCellMean S F)^2≤∫x in S,F x^2:=by
  have H:=plate_cell_integral_mean_err hb F hF
  have H0:0≤∫x in S,(F x-plateCellMean S F)^2:=integral_nonneg (fun _=>sq_nonneg _)
  linarith

theorem plate_cell_mean_error_bound {d:ℕ}(hd:2≤d)
    {S:Set (Fin d→ℝ)} (hS:MeasurableSet S)(hConv:Convex ℝ S)
    (hSub:S⊆actualOriginBall d) {δ:ℝ}(hδ:0≤δ)
    (hdiam:∀x∈S,∀y∈S,actualRadius (y-x)≤δ)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j)):
    (∫x in S,(F x-plateCellMean S F)^2)≤
      2*δ^2*(2:ℝ)^d*(∑j,∫x in S,(G j x)^2):=by
  let V:=volume.real S
  have hb:Bornology.IsBounded S:=(actual_radiusBall_bounded d 1).subset
    (by simpa only [actual_originBall_eq_radiusBall] using hSub)
  have hFL:=hF.mono_measure (Measure.restrict_mono hSub le_rfl)
  by_cases hV:V=0
  · have hZ:volume S=0:=by
      by_contra hn
      exact (ENNReal.toReal_pos hn hb.measure_lt_top.ne).ne' hV
    simp [Measure.restrict_eq_zero.mpr hZ]
  · have hp:0<V:=lt_of_le_of_ne measureReal_nonneg (Ne.symm hV)
    have H:=plate_weak_convex_cell_variance hd hS hConv hSub hδ hdiam F G hF hG hW
    have HI:=plate_cell_integral_mean_err hb F hFL
    have HM:V*plateCellMean S F=(∫x in S,F x):=by
      change V*((∫x in S,F x)/V)=_
      field_simp
    change V*(∫x in S,F x^2)-(∫x in S,F x)^2≤_ at H
    rw [←HM] at H
    apply le_of_mul_le_mul_left _ hp
    rw [HI]
    convert H using 1 <;> ring

#print axioms plate_cell_integral_mean_err
#print axioms plate_cell_mean_mass_bound
#print axioms plate_cell_mean_error_bound
end
end ChasmanFreePlate
