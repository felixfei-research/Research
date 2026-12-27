import ChasmanWeakConvexCellInner

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000

lemma actual_radiusBall_convex (d:ℕ) (R:ℝ):Convex ℝ (actualRadiusBall d R):=by
  intro x hx y hy a b ha hb hab
  have E:a=1-b:=by linarith
  subst a
  exact plate_segment_in_ball hb (by linarith) hx hy

lemma plate_cell_inner_union {d:ℕ} {S:Set (Fin d→ℝ)} (hS:S⊆actualOriginBall d):
    (⋃ n:ℕ, S∩actualRadiusBall d (plateInnerRadius n))=S:=by
  rw [←inter_iUnion,plate_innerBall_union]
  exact inter_eq_left.mpr hS

theorem plate_cell_inner_integral_tendsto {d:ℕ} {S:Set (Fin d→ℝ)}
    (hS:MeasurableSet S)(hSub:S⊆actualOriginBall d)
    {f:(Fin d→ℝ)→ℝ}(hf:IntegrableOn f S volume):
    Tendsto (fun n:ℕ=>∫x in S∩actualRadiusBall d (plateInnerRadius n),f x)
      atTop (𝓝 (∫x in S,f x)) := by
  have he: (⋃ n:ℕ,S∩actualRadiusBall d (plateInnerRadius n))=S:=plate_cell_inner_union hSub
  have hf' : IntegrableOn f (⋃ n:ℕ,S∩actualRadiusBall d (plateInnerRadius n)) volume:=by rwa [he]
  have H:=tendsto_setIntegral_of_monotone (μ:=volume) (f:=f)
    (s:=fun n:ℕ=>S∩actualRadiusBall d (plateInnerRadius n))
    (fun n=>hS.inter (actual_radiusBall_measurable d _))
    (fun m n hmn x hx=>⟨hx.1,plate_innerBall_mono d hmn hx.2⟩) hf'
  rwa [he] at H

/-- Actual weak-H¹ diameter-scaled variance on arbitrary convex
measurable cells of the unit ball, including cells meeting its boundary.
The inner ball exhaustion removes all boundary smoothness assumptions. -/
theorem plate_weak_convex_cell_variance {d:ℕ}(hd:2≤d)
    {S:Set (Fin d→ℝ)} (hS:MeasurableSet S)(hConv:Convex ℝ S)
    (hSub:S⊆actualOriginBall d) {δ:ℝ}(hδ:0≤δ)
    (hdiam:∀x∈S,∀y∈S,actualRadius (y-x)≤δ)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j)):
    volume.real S*(∫x in S,F x^2)-(∫x in S,F x)^2 ≤
      2*δ^2*(2:ℝ)^d*volume.real S*(∑j,∫x in S,(G j x)^2):=by
  let μ:=volume.restrict S
  let V:=volume.real S
  let A(n:ℕ):=S∩actualRadiusBall d (plateInnerRadius n)
  let Vn(n:ℕ):=volume.real (A n)
  have hb:Bornology.IsBounded S:=(actual_radiusBall_bounded d 1).subset (by
    simpa only [actual_originBall_eq_radiusBall] using hSub)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact hb.measure_lt_top⟩
  have hμ:μ≤volume.restrict (actualOriginBall d):=Measure.restrict_mono hSub le_rfl
  have hFL:=hF.mono_measure hμ
  have hGL(j:Fin d):MemLp (G j) 2 μ:=(hG j).mono_measure hμ
  have hVol:Tendsto Vn atTop (𝓝 V):=by
    have H:=plate_cell_inner_integral_tendsto hS hSub
      (f:=fun _=>1) (show IntegrableOn (fun _:Fin d→ℝ=>(1:ℝ)) S volume from integrable_const _)
    simp_rw [setIntegral_one_eq_measureReal] at H
    exact H
  have hFS:Tendsto (fun n=>∫x in A n,F x^2) atTop (𝓝 (∫x in S,F x^2)):=
    plate_cell_inner_integral_tendsto hS hSub hFL.integrable_sq
  have hFM:Tendsto (fun n=>∫x in A n,F x) atTop (𝓝 (∫x in S,F x)):=
    plate_cell_inner_integral_tendsto hS hSub (hFL.integrable (by norm_num))
  have hGS:Tendsto (fun n=>∑j,∫x in A n,(G j x)^2) atTop
      (𝓝 (∑j,∫x in S,(G j x)^2)):=
    tendsto_finset_sum _ (fun j _=>plate_cell_inner_integral_tendsto hS hSub (hGL j).integrable_sq)
  have HI(n:ℕ):Vn n*(∫x in A n,F x^2)-(∫x in A n,F x)^2≤
      2*δ^2*(2:ℝ)^d*Vn n*(∑j,∫x in A n,(G j x)^2):=by
    have H:=plate_weak_convex_cell_inner_variance (S:=A n) hd (plate_innerRadius_pos n)
      (plate_innerRadius_lt_one n) (hS.inter (actual_radiusBall_measurable d _))
      (hConv.inter (actual_radiusBall_convex d _)) (inter_subset_right : A n⊆_)
      hδ (fun x hx y hy=>hdiam x hx.1 y hy.1) F G hF hG hW
    simpa only [measureReal_restrict_apply_univ] using H
  exact le_of_tendsto_of_tendsto ((hVol.mul hFS).sub (hFM.pow 2))
    (((tendsto_const_nhds (x:=2*δ^2*(2:ℝ)^d)).mul hVol).mul hGS)
    (Eventually.of_forall HI)

#print axioms plate_weak_convex_cell_variance
end
end ChasmanFreePlate
