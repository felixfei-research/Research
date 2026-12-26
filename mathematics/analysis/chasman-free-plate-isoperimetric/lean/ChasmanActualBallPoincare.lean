import ChasmanWeakBallVariance
import ChasmanActualBallAffine

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 6000000

def plateInnerRadius (n:ℕ):ℝ:=1-1/((n:ℝ)+2)

lemma plate_innerRadius_pos (n:ℕ):0<plateInnerRadius n:=by
  unfold plateInnerRadius
  apply sub_pos.mpr
  apply (div_lt_iff₀ (by positivity:0<(n:ℝ)+2)).2
  nlinarith [show 0≤(n:ℝ) by positivity]

lemma plate_innerRadius_lt_one (n:ℕ):plateInnerRadius n<1:=by
  unfold plateInnerRadius
  have H:0<1/((n:ℝ)+2):=by positivity
  linarith

lemma plate_innerRadius_mono:Monotone plateInnerRadius:=by
  intro m n hmn
  unfold plateInnerRadius
  have h:(m:ℝ)+2≤(n:ℝ)+2:=by exact_mod_cast Nat.add_le_add_right hmn 2
  have H:=one_div_le_one_div_of_le (show 0<(m:ℝ)+2 by positivity) h
  linarith

lemma plate_innerBall_mono (d:ℕ):Monotone (fun n=>actualRadiusBall d (plateInnerRadius n)):=by
  intro m n hmn x hx
  exact lt_of_lt_of_le hx (plate_innerRadius_mono hmn)

lemma plate_innerBall_union (d:ℕ):
    (⋃n:ℕ,actualRadiusBall d (plateInnerRadius n))=actualOriginBall d:=by
  apply subset_antisymm
  · apply iUnion_subset
    intro n
    exact radiusBall_subset_origin (plate_innerRadius_lt_one n).le
  · intro x hx
    rw [actual_originBall_eq_radiusBall] at hx
    have H:actualRadius x<1:=hx
    have hgap:0<1-actualRadius x:=sub_pos.mpr H
    obtain ⟨n,hn⟩:=exists_nat_gt (1/(1-actualRadius x))
    have hn':1/(1-actualRadius x)<(n:ℝ)+2:=by linarith
    have HH:1/((n:ℝ)+2)<1-actualRadius x:=by
      apply (div_lt_iff₀ (by positivity:0<(n:ℝ)+2)).2
      have h:1<((n:ℝ)+2)*(1-actualRadius x):=(div_lt_iff₀ hgap).1 hn'
      simpa [mul_comm] using h
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    change actualRadius x<plateInnerRadius n
    unfold plateInnerRadius
    linarith

/-- Exhaustion by actual inner balls, valid for all integrable fields
on the unit ball. No boundary mass or extension regularity assumed. -/
theorem plate_innerBall_integral_tendsto {d:ℕ}
    {f:(Fin d→ℝ)→ℝ}(hf:IntegrableOn f (actualOriginBall d) volume):
    Tendsto (fun n:ℕ=>∫x in actualRadiusBall d (plateInnerRadius n),f x)
      atTop (𝓝 (∫x in actualOriginBall d,f x)) := by
  rw [←plate_innerBall_union d] at hf ⊢
  exact tendsto_setIntegral_of_monotone (fun n=>actual_radiusBall_measurable d _) (plate_innerBall_mono d) hf

/-- Poincaré inequality for genuine distributional first derivatives on
the literal Euclidean unit ball. It uses no smoothness, trace, compact
embedding, or pre-assumed Poincaré theorem. -/
theorem plate_actual_ball_mean_zero_poincare {d:ℕ}(hd:2≤d)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hG:∀j,MemLp (G j) 2 (volume.restrict (actualOriginBall d)))
    (hW:∀j,PlateWeakPartialOn (actualOriginBall d) j F (G j))
    (hMean:(∫x in actualOriginBall d,F x)=0):
    (∫x in actualOriginBall d,F x^2)≤
      8*(2:ℝ)^d*(∑j,∫x in actualOriginBall d,(G j x)^2) := by
  let Ω:=actualOriginBall d
  let μ:Measure (Fin d→ℝ):=volume.restrict Ω
  let V:ℝ:=actualBallVolume d
  let A(n:ℕ):=actualRadiusBall d (plateInnerRadius n)
  let Vn(n:ℕ):ℝ:=volume.real (A n)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ,Ω];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have hV:0<V:=actual_ball_volume_positive d
  have hVol:Tendsto Vn atTop (𝓝 V):=by
    have h:=plate_innerBall_integral_tendsto
      (d:=d) (f:=fun _=>1) (show IntegrableOn (fun _:Fin d→ℝ=>(1:ℝ)) Ω volume from integrable_const _)
    simp_rw [setIntegral_one_eq_measureReal] at h
    exact h
  have hFS:Tendsto (fun n=>∫x in A n,F x^2) atTop (𝓝 (∫x in Ω,F x^2)):=
    plate_innerBall_integral_tendsto hF.integrable_sq
  have hFM:Tendsto (fun n=>∫x in A n,F x) atTop (𝓝 (∫x in Ω,F x)):=
    plate_innerBall_integral_tendsto (show Integrable F μ from hF.integrable (by norm_num))
  have hGS:Tendsto (fun n=>∑j,∫x in A n,(G j x)^2) atTop
      (𝓝 (∑j,∫x in Ω,(G j x)^2)) :=
    tendsto_finset_sum _ (fun j _=>plate_innerBall_integral_tendsto (hG j).integrable_sq)
  have Hineq(n:ℕ):Vn n*(∫x in A n,F x^2)-(∫x in A n,F x)^2≤
      8*(2:ℝ)^d*Vn n*(∑j,∫x in A n,(G j x)^2):=by
    have H:=plate_weak_ball_inner_variance hd (plate_innerRadius_pos n) (plate_innerRadius_lt_one n) F G hF hG hW
    simpa only [measureReal_restrict_apply_univ] using H
  have HT:=le_of_tendsto_of_tendsto ((hVol.mul hFS).sub (hFM.pow 2))
    (((tendsto_const_nhds (x:=8*(2:ℝ)^d)).mul hVol).mul hGS)
    (Eventually.of_forall Hineq)
  change V*(∫x in Ω,F x^2)-(∫x in Ω,F x)^2≤8*(2:ℝ)^d*V*(∑j,∫x in Ω,(G j x)^2) at HT
  rw [show (∫x in Ω,F x)=0 from hMean,zero_pow (by norm_num:2≠0),sub_zero] at HT
  apply le_of_mul_le_mul_left _ hV
  calc
    V*(∫x in Ω,F x^2)≤8*(2:ℝ)^d*V*(∑j,∫x in Ω,(G j x)^2):=HT
    _=V*(8*(2:ℝ)^d*(∑j,∫x in Ω,(G j x)^2)):=by ring


#print axioms plate_actual_ball_mean_zero_poincare
end
end ChasmanFreePlate
