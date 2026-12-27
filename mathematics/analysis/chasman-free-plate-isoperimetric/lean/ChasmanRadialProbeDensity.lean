import ChasmanRadialFluxDual

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2500000

lemma plate_radial_measure_finite {d:ℕ}(hd:0<d):IsFiniteMeasure (actualRadialBallMeasure d):=by
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  rw [←actual_radial_measure_pushforward hd]
  exact Measure.isFiniteMeasure_map μ _

lemma plate_radial_measure_ae_inner {d:ℕ}(hd:0<d):
    ∀ᵐr∂actualRadialBallMeasure d,0<r∧r<1:=by
  let μ:=volume.restrict (actualOriginBall d)
  rw [←actual_radial_measure_pushforward hd,ae_map_iff actual_radius_continuous.measurable.aemeasurable measurableSet_Ioo]
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  filter_upwards [actual_pos_radius_ae μ (0:Fin d→ℝ),ae_restrict_mem (actual_originBall_measurable d)] with x hx hx'
  rw [sub_zero] at hx
  rw [actual_originBall_eq_radiusBall] at hx'
  exact ⟨hx,hx'⟩

def plateRadialCutoff (n:ℕ)(r:ℝ):ℝ:=
  min 1 (max 0 (((n:ℝ)+2)*r-1)) * min 1 (max 0 (((n:ℝ)+2)*(1-r)-1))

lemma plate_radial_cutoff_continuous (n:ℕ):Continuous (plateRadialCutoff n):=by
  unfold plateRadialCutoff
  fun_prop

lemma plate_radial_cutoff_nonneg (n:ℕ)(r:ℝ):0≤plateRadialCutoff n r:=by
  unfold plateRadialCutoff
  exact mul_nonneg (le_min zero_le_one (le_max_left _ _)) (le_min zero_le_one (le_max_left _ _))

lemma plate_radial_cutoff_le_one (n:ℕ)(r:ℝ):plateRadialCutoff n r≤1:=by
  unfold plateRadialCutoff
  calc
    _≤(1:ℝ)*1:=mul_le_mul (min_le_left _ _) (min_le_left _ _)
      (le_min zero_le_one (le_max_left _ _)) zero_le_one
    _=1:=one_mul _

lemma plate_radial_cutoff_below (n:ℕ){r:ℝ}(hr:r≤1/((n:ℝ)+2)):plateRadialCutoff n r=0:=by
  have H:= (le_div_iff₀ (by positivity:(0:ℝ)<(n:ℝ)+2)).mp hr
  unfold plateRadialCutoff
  rw [max_eq_left (by linarith only [H]),min_eq_right zero_le_one,zero_mul]

lemma plate_radial_cutoff_above (n:ℕ){r:ℝ}(hr:1-1/((n:ℝ)+2)≤r):plateRadialCutoff n r=0:=by
  have H:(1-r)≤1/((n:ℝ)+2):=by linarith
  have HH:=(le_div_iff₀ (by positivity:(0:ℝ)<(n:ℝ)+2)).mp H
  unfold plateRadialCutoff
  have Hmax:max (0:ℝ) (((n:ℝ)+2)*(1-r)-1)=0:=max_eq_left (by linarith only [HH])
  rw [Hmax,min_eq_right zero_le_one,mul_zero]

lemma plate_radial_cutoff_eventually_one {r:ℝ}(hr:0<r)(hr1:r<1):
    ∀ᶠ n:ℕ in atTop,plateRadialCutoff n r=1:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (max (2/r) (2/(1-r)))
  refine eventually_atTop.2 ⟨N,?_⟩
  intro n hn
  have H:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have H1:2/r≤(n:ℝ)+2:=by linarith only [le_max_left (2/r) (2/(1-r)),hN,H]
  have H2:2/(1-r)≤(n:ℝ)+2:=by linarith only [le_max_right (2/r) (2/(1-r)),hN,H]
  have HH1:2≤((n:ℝ)+2)*r:=(div_le_iff₀ hr).mp H1
  have HH2:2≤((n:ℝ)+2)*(1-r):=(div_le_iff₀ (sub_pos.mpr hr1)).mp H2
  unfold plateRadialCutoff
  rw [min_eq_left (by linarith only [le_max_right (0:ℝ) (((n:ℝ)+2)*r-1),HH1]),
    min_eq_left (by linarith only [le_max_right (0:ℝ) (((n:ℝ)+2)*(1-r)-1),HH2]),one_mul]

/-- Density of continuous probes vanishing on neighborhoods of both
radial endpoints in the literal pushed-forward ball L² measure. -/
theorem plate_radial_interior_probe_approx {d:ℕ}(hd:0<d)(f:ℝ→ℝ)
    (hf:MemLp f 2 (actualRadialBallMeasure d)){ε:ℝ}(hε:0<ε):
    ∃g:ℝ→ℝ,Continuous g ∧ MemLp g 2 (actualRadialBallMeasure d) ∧
      (∃a b:ℝ,0<a∧b<1∧(∀r,r≤a→g r=0)∧(∀r,b≤r→g r=0)) ∧
      (∫r,(f r-g r)^2 ∂actualRadialBallMeasure d)≤ε:=by
  let ν:=actualRadialBallMeasure d
  letI:IsFiniteMeasure ν:=plate_radial_measure_finite hd
  letI:ν.Regular:=inferInstance
  have hf':MemLp f (ENNReal.ofReal (2:ℝ)) ν:=by simpa using hf
  obtain ⟨g,hgS,hErr,hgc,hg⟩:=hf'.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num) (show 0<ε/4 by positivity)
  have hg2:MemLp g 2 ν:=by simpa using hg
  have hErr':(∫r,(f r-g r)^2 ∂ν)≤ε/4:=by simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hErr
  let q(n:ℕ):ℝ→ℝ:=fun r=>plateRadialCutoff n r*g r
  have hq(n:ℕ):Continuous (q n):=(plate_radial_cutoff_continuous n).mul hgc
  have hqL(n:ℕ):MemLp (q n) 2 ν:=by
    apply hg2.norm.mono' (hq n).aestronglyMeasurable
    exact Eventually.of_forall (fun r=>by
      unfold q
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (plate_radial_cutoff_nonneg n r)]
      exact mul_le_of_le_one_left (norm_nonneg _) (plate_radial_cutoff_le_one n r))
  have hBound(n:ℕ)(r:ℝ):‖(g r-q n r)^2‖≤g r^2:=by
    have H:0≤plateRadialCutoff n r:=plate_radial_cutoff_nonneg n r
    have H1:=plate_radial_cutoff_le_one n r
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    change (g r-plateRadialCutoff n r*g r)^2≤g r^2
    rw [←one_sub_mul,mul_pow]
    have HH:(1-plateRadialCutoff n r)^2≤1:=by
      apply pow_le_one₀ (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_right HH (sq_nonneg _)).trans_eq (one_mul _)
  have Hlim:∀ᵐ r∂ν,Tendsto (fun n=>(g r-q n r)^2) atTop (𝓝 (0:ℝ)):=by
    filter_upwards [plate_radial_measure_ae_inner hd] with r hr
    apply tendsto_const_nhds.congr'
    filter_upwards [plate_radial_cutoff_eventually_one hr.1 hr.2] with n hn
    simp [q,hn]
  have hL:=tendsto_integral_of_dominated_convergence (μ:=ν) (fun r=>g r^2)
    (F:=fun n r=>(g r-q n r)^2) (f:=fun _=>0)
    (fun n=>((hgc.sub (hq n)).pow 2).aestronglyMeasurable)
    hg2.integrable_sq (fun n=>Eventually.of_forall (hBound n)) Hlim
  simp only [integral_zero] at hL
  obtain ⟨n,hn⟩:=((tendsto_order.1 hL).2 (ε/4) (by positivity)).exists
  have hb:1-1/((n:ℝ)+2)<1:=by
    have H:0<1/((n:ℝ)+2):=by positivity
    linarith
  refine ⟨q n,hq n,hqL n,⟨1/((n:ℝ)+2),1-1/((n:ℝ)+2),by positivity,hb,?_,?_⟩,?_⟩
  · intro r hr;unfold q;rw [plate_radial_cutoff_below n hr,zero_mul]
  · intro r hr;unfold q;rw [plate_radial_cutoff_above n hr,zero_mul]
  have H:=integral_mono (hf.sub (hqL n)).integrable_sq
    (((hf.sub hg2).integrable_sq.add (hg2.sub (hqL n)).integrable_sq).const_mul 2)
    (fun r=>show (f r-q n r)^2≤2*((f r-g r)^2+(g r-q n r)^2) by nlinarith only [sq_nonneg (f r-2*g r+q n r)])
  rw [integral_const_mul] at H
  change _≤2*(∫r,((f-g) r)^2+((g-q n) r)^2 ∂ν) at H
  rw [integral_add (hf.sub hg2).integrable_sq (hg2.sub (hqL n)).integrable_sq] at H
  simp only [Pi.sub_apply] at H
  linarith only [H,hErr',hn]

#print axioms plate_radial_interior_probe_approx
end
end ChasmanFreePlate
