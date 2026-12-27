import ChasmanRadialProbeDensity

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2500000

lemma plate_radial_measure_real_univ {d:ℕ}(hd:0<d):
    (actualRadialBallMeasure d).real univ=actualBallVolume d:=by
  rw [←actual_radial_measure_pushforward hd,Measure.real_def,Measure.map_apply actual_radius_continuous.measurable MeasurableSet.univ]
  simp [actualBallVolume]

theorem plate_radial_interior_probe_nonzero_mean {d:ℕ}(hd:0<d):
    ∃g:ℝ→ℝ,Continuous g ∧ MemLp g 2 (actualRadialBallMeasure d) ∧
      (∃a b:ℝ,0<a∧b<1∧(∀r,r≤a→g r=0)∧(∀r,b≤r→g r=0)) ∧
      (∫r,g r ∂actualRadialBallMeasure d)≠0:=by
  let ν:=actualRadialBallMeasure d
  letI:IsFiniteMeasure ν:=plate_radial_measure_finite hd
  let V:=ν.real univ
  have hV:0<V:=by change 0<(actualRadialBallMeasure d).real univ; rw [plate_radial_measure_real_univ hd];exact actual_ball_volume_positive d
  have h1:MemLp (fun _:ℝ=>(1:ℝ)) 2 ν:=memLp_const _
  obtain ⟨g,hgc,hg,hS,hErr⟩:=plate_radial_interior_probe_approx hd (fun _=>1) h1 (show 0<V/4 by positivity)
  refine ⟨g,hgc,hg,hS,?_⟩
  intro hzero
  have H:=actual_plate_integral_square_CS ν (fun r=>1-g r) (fun _=>1) (h1.sub hg) h1
  simp only [mul_one,one_pow] at H
  rw [integral_sub (integrable_const _) (hg.integrable (by norm_num)),hzero] at H
  simp only [sub_zero,integral_const,smul_eq_mul,mul_one] at H
  change V^2≤(∫r,(1-g r)^2 ∂ν)*V at H
  have HQ:=mul_le_mul_of_nonneg_right hErr hV.le
  nlinarith only [H,HQ,sq_pos_of_pos hV]

/-- Mean-zero continuous radial probes supported in a closed interior
annulus are dense in the actual radial L² mean-zero hyperplane. The
normalizing correction is a fixed genuine interior probe. -/
theorem plate_radial_meanzero_probe_approx {d:ℕ}(hd:0<d)(f:ℝ→ℝ)
    (hf:MemLp f 2 (actualRadialBallMeasure d))
    (hMean:(∫r,f r ∂actualRadialBallMeasure d)=0)
    {ε:ℝ}(hε:0<ε):
    ∃g:ℝ→ℝ,Continuous g ∧ MemLp g 2 (actualRadialBallMeasure d) ∧
      (∃a b:ℝ,0<a∧b<1∧(∀r,r≤a→g r=0)∧(∀r,b≤r→g r=0)) ∧
      (∫r,g r ∂actualRadialBallMeasure d)=0 ∧
      (∫r,(f r-g r)^2 ∂actualRadialBallMeasure d)≤ε:=by
  let ν:=actualRadialBallMeasure d
  letI:IsFiniteMeasure ν:=plate_radial_measure_finite hd
  let V:=ν.real univ
  have hV:0≤V:=measureReal_nonneg
  obtain ⟨b,hbc,hb,⟨a₀,b₀,ha₀,hb₀,hl₀,hu₀⟩,hm⟩:=plate_radial_interior_probe_nonzero_mean hd
  let m:=∫r,b r ∂ν
  let B:=∫r,b r^2 ∂ν
  have hB:0≤B:=integral_nonneg (fun _=>sq_nonneg _)
  have hm':m≠0:=hm
  let C:=2+2*V*B/m^2
  have hC:0<C:=by unfold C;positivity
  let δ:=ε/C
  have hδ:0<δ:=div_pos hε hC
  obtain ⟨g,hgc,hg,⟨a₁,b₁,ha₁,hb₁,hl₁,hu₁⟩,hErr⟩:=plate_radial_interior_probe_approx hd f hf hδ
  let c:ℝ:=(∫r,g r ∂ν)/m
  let q:=fun r=>g r-c*b r
  have hq:Continuous q:=hgc.sub (continuous_const.mul hbc)
  have hqL:MemLp q 2 ν:=hg.sub (hb.const_mul c)
  refine ⟨q,hq,hqL,⟨min a₀ a₁,max b₀ b₁,lt_min ha₀ ha₁,max_lt hb₀ hb₁,?_,?_⟩,?_,?_⟩
  · intro r hr;unfold q;rw [hl₁ r (hr.trans (min_le_right _ _)),hl₀ r (hr.trans (min_le_left _ _)),mul_zero,sub_zero]
  · intro r hr;unfold q;rw [hu₁ r ((le_max_right _ _).trans hr),hu₀ r ((le_max_left _ _).trans hr),mul_zero,sub_zero]
  · change (∫r,g r-c*b r ∂ν)=0
    rw [integral_sub (hg.integrable (by norm_num)) ((hb.integrable (by norm_num)).const_mul c),integral_const_mul]
    change (∫r,g r ∂ν)-((∫r,g r ∂ν)/m)*m=0
    field_simp [hm'];ring
  have HCS:=actual_plate_integral_square_CS ν (fun r=>g r-f r) (fun _=>1) (hg.sub hf) (memLp_const _)
  simp only [mul_one,one_pow] at HCS
  rw [integral_sub (hg.integrable (by norm_num)) (hf.integrable (by norm_num)),hMean,sub_zero,integral_const,smul_eq_mul,mul_one] at HCS
  have Hdiff:(fun r=>(g r-f r)^2)=(fun r=>(f r-g r)^2):=by funext r;ring
  rw [Hdiff] at HCS
  change (∫r,g r ∂ν)^2≤(∫r,(f r-g r)^2 ∂ν)*V at HCS
  have hCB:c^2≤δ*V/m^2:=by
    unfold c
    rw [div_pow]
    exact div_le_div_of_nonneg_right (HCS.trans (mul_le_mul_of_nonneg_right hErr hV)) (sq_nonneg _)
  have H:=integral_mono (hf.sub hqL).integrable_sq
    (((hf.sub hg).integrable_sq.add (hb.const_mul c).integrable_sq).const_mul 2)
    (fun r=>show (f r-q r)^2≤2*((f r-g r)^2+(c*b r)^2) by unfold q;nlinarith only [sq_nonneg (f r-g r-c*b r)])
  rw [integral_const_mul] at H
  change _≤2*(∫r,((f-g) r)^2+(c*b r)^2 ∂ν) at H
  rw [integral_add (hf.sub hg).integrable_sq (hb.const_mul c).integrable_sq] at H
  simp only [Pi.sub_apply,mul_pow,integral_const_mul] at H
  have HC2:=mul_le_mul_of_nonneg_right hCB hB
  have Htotal:(∫r,(f r-q r)^2 ∂ν)≤δ*C:=by
    unfold C
    change _≤2*((∫r,(f r-g r)^2 ∂ν)+c^2*B) at H
    calc
      _≤2*(δ+(δ*V/m^2)*B):=by linarith only [H,hErr,HC2]
      _=_:=by ring
  have Hδ:δ*C=ε:=div_mul_cancel₀ _ hC.ne'
  exact Htotal.trans_eq Hδ

#print axioms plate_radial_interior_probe_nonzero_mean
#print axioms plate_radial_meanzero_probe_approx
end
end ChasmanFreePlate
