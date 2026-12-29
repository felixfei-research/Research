import ASEPFiniteRangeNearestBaseDualCoreKV
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepUniformStrongDenseExtension {E H F:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (S:Set E) (hS:Dense S)
    (A:ℕ→E→L[ℂ] (H×F)) (C:ℝ) (hC:0≤C) (hA:∀n,‖A n‖≤C)
    (hStrong:∀b∈S,∃u:F,Tendsto (fun n=>A n b) atTop (𝓝 (0,u))):
    ∀b:E,∃u:F,Tendsto (fun n=>A n b) atTop (𝓝 (0,u)):=by
  intro b
  have hdiff(n:ℕ)(u v:E):‖A n u-A n v‖≤C*‖u-v‖:=by
    rw [←map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _))
  have hc:CauchySeq (fun n=>A n b):=by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let d:=ε/(4*(C+1))
    have hd:0<d:=by unfold d;positivity
    obtain ⟨v,hv,hbv⟩:=Metric.mem_closure_iff.mp (hS b) d hd
    obtain ⟨w,hw⟩:=hStrong v hv
    have hCauchy:=Metric.cauchySeq_iff.mp hw.cauchySeq
    obtain ⟨N,hN⟩:=hCauchy (ε/2) (by positivity)
    refine ⟨N,fun n hn m hm=>?_⟩
    have hV:=hN n hn m hm
    rw [dist_eq_norm] at hbv hV ⊢
    have he:A n b-A m b=(A n b-A n v)+(A n v-A m v)+(A m v-A m b):=by abel
    rw [he]
    have hNorm:‖(A n b-A n v)+(A n v-A m v)+(A m v-A m b)‖≤
      ‖A n b-A n v‖+‖A n v-A m v‖+‖A m v-A m b‖:=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    -- use direct division bound
    have hdC:C*d≤ε/4:=by
      unfold d
      have hden:0<4*(C+1):=by positivity
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      nlinarith
    exact hNorm.trans_lt (by nlinarith [hdiff n b v,hdiff m v b,norm_sub_rev v b,
      mul_le_mul_of_nonneg_left hbv.le hC])
  obtain ⟨z,hz⟩:=cauchySeq_tendsto_of_complete hc
  have hmass:Tendsto (fun n=>(A n b).1) atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let d:=ε/(2*(C+1))
    have hd:0<d:=by unfold d;positivity
    obtain ⟨v,hv,hbv⟩:=Metric.mem_closure_iff.mp (hS b) d hd
    obtain ⟨w,hw⟩:=hStrong v hv
    have hm:Tendsto (fun n=>(A n v).1) atTop (𝓝 (0:H)):=continuous_fst.tendsto (0,w) |>.comp hw
    have hm':∀ᶠn in atTop,‖(A n v).1‖<ε/2:=by
      have H:=hm.norm (Iio_mem_nhds (by rw [norm_zero];positivity:‖(0:H)‖<ε/2))
      simpa using H
    filter_upwards [hm'] with n hn
    rw [dist_zero_right]
    have hh:‖(A n b).1-(A n v).1‖≤C*‖b-v‖:=
      (norm_fst_le (A n b-A n v)).trans (hdiff n b v)
    rw [dist_eq_norm] at hbv
    have hdC:C*d≤ε/2:=by
      unfold d
      have hden:0<2*(C+1):=by positivity
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      nlinarith
    have htri:=norm_le_norm_sub_add (A n b).1 (A n v).1
    nlinarith [mul_le_mul_of_nonneg_left hbv.le hC]
  have hz0:z.1=0:=tendsto_nhds_unique ((continuous_fst.tendsto z).comp hz) hmass
  refine ⟨z.2,?_⟩
  rwa [←show z=(0,z.2) from Prod.ext hz0 rfl]

#print axioms asepUniformStrongDenseExtension
end
end ASEPTwoPin
