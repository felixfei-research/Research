import RobinStripRankGlobal
import RobinLocalScalarWeak
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open FermionicReservoir
set_option maxHeartbeats 1300000
theorem strip_reference_test {k:ℝ} (hk:0≤k) (hk':k≤π):
    ∃ η:ℝ→ℝ,ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η⊆Ioo (0:ℝ) 1 ∧
      (∫ y,η y*stripCosCut k y)=1 := by
  let q:=smoothIntervalTest (1/4) (3/4) 16
  have hq:ContDiff ℝ ∞ q:=smoothIntervalTest_contDiff _ _ _
  have hqc:HasCompactSupport q:=smoothIntervalTest_hasCompactSupport _ _ _
  have hqs:tsupport q⊆Ioo (0:ℝ) 1:=(smooth_interval_test_support _ _ _).trans (Icc_subset_Ioo (by norm_num) (by norm_num))
  have hq0:q (1/2)=1:=by
    unfold q smoothIntervalTest
    rw [Real.smoothTransition.one_of_one_le (by norm_num),Real.smoothTransition.one_of_one_le (by norm_num),one_mul]
  let f (y:ℝ):=q y*stripCos k y
  have hf:Continuous f:=hq.continuous.mul (by unfold stripCos;fun_prop)
  have hfc:HasCompactSupport f:=hqc.mul_right
  have hi:Integrable f volume:=hf.integrable_of_hasCompactSupport hfc
  have hN:0≤f:=by
    intro y
    by_cases hy:y∈Ioo (0:ℝ) 1
    · have hP:0<stripCos k y:=by unfold stripCos;simpa using (strip_mode_positive (a:=0) (b:=0) (x:=0) hk hk' (by simpa using hy.1) (by simpa using hy.2))
      exact mul_nonneg (smoothIntervalTest_nonneg _ _ _ _) hP.le
    · have hqz:q y=0:=Function.notMem_support.mp (fun h=>hy (hqs (subset_tsupport _ h)))
      simp [f,hqz]
  have hZ:f (1/2)≠0:=by change q (1/2)*stripCos k (1/2)≠0;rw [hq0];simp [stripCos]
  have hPos:0<∫ y,f y:=integral_pos_of_integrable_nonneg_nonzero hf hi hN hZ
  let η (y:ℝ):=q y/(∫ t,f t)
  have hηs:tsupport η⊆tsupport q:=by
    apply closure_mono
    intro x hx
    exact fun hz=>hx (by simp [η,hz])
  refine ⟨η,hq.div_const _,HasCompactSupport.of_support_subset_isCompact hqc.isCompact ((subset_tsupport _).trans hηs),hηs.trans hqs,?_⟩
  have hEq:(∫ y,η y*stripCosCut k y)=(∫ y,f y)/(∫ y,f y):=by
    rw [←integral_div]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      by_cases hy:y∈Ioo (0:ℝ) 1
      · simp [η,f,stripCosCut,hy];ring
      · have hqz:q y=0:=Function.notMem_support.mp (fun h=>hy (hqs (subset_tsupport _ h)))
        simp [η,f,stripCosCut,hy,hqz]
  rw [hEq,div_self hPos.ne']
#print axioms strip_reference_test
end RobinFull
