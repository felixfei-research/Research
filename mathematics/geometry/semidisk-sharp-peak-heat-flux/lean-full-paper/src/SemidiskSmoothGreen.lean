import SemidiskMollSupport
import SemidiskSmoothSubsolution
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem lap_continuous {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) : Continuous (planarLaplacian f) := by
  unfold planarLaplacian
  exact continuous_finset_sum _ (fun i _=>(contDiff_partial (contDiff_partial hf i) i).continuous)

theorem lap_compact {f:Point→ℝ} (hc:HasCompactSupport f) : HasCompactSupport (planarLaplacian f) := by
  unfold planarLaplacian
  have H:(fun z=>∑ i:Fin 2,fderiv ℝ (fun y=>fderiv ℝ f y (axis i)) z (axis i))=
    (fun z=>fderiv ℝ (fun y=>fderiv ℝ f y (axis 0)) z (axis 0))+(fun z=>fderiv ℝ (fun y=>fderiv ℝ f y (axis 1)) z (axis 1)) := by funext z;rw [Fin.sum_univ_two];rfl
  rw [H]
  exact ((hc.fderiv_apply ℝ (axis 0)).fderiv_apply ℝ (axis 0)).add ((hc.fderiv_apply ℝ (axis 1)).fderiv_apply ℝ (axis 1))

theorem integral_partial_zero {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (hc:HasCompactSupport f) (v:Point) :
    (∫ z,fderiv ℝ f z v)=0 := by
  have hg:Integrable (fun z=>fderiv ℝ f z v):=(endo_rect_actual_partial_cont (hf.of_le (by simp)) v).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have hF:Integrable f:=hf.continuous.integrable_of_hasCompactSupport hc
  have H:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f:=fun _ :Point=>1) (g:=f) (v:=v) (μ:=volume)
    (by simp) (by simpa using hg) (by simpa using hF) (differentiable_const _) (hf.differentiable (by simp))
  simpa using H

theorem integral_lap_zero {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (hc:HasCompactSupport f) :
    (∫ z,planarLaplacian f z)=0 := by
  unfold planarLaplacian
  rw [integral_finset_sum]
  · simp_rw [integral_partial_zero (contDiff_partial hf _) (hc.fderiv_apply ℝ _),Finset.sum_const_zero]
  · intro i hi
    exact (contDiff_partial (contDiff_partial hf i) i).continuous.integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis i))

theorem smooth_lap_green {f g:Point→ℝ} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    (hfc:HasCompactSupport f) (hgc:HasCompactSupport g) :
    (∫ z,g z*planarLaplacian f z)=(∫ z,f z*planarLaplacian g z) := by
  have hD (f:Point→ℝ) (hf:ContDiff ℝ ∞ f) (hc:HasCompactSupport f) (v:Point) :
      Continuous (fun z=>fderiv ℝ f z v) ∧ HasCompactSupport (fun z=>fderiv ℝ f z v) :=
    ⟨endo_rect_actual_partial_cont (hf.of_le (by simp)) v,hc.fderiv_apply ℝ v⟩
  have hI (i:Fin 2):Integrable (fun z=>g z*fderiv ℝ (fun y=>fderiv ℝ f y (axis i)) z (axis i)) :=
    (hg.continuous.mul (contDiff_partial (contDiff_partial hf i) i).continuous).integrable_of_hasCompactSupport
      (((hfc.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis i)).mul_left)
  have hJ (i:Fin 2):Integrable (fun z=>f z*fderiv ℝ (fun y=>fderiv ℝ g y (axis i)) z (axis i)) :=
    (hf.continuous.mul (contDiff_partial (contDiff_partial hg i) i).continuous).integrable_of_hasCompactSupport
      (((hgc.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis i)).mul_left)
  have hA(i:Fin 2):Integrable (fun z=>fderiv ℝ g z (axis i)*fderiv ℝ f z (axis i)) :=
    ((hD g hg hgc (axis i)).1.mul (hD f hf hfc (axis i)).1).integrable_of_hasCompactSupport
      ((hD f hf hfc (axis i)).2.mul_left)
  have hB(i:Fin 2):Integrable (fun z=>g z*fderiv ℝ f z (axis i)) :=
    (hg.continuous.mul (hD f hf hfc (axis i)).1).integrable_of_hasCompactSupport ((hD f hf hfc (axis i)).2.mul_left)
  have hC(i:Fin 2):Integrable (fun z=>fderiv ℝ g z (axis i)*f z) :=
    ((hD g hg hgc (axis i)).1.mul hf.continuous).integrable_of_hasCompactSupport (hfc.mul_left)
  unfold planarLaplacian
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _=>hI i),integral_finset_sum _ (fun i _=>hJ i)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hA i) (hI i) (hB i)
    (hg.differentiable (by simp)) ((contDiff_partial hf i).differentiable (by simp))]
  have hA':Integrable (fun z=>fderiv ℝ f z (axis i)*fderiv ℝ g z (axis i)) := by simpa [mul_comm] using hA i
  have hC':Integrable (fun z=>f z*fderiv ℝ g z (axis i)) := by simpa [mul_comm] using hC i
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hA' (hJ i) hC'
    (hf.differentiable (by simp)) ((contDiff_partial hg i).differentiable (by simp))]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  ring

#print axioms integral_lap_zero
#print axioms smooth_lap_green
end SemidiskPhysical
