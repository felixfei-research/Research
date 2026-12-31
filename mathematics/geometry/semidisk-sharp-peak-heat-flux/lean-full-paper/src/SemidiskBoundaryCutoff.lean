import SemidiskRadialScaling
import SemidiskSmoothGreen
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff ENNReal
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

def boundaryBumpBase:ContDiffBump (0:Point):=⟨1,2,by norm_num,by norm_num⟩
def scaledTest (K:Point→ℝ) (p:Point) (r:ℝ) (z:Point):ℝ:=K (r⁻¹ • (z-p))
def boundaryCutoff (p:Point) (r:ℝ):Point→ℝ:=scaledTest boundaryBumpBase p r

theorem scaledTest_smooth {K:Point→ℝ} (hK:ContDiff ℝ ∞ K) (p:Point) (r:ℝ) :
    ContDiff ℝ ∞ (scaledTest K p r):=hK.comp (by fun_prop)

theorem scaledTest_partial {K:Point→ℝ} (hK:ContDiff ℝ ∞ K) (p:Point) (r:ℝ) (z v:Point) :
    fderiv ℝ (scaledTest K p r) z v=r⁻¹*fderiv ℝ K (r⁻¹ • (z-p)) v := by
  let L:Point→L[ℝ]Point:=r⁻¹ • ContinuousLinearMap.id ℝ Point
  have hT:HasFDerivAt (fun z=>r⁻¹ • (z-p)) L z := by
    convert L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub (hasFDerivAt_const p z)) using 1
    simp
  have H:=((hK.differentiable (by simp) _).hasFDerivAt.comp z hT).fderiv
  change fderiv ℝ (K ∘ fun z=>r⁻¹ • (z-p)) z v=_
  rw [H]
  change fderiv ℝ K (r⁻¹ • (z-p)) (r⁻¹ • v)=_
  rw [map_smul];rfl

theorem scaledTest_lap {K:Point→ℝ} (hK:ContDiff ℝ ∞ K) (p:Point) (r:ℝ) (z:Point) :
    planarLaplacian (scaledTest K p r) z=(r⁻¹)^2*planarLaplacian K (r⁻¹ • (z-p)) := by
  unfold planarLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he:(fun y=>fderiv ℝ (scaledTest K p r) y (axis i))=
    fun y=>r⁻¹*scaledTest (fun w=>fderiv ℝ K w (axis i)) p r y:=funext (fun y=>scaledTest_partial hK p r y (axis i))
  rw [he,fderiv_const_mul ((scaledTest_smooth (contDiff_partial hK i) p r).differentiable (by simp)).differentiableAt]
  change r⁻¹*fderiv ℝ (scaledTest (fun w=>fderiv ℝ K w (axis i)) p r) z (axis i)=_
  rw [scaledTest_partial (contDiff_partial hK i)]
  ring

theorem scaledTest_integral {K:Point→ℝ} (hK:Continuous K) (p:Point) {r:ℝ} (hr:0<r):
    (∫ z,scaledTest K p r z)=r^2*∫ z,K z := by
  unfold scaledTest
  rw [integral_sub_right_eq_self (fun z=>K (r⁻¹ • z)) p,integral_scale_inv hr K hK]

theorem boundaryCutoff_smooth (p:Point) (r:ℝ) : ContDiff ℝ ∞ (boundaryCutoff p r) :=
  scaledTest_smooth boundaryBumpBase.contDiff p r

theorem boundaryCutoff_nonneg (p:Point) (r:ℝ) (z:Point):0≤boundaryCutoff p r z:=boundaryBumpBase.nonneg

theorem boundaryCutoff_one (p:Point) {r:ℝ} (hr:0<r) (z:Point) (hz:z∈closedBall p r):
    boundaryCutoff p r z=1 := by
  apply boundaryBumpBase.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)]
  rw [mem_closedBall,dist_eq_norm] at hz
  calc r⁻¹*‖z-p‖≤r⁻¹*r:=mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hr.le)
       _=1:=inv_mul_cancel₀ hr.ne'

theorem boundaryCutoff_tsupport (p:Point) {r:ℝ} (hr:0<r) : tsupport (boundaryCutoff p r)⊆closedBall p (2*r) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have H: r⁻¹ • (z-p)∈tsupport (boundaryBumpBase:Point→ℝ):=subset_tsupport _ hz
  rw [boundaryBumpBase.tsupport_eq,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hr.le)] at H
  rw [mem_closedBall,dist_eq_norm]
  change r⁻¹*‖z-p‖≤2 at H
  have hh := mul_le_mul_of_nonneg_left H hr.le
  rw [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul,mul_comm r 2] at hh
  exact hh

theorem boundaryCutoff_compact (p:Point) {r:ℝ} (hr:0<r):HasCompactSupport (boundaryCutoff p r) :=
  (isCompact_closedBall p _).of_isClosed_subset isClosed_closure (boundaryCutoff_tsupport p hr)

theorem lap_tsupport_subset {f:Point→ℝ} : tsupport (planarLaplacian f)⊆tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro z hz
  by_contra h
  have H: f=ᶠ[𝓝 z] (0:Point→ℝ) := by
    filter_upwards [(isOpen_compl_iff.mpr (isClosed_closure (s:=Function.support f))).mem_nhds h] with y hy
    exact Function.notMem_support.mp (fun hh=>hy (subset_tsupport f hh))
  apply hz
  change planarLaplacian f z=0
  rw [lap_congr_nhds H]
  unfold planarLaplacian
  simp

theorem boundaryCutoff_lap_integral (p:Point) {r:ℝ} (hr:0<r):
    (∫ z,|planarLaplacian (boundaryCutoff p r) z|)=∫ z,|planarLaplacian (boundaryBumpBase:Point→ℝ) z| := by
  unfold boundaryCutoff
  simp_rw [scaledTest_lap boundaryBumpBase.contDiff,abs_mul,abs_of_nonneg (sq_nonneg (r⁻¹))]
  rw [integral_const_mul,show (fun z=>|planarLaplacian (boundaryBumpBase:Point→ℝ) (r⁻¹ • (z-p))|)=
    scaledTest (fun z=>|planarLaplacian (boundaryBumpBase:Point→ℝ) z|) p r from rfl,
    scaledTest_integral (lap_continuous boundaryBumpBase.contDiff).abs p hr]
  field_simp [hr.ne']

#print axioms boundaryCutoff_one
#print axioms boundaryCutoff_tsupport
#print axioms lap_tsupport_subset
#print axioms boundaryCutoff_lap_integral
end SemidiskPhysical
