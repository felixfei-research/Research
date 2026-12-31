import BaurActualDirichletTrialUpper
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Factoring a regular transformed disk test at the zero of the exact
eigenvalue-one affine solution. The quotient is defined by a true
integral of the derivative, so no division singularity at the node is
assumed away. Compact smooth functions on the disk can be extended in
the scalar variable with bounded derivatives; here the real scalar
C² compactly supported test is treated literally. -/
set_option maxHeartbeats 8000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ENNReal Topology
namespace BaurAnnulus

def actualDiskNode (m:ℕ):ℝ:=(m:ℝ)+1
def actualDiskAffine (m:ℕ) (x:ℝ):ℝ:=1-x/actualDiskNode m
def actualDiskAffineD (m:ℕ):ℝ:= -1/actualDiskNode m

theorem actual_disk_node_pos (m:ℕ):0<actualDiskNode m:=by unfold actualDiskNode; positivity

theorem actual_disk_affine_derivative (m:ℕ) (x:ℝ):
    HasDerivAt (actualDiskAffine m) (actualDiskAffineD m) x:=by
  unfold actualDiskAffine actualDiskAffineD
  convert ((hasDerivAt_id x).div_const (actualDiskNode m)).const_sub 1 using 1
  simp [div_eq_mul_inv]

theorem actual_disk_affine_residual (m:ℕ) (x:ℝ):
    -(pprime m x)*actualDiskAffineD m - w m x*actualDiskAffine m x=0:=by
  have hp:p m x=x*w m x:=by unfold p w; rw [pow_succ]; ring
  unfold pprime actualDiskAffineD actualDiskAffine actualDiskNode
  rw [hp]
  field_simp
  ring

def actualDiskNodeFactor (c:ℝ) (v:ℝ→ℝ) (x:ℝ):ℝ:=
  -c*(∫ t in Icc (0:ℝ) 1,deriv v (c+t*(x-c)))
def actualDiskNodeFactorD (c:ℝ) (v:ℝ→ℝ) (x:ℝ):ℝ:=
  -c*(∫ t in Icc (0:ℝ) 1,t*deriv (deriv v) (c+t*(x-c)))

theorem actual_disk_factor_identity (m:ℕ) (v:ℝ→ℝ) (hv:ContDiff ℝ 1 v)
    (hzero:v (actualDiskNode m)=0) (x:ℝ):
    actualDiskAffine m x*actualDiskNodeFactor (actualDiskNode m) v x=v x:=by
  let c:=actualDiskNode m
  have hc:0<c:=actual_disk_node_pos m
  have hd(t:ℝ):HasDerivAt (fun s=>v (c+s*(x-c)))
      ((x-c)*deriv v (c+t*(x-c))) t:=by
    have hi:HasDerivAt (fun s:ℝ=>c+s*(x-c)) (x-c) t:=by
      simpa using (((hasDerivAt_id t).mul_const (x-c)).const_add c)
    have hh:=((hv.differentiable le_rfl) (c+t*(x-c))).hasDerivAt.comp t hi
    convert hh using 1
    ring
  have hcont:Continuous (fun t:ℝ=>(x-c)*deriv v (c+t*(x-c))) :=
    continuous_const.mul ((hv.continuous_deriv le_rfl).comp (by fun_prop))
  have hI:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t)
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ)),
    ←integral_Icc_eq_integral_Ioc] at hI
  have hx:c+1*(x-c)=x:=by ring
  simp only [hx,zero_mul,add_zero] at hI
  rw [show v c=0 from hzero,sub_zero] at hI
  unfold actualDiskAffine actualDiskNodeFactor
  change (1-x/c)*(-c*(∫ t in Icc (0:ℝ) 1,deriv v (c+t*(x-c))))=_
  calc
    _=(x-c)*(∫ t in Icc (0:ℝ) 1,deriv v (c+t*(x-c))):=by field_simp; ring
    _=_:=hI

theorem actual_disk_node_factor_derivative (c:ℝ) (v:ℝ→ℝ) (hv:ContDiff ℝ 2 v)
    (hs:HasCompactSupport v) (x:ℝ):
    HasDerivAt (actualDiskNodeFactor c v) (actualDiskNodeFactorD c v x) x:=by
  have hv₁:ContDiff ℝ 1 (deriv v):=(contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1+1) v from hv)).2.2
  have hd₂:=hv₁.continuous_deriv le_rfl
  obtain ⟨K,hK⟩:∃ K:ℝ,∀ q,‖deriv (deriv v) q‖≤K:=
    (hs.deriv.deriv).exists_bound_of_continuous hd₂
  let μ:Measure ℝ:=volume.restrict (Icc (0:ℝ) 1)
  let F(q t:ℝ):ℝ:=deriv v (c+t*(q-c))
  let D(q t:ℝ):ℝ:=t*deriv (deriv v) (c+t*(q-c))
  have hF(q:ℝ):Continuous (F q):=(hv.continuous_deriv (by norm_num)).comp (by fun_prop)
  have hD(q:ℝ):Continuous (D q):=continuous_id.mul (hd₂.comp (by fun_prop))
  have hFint:Integrable (F x) μ:=(hF x).continuousOn.integrableOn_Icc
  have hKint:Integrable (fun _ : ℝ=>K) μ:=continuousOn_const.integrableOn_Icc
  have hderiv(t q:ℝ):HasDerivAt (fun q=>F q t) (D q t) q:=by
    have hi:HasDerivAt (fun q:ℝ=>c+t*(q-c)) t q:=by
      simpa using (((hasDerivAt_id q).sub_const c).const_mul t).const_add c
    have hh:=((hv₁.differentiable le_rfl) (c+t*(q-c))).hasDerivAt.comp q hi
    unfold F D
    convert hh using 1
    ring
  have hbound:∀ᵐ t ∂μ,∀ q∈Metric.ball x (1:ℝ),‖D q t‖≤K:=by
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 1))] with t ht
    intro q hq
    unfold D
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hK (c+t*(q-c)))
  have hDiff:∀ᵐ t ∂μ,∀ q∈Metric.ball x (1:ℝ),HasDerivAt (fun q=>F q t) (D q t) q:=
    ae_of_all _ (fun t q _=>hderiv t q)
  have hfmeas:∀ᶠ q in 𝓝 x,AEStronglyMeasurable (F q) μ:=Eventually.of_forall fun q=>(hF q).aestronglyMeasurable
  have hInt:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=fun _=>K)
    (by norm_num:0<(1:ℝ)) hfmeas hFint (hD x).aestronglyMeasurable hbound hKint hDiff
  exact hInt.2.const_mul (-c)

theorem actual_disk_node_factorD_continuous (c:ℝ) (v:ℝ→ℝ) (hv:ContDiff ℝ 2 v)
    (hs:HasCompactSupport v):Continuous (actualDiskNodeFactorD c v):=by
  have hv₁:ContDiff ℝ 1 (deriv v):=(contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (1+1) v from hv)).2.2
  have hd₂:=hv₁.continuous_deriv le_rfl
  obtain ⟨K,hK⟩:∃ K:ℝ,∀ q,‖deriv (deriv v) q‖≤K:=
    (hs.deriv.deriv).exists_bound_of_continuous hd₂
  let μ:Measure ℝ:=volume.restrict (Icc (0:ℝ) 1)
  let D(q t:ℝ):ℝ:=t*deriv (deriv v) (c+t*(q-c))
  have hD(q:ℝ):Continuous (D q):=continuous_id.mul (hd₂.comp (by fun_prop))
  have hKint:Integrable (fun _ : ℝ=>K) μ:=continuousOn_const.integrableOn_Icc
  have hc:Continuous (fun q:ℝ=>∫ t,D q t ∂μ):=by
    apply continuous_iff_continuousAt.mpr
    intro q
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ=>K)
    · exact Eventually.of_forall fun x=>(hD x).aestronglyMeasurable
    · apply Eventually.of_forall
      intro x
      filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) 1))] with t ht
      unfold D
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hK (c+t*(x-c)))
    · exact hKint
    · apply ae_of_all _
      intro t
      exact (continuous_const.mul (hd₂.comp (show Continuous (fun q:ℝ=>c+t*(q-c)) by fun_prop))).continuousAt
  exact continuous_const.mul hc

theorem actual_disk_node_factor_continuous (c:ℝ) (v:ℝ→ℝ) (hv:ContDiff ℝ 2 v)
    (hs:HasCompactSupport v):Continuous (actualDiskNodeFactor c v):=
  continuous_iff_continuousAt.mpr fun x=>(actual_disk_node_factor_derivative c v hv hs x).continuousAt

#print axioms BaurAnnulus.actual_disk_node_pos
#print axioms BaurAnnulus.actual_disk_affine_derivative
#print axioms BaurAnnulus.actual_disk_affine_residual
#print axioms BaurAnnulus.actual_disk_factor_identity
#print axioms BaurAnnulus.actual_disk_node_factor_derivative
#print axioms BaurAnnulus.actual_disk_node_factorD_continuous
#print axioms BaurAnnulus.actual_disk_node_factor_continuous
end BaurAnnulus
