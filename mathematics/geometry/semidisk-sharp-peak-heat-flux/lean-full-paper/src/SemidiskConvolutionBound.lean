import SemidiskRadialReadout
import SemidiskMollifyEnergy
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

theorem smoothConvolution_bound {K f:Point→ℝ} (hK:ContDiff ℝ ∞ K) (hc:HasCompactSupport K)
    (hf:MemLp f 2 volume) (x:Point) :
    |smoothConvolution K f x|≤‖hf.toLp f‖*‖(hK.continuous.memLp_of_hasCompactSupport hc : MemLp K 2 volume).toLp K‖ := by
  let h0:MemLp K 2 (volume:Measure Point):=hK.continuous.memLp_of_hasCompactSupport hc
  let ht:MemLp (fun y=>K (x-y)) 2 (volume:Measure Point):=
    (reflect_test_smooth hK x).continuous.memLp_of_hasCompactSupport (reflect_test_support hc x)
  let a:=hf.toLp f
  let b:=ht.toLp (fun y=>K (x-y))
  have hE:smoothConvolution K f x=⟪b,a⟫_ℝ := by
    rw [smoothConvolution_apply,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,ht.coeFn_toLp] with y hy hb
    change a y=_ at hy
    change b y=_ at hb
    rw [hy,hb];rfl
  have hn:‖b‖=‖h0.toLp K‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖ht.toLp _‖^2=‖h0.toLp _‖^2
    rw [endo_memLp_norm_sq ht,endo_memLp_norm_sq h0]
    exact integral_sub_left_eq_self (fun z=>K z^2) volume x
  rw [hE,←Real.norm_eq_abs]
  exact (norm_inner_le_norm b a).trans_eq (by rw [hn,mul_comm])

theorem radial_uniform_readout {f:Point→ℝ} (hf:ContDiff ℝ ∞ f) (hLp:MemLp f 2 volume) {k R:ℝ}
    (hk:0≤k) (hR:0<R) (hs:k*R≤1)
    (hP:∀ z,0≤planarLaplacian f z+k^2*f z) (x:Point) :
    f x≤‖hLp.toLp f‖*‖((radialKernel_smooth R).continuous.memLp_of_hasCompactSupport (radialKernel_compact hR) :
      MemLp (radialKernel R) 2 volume).toLp (radialKernel R)‖/radialFactor k R := by
  have h1:=radial_readout_lower hf x hk hR hs (fun r hr θ=>hP _)
  have h2:=smoothConvolution_bound (radialKernel_smooth R) (radialKernel_compact hR) hLp x
  apply (le_div_iff₀ (radialFactor_pos hk hR hs)).mpr
  rw [mul_comm (f x)]
  exact h1.trans ((le_abs_self _).trans h2)

#print axioms smoothConvolution_bound
#print axioms radial_uniform_readout
end SemidiskPhysical
