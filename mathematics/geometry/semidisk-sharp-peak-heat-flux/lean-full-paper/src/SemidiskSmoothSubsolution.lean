import SemidiskPhysicalMollifier
import SemidiskGlobalSubsolution
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff Convolution
namespace SemidiskPhysical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

theorem smoothConvolution_helmholtz {K f:Point→ℝ} (hK:ContDiff ℝ ∞ K) (hc:HasCompactSupport K)
    (hf:LocallyIntegrable f volume) (x:Point) (lam:ℝ) :
    planarLaplacian (smoothConvolution K f) x+lam*smoothConvolution K f x=
      ∫ y,f y*(planarLaplacian (fun z=>K (x-z)) y+lam*K (x-y)) := by
  rw [smoothConvolution_lap hK hc hf,smoothConvolution_apply]
  simp_rw [reflect_test_lap hK]
  have h1(i:Fin 2):Integrable (fun y=>f y*fderiv ℝ (fun z=>fderiv ℝ K z (axis i)) (x-y) (axis i)) :=
    ((hc.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis i)).convolutionExists_right (lsmul ℝ ℝ) hf
      (contDiff_partial (contDiff_partial hK i) i).continuous x
  have h2:Integrable (fun y=>f y*K (x-y)):=hc.convolutionExists_right (lsmul ℝ ℝ) hf hK.continuous x
  have hA:Integrable (fun y=>f y*planarLaplacian K (x-y)) := by
    simp only [planarLaplacian,Finset.mul_sum]
    exact integrable_finset_sum _ (fun i _=>h1 i)
  have hB:Integrable (fun y=>f y*(lam*K (x-y))) := by
    convert h2.const_mul lam using 1 <;> funext y <;> ring
  simp only [mul_add]
  rw [integral_add hA hB,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  ring

theorem mollify_nonneg {f:Point→ℝ} (hf:∀ᵐ z ∂(volume:Measure Point),0≤f z)
    (ε:ℝ) (hε:0<ε) (x:Point) : 0≤mollify ε hε f x := by
  rw [mollify,smoothConvolution_apply]
  apply integral_nonneg_of_ae
  filter_upwards [hf] with y hy
  exact mul_nonneg hy (mollKernel_nonneg ε hε _)

theorem mollify_ground_smooth {Ω:Set Point} (u:H10 Ω) (ε:ℝ) (hε:0<ε) :
    ContDiff ℝ ∞ (mollify ε hε (mass Ω u)) :=
  smoothConvolution_smooth (mollKernel_smooth ε hε) (mollKernel_compact ε hε) ((Lp.memLp (mass Ω u)).locallyIntegrable (by norm_num))

theorem mollify_ground_subsolution {Ω:Set Point} (u:H10 Ω) (hu:WeakGround u)
    (ε:ℝ) (hε:0<ε) (x:Point) :
    0≤planarLaplacian (mollify ε hε (mass Ω u)) x+firstLambda Ω*mollify ε hε (mass Ω u) x := by
  unfold mollify
  rw [smoothConvolution_helmholtz (mollKernel_smooth ε hε) (mollKernel_compact ε hε)
    ((Lp.memLp (mass Ω u)).locallyIntegrable (by norm_num))]
  exact ground_global_subsolution u hu _ (reflect_test_smooth (mollKernel_smooth ε hε) x)
    (reflect_test_support (mollKernel_compact ε hε) x) (fun y=>mollKernel_nonneg ε hε _)

theorem mollify_ground_solution {Ω:Set Point} (u:H10 Ω) (hu:WeakGround u)
    (ε:ℝ) (hε:0<ε) (x:Point) (hs:closedBall x ε⊆Ω) :
    planarLaplacian (mollify ε hε (mass Ω u)) x+firstLambda Ω*mollify ε hε (mass Ω u) x=0 := by
  unfold mollify
  rw [smoothConvolution_helmholtz (mollKernel_smooth ε hε) (mollKernel_compact ε hε)
    ((Lp.memLp (mass Ω u)).locallyIntegrable (by norm_num))]
  exact weakGround_distribution u hu _ (reflect_test_smooth (mollKernel_smooth ε hε) x)
    (reflect_test_support (mollKernel_compact ε hε) x) ((reflect_test_tsupport (mollKernel_tsupport ε hε) x).trans hs)

theorem mollify_ae_limit (f:Point→ℝ) (hf:MemLp f 2 volume) :
    ∀ᵐ z ∂(volume:Measure Point),Tendsto (fun n=>mollify (absDelta n) (absDelta_pos n) f z)
      atTop (𝓝 (f z)) := by
  have H:=ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (K:=2) (φ:=fun n=>mollBump (absDelta n) (absDelta_pos n)) absDelta_tendsto
    (Eventually.of_forall (fun n=>show absDelta n≤2*(absDelta n/2) by ring_nf;exact le_rfl))
    (hf.locallyIntegrable (by norm_num))
  filter_upwards [H] with z hz
  have he(n:ℕ):mollify (absDelta n) (absDelta_pos n) f z =
    (mollKernel (absDelta n) (absDelta_pos n) ⋆[lsmul ℝ ℝ,volume] f) z := by
    unfold mollify smoothConvolution
    rw [convolution_eq_swap]
    change (∫ y,f (z-y)*mollKernel (absDelta n) (absDelta_pos n) y)=∫ y,mollKernel (absDelta n) (absDelta_pos n) y*f (z-y)
    congr 1;funext y;ring
  simp_rw [he]
  exact hz

#print axioms smoothConvolution_helmholtz
#print axioms mollify_ground_subsolution
#print axioms mollify_ground_solution
#print axioms mollify_ae_limit
end SemidiskPhysical
