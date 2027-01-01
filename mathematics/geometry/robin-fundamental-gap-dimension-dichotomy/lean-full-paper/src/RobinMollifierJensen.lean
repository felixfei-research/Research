import RobinMollifier
import EndoRectMassCompact

noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace RobinFull
variable (dim : ℕ)

/-- Jensen's quadratic inequality for the normalized physical bump,
independent of any Sobolev regularity of the function. -/
theorem robin_mollifier_jensen (ε : ℝ) (hε : 0<ε) (f : (Point dim)→ℝ)
    (hf : MemLp f 2 volume) (x : (Point dim)) :
    (robinMollify dim ε hε f x)^2≤robinMollify dim ε hε (fun z=>(f z)^2) x := by
  let k:=robinMollKernel dim ε hε
  let c:=robinMollify dim ε hε f x
  have hk : Integrable k := (robinMollBump dim ε hε).integrable_normed
  have hf1:=robin_mollify_integrand dim ε hε f (hf.locallyIntegrable (by norm_num)) x
  have hf2:=robin_mollify_integrand dim ε hε (fun z=>(f z)^2) hf.integrable_sq.locallyIntegrable x
  have ha : Integrable (fun t=>k t*(f (x-t))^2) := hf2
  have hb : Integrable (fun t=>2*c*(k t*f (x-t))) := hf1.const_mul _
  have hc : Integrable (fun t=>c^2*k t) := hk.const_mul _
  have hpos : 0≤∫ t,k t*(f (x-t)-c)^2 := integral_nonneg
    (fun t=>mul_nonneg (robin_moll_kernel_nonneg dim ε hε t) (sq_nonneg _))
  have he : (fun t=>k t*(f (x-t)-c)^2)=fun t=>k t*(f (x-t))^2-2*c*(k t*f (x-t))+c^2*k t := by
    funext t;ring
  rw [he] at hpos
  have hA : Integrable (fun t=>k t*(f (x-t))^2-2*c*(k t*f (x-t))) := ha.sub hb
  rw [integral_add hA hc,integral_sub ha hb,integral_const_mul,integral_const_mul] at hpos
  have h1 : (∫ t,k t*f (x-t))=c := rfl
  have h2 : (∫ t,k t)=1 := robin_moll_kernel_integral dim ε hε
  rw [h1,h2,mul_one] at hpos
  change c^2≤∫ t,k t*(f (x-t))^2
  nlinarith

theorem robin_mollify_memLp (ε : ℝ) (hε : 0<ε) (f : (Point dim)→ℝ) (hf : MemLp f 2 volume) :
    MemLp (robinMollify dim ε hε f) 2 volume := by
  have hk : Integrable (robinMollKernel dim ε hε) := (robinMollBump dim ε hε).integrable_normed
  have hg : Integrable (robinMollify dim ε hε (fun z=>(f z)^2)) :=
    hk.integrable_convolution (lsmul ℝ ℝ) hf.integrable_sq
  have hc := (robin_mollify_smooth dim ε hε f hf).continuous
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  apply hg.mono (hc.pow 2).aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (robin_mollifier_jensen dim ε hε f hf x).trans (le_abs_self _)

theorem robin_mollify_norm_bound (ε : ℝ) (hε : 0<ε) (f : (Point dim)→ℝ) (hf : MemLp f 2 volume) :
    ‖(robin_mollify_memLp dim ε hε f hf).toLp (robinMollify dim ε hε f)‖≤‖hf.toLp f‖ := by
  have hk : Integrable (robinMollKernel dim ε hε) := (robinMollBump dim ε hε).integrable_normed
  have hg : Integrable (robinMollify dim ε hε (fun z=>(f z)^2)) :=
    hk.integrable_convolution (lsmul ℝ ℝ) hf.integrable_sq
  have H:=integral_mono (robin_mollify_memLp dim ε hε f hf).integrable_sq hg (robin_mollifier_jensen dim ε hε f hf)
  have he : (∫ z,robinMollify dim ε hε (fun z=>(f z)^2) z)=∫ z,(f z)^2 := by
    unfold robinMollify
    rw [integral_convolution _ hk hf.integrable_sq,robin_moll_kernel_integral dim ε hε]
    simp
  rw [he,←EndoConnected.endo_memLp_norm_sq (robin_mollify_memLp dim ε hε f hf),
    ←EndoConnected.endo_memLp_norm_sq hf] at H
  exact le_of_sq_le_sq H (norm_nonneg _)

#print axioms robin_mollifier_jensen
#print axioms robin_mollify_memLp
#print axioms robin_mollify_norm_bound
end RobinFull
