import SemidiskPhysicalMollifier
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff Convolution
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem mollify_flip (ε:ℝ) (hε:0<ε) (f:Point→ℝ) (x:Point) :
    mollify ε hε f x=(mollKernel ε hε ⋆[lsmul ℝ ℝ,volume] f) x := by
  unfold mollify smoothConvolution
  rw [convolution_eq_swap]
  change (∫ y,f (x-y)*mollKernel ε hε y)=∫ y,mollKernel ε hε y*f (x-y)
  congr 1;funext y;ring

theorem mollify_integrand (ε:ℝ) (hε:0<ε) (f:Point→ℝ) (hf:LocallyIntegrable f volume) (x:Point) :
    Integrable (fun t=>mollKernel ε hε t*f (x-t)) :=
  (mollKernel_compact ε hε).convolutionExists_left (lsmul ℝ ℝ) (mollKernel_smooth ε hε).continuous hf x

theorem mollify_jensen (ε : ℝ) (hε : 0<ε) (f : Point→ℝ)
    (hf : MemLp f 2 volume) (x : Point) :
    (mollify ε hε f x)^2≤mollify ε hε (fun z=>(f z)^2) x := by
  let k:=mollKernel ε hε
  let c:=mollify ε hε f x
  have hk : Integrable k := (mollBump ε hε).integrable_normed
  have hf1:=mollify_integrand ε hε f (hf.locallyIntegrable (by norm_num)) x
  have hf2:=mollify_integrand ε hε (fun z=>(f z)^2) hf.integrable_sq.locallyIntegrable x
  have ha : Integrable (fun t=>k t*(f (x-t))^2) := hf2
  have hb : Integrable (fun t=>2*c*(k t*f (x-t))) := hf1.const_mul _
  have hc : Integrable (fun t=>c^2*k t) := hk.const_mul _
  have hpos : 0≤∫ t,k t*(f (x-t)-c)^2 := integral_nonneg
    (fun t=>mul_nonneg (mollKernel_nonneg ε hε t) (sq_nonneg _))
  have he : (fun t=>k t*(f (x-t)-c)^2)=fun t=>k t*(f (x-t))^2-2*c*(k t*f (x-t))+c^2*k t := by
    funext t;ring
  rw [he] at hpos
  have hA : Integrable (fun t=>k t*(f (x-t))^2-2*c*(k t*f (x-t))) := ha.sub hb
  rw [integral_add hA hc,integral_sub ha hb,integral_const_mul,integral_const_mul] at hpos
  have h1 : (∫ t,k t*f (x-t))=c := (mollify_flip ε hε f x).symm
  have h2 : (∫ t,k t)=1 := mollKernel_integral ε hε
  rw [h1,h2,mul_one] at hpos
  rw [mollify_flip ε hε (fun z=>f z^2) x]
  change c^2≤∫ t,k t*(f (x-t))^2
  nlinarith

theorem mollify_memLp (ε : ℝ) (hε : 0<ε) (f : Point→ℝ) (hf : MemLp f 2 volume) :
    MemLp (mollify ε hε f) 2 volume := by
  have hk : Integrable (mollKernel ε hε) := (mollBump ε hε).integrable_normed
  have hg : Integrable (mollify ε hε (fun z=>(f z)^2)) := by
    rw [show mollify ε hε (fun z=>f z^2)=(mollKernel ε hε ⋆[lsmul ℝ ℝ,volume] (fun z=>f z^2)) from funext (mollify_flip ε hε _)]
    exact hk.integrable_convolution (lsmul ℝ ℝ) hf.integrable_sq
  have hc := (smoothConvolution_smooth (mollKernel_smooth ε hε) (mollKernel_compact ε hε) (hf.locallyIntegrable (by norm_num))).continuous
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
  apply hg.mono (hc.pow 2).aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (mollify_jensen ε hε f hf x).trans (le_abs_self _)

theorem mollify_norm_bound (ε : ℝ) (hε : 0<ε) (f : Point→ℝ) (hf : MemLp f 2 volume) :
    ‖(mollify_memLp ε hε f hf).toLp (mollify ε hε f)‖≤‖hf.toLp f‖ := by
  have hk : Integrable (mollKernel ε hε) := (mollBump ε hε).integrable_normed
  have hg : Integrable (mollify ε hε (fun z=>(f z)^2)) := by
    rw [show mollify ε hε (fun z=>f z^2)=(mollKernel ε hε ⋆[lsmul ℝ ℝ,volume] (fun z=>f z^2)) from funext (mollify_flip ε hε _)]
    exact hk.integrable_convolution (lsmul ℝ ℝ) hf.integrable_sq
  have H:=integral_mono (mollify_memLp ε hε f hf).integrable_sq hg (mollify_jensen ε hε f hf)
  have he : (∫ z,mollify ε hε (fun z=>(f z)^2) z)=∫ z,(f z)^2 := by
    simp_rw [mollify_flip]
    rw [integral_convolution _ hk hf.integrable_sq,mollKernel_integral ε hε]
    simp
  rw [he,←endo_memLp_norm_sq (mollify_memLp ε hε f hf),←endo_memLp_norm_sq hf] at H
  exact le_of_sq_le_sq H (norm_nonneg _)

#print axioms mollify_jensen
#print axioms mollify_memLp
#print axioms mollify_norm_bound
end SemidiskPhysical
