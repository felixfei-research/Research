import BOActualBlaschkeBoundary
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Literal L² multiplication by one fixed bounded core vector, with
the exact norm estimate in the manuscript's Domain and subsequence
paragraph. The projected Toeplitz action and strong convergence of
d_j Df + Π(φ_j f) follow for both positive and zero regulators on the
same core. No assumed Toeplitz continuity premise. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
namespace BOActual
variable {X:Type*} [MeasurableSpace X] (μ:Measure X)
local notation "L" => Lp ℂ 2 μ
local instance : Fact ((1:ℝ≥0∞)≤2):=⟨by norm_num⟩

theorem actual_L2_product_mem (f g:X→ℂ) (hf:AEStronglyMeasurable f μ) (hg:MemLp g 2 μ)
    (M:ℝ) (hB:∀ᵐ x∂μ,‖f x‖≤M):MemLp (fun x=>g x*f x) 2 μ:=by
  apply hg.of_le_mul (c:=M) (hg.aestronglyMeasurable.mul hf)
  filter_upwards [hB] with x hx
  change ‖g x*f x‖≤M*‖g x‖
  rw [norm_mul,mul_comm ‖g x‖]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem actual_L2_product_norm (f g:X→ℂ) (hf:AEStronglyMeasurable f μ) (hg:MemLp g 2 μ)
    (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖f x‖≤M):
    ‖(actual_L2_product_mem μ f g hf hg M hB).toLp (fun x=>g x*f x)‖≤M*‖hg.toLp g‖ := by
  rw [Lp.norm_toLp,Lp.norm_toLp]
  have hfg:∀ᵐ x∂μ,‖g x*f x‖≤M*‖g x‖:=hB.mono fun x hx=>by
    rw [norm_mul,mul_comm ‖g x‖]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have h:=eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfg (2:ℝ≥0∞)
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM] at h'

def actualBoundedCoreMultiplier (f:X→ℂ) (hf:AEStronglyMeasurable f μ)
    (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖f x‖≤M):L→L[ℂ]L := by
  let G (x:L):L:=(actual_L2_product_mem μ f (fun t=>x t) hf (Lp.memLp x) M hB).toLp (fun t=>x t*f t)
  have hG x: G x=ᵐ[μ] (fun t=>x t*f t):=(actual_L2_product_mem μ f _ hf (Lp.memLp x) M hB).coeFn_toLp
  let A:L→ₗ[ℂ]L:=
    {toFun:=G
     map_add':=fun x y=>by
       apply Lp.ext
       filter_upwards [hG (x+y),hG x,hG y,Lp.coeFn_add x y,Lp.coeFn_add (G x) (G y)] with t h1 h2 h3 h4 h5
       rw [h1,h5,h4]
       change (x t+y t)*f t=G x t+G y t
       rw [h2,h3,add_mul]
     map_smul':=fun c x=>by
       apply Lp.ext
       filter_upwards [hG (c • x),hG x,Lp.coeFn_smul c x,Lp.coeFn_smul c (G x)] with t h1 h2 h3 h4
       change G (c • x) t=(c • G x) t
       rw [h1,h4,h3]
       change (c*x t)*f t=c*G x t
       rw [h2,mul_assoc]}
  exact A.mkContinuous M (fun x=>by
    change ‖G x‖≤M*‖x‖
    simpa only [G,Lp.toLp_coeFn] using actual_L2_product_norm μ f _ hf (Lp.memLp x) M hM hB)

theorem actual_core_multiplier_apply (f:X→ℂ) (hf:AEStronglyMeasurable f μ)
    (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖f x‖≤M)
    (g:X→ℂ) (hg:MemLp g 2 μ):
    actualBoundedCoreMultiplier μ f hf M hM hB (hg.toLp g)=
      (actual_L2_product_mem μ f g hf hg M hB).toLp (fun x=>g x*f x) := by
  apply Lp.ext
  unfold actualBoundedCoreMultiplier
  filter_upwards [(actual_L2_product_mem μ f g hf hg M hB).coeFn_toLp,hg.coeFn_toLp,
    (actual_L2_product_mem μ f _ hf (Lp.memLp (hg.toLp g)) M hB).coeFn_toLp] with t h1 h2 h3
  change ((actual_L2_product_mem μ f _ hf (Lp.memLp (hg.toLp g)) M hB).toLp (fun x=>(hg.toLp g) x*f x)) t= _
  rw [h3,h1,h2]

theorem actual_core_multiplier_opNorm (f:X→ℂ) (hf:AEStronglyMeasurable f μ)
    (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖f x‖≤M):
    ‖actualBoundedCoreMultiplier μ f hf M hM hB‖≤M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  have he:=actual_core_multiplier_apply μ f hf M hM hB (fun t=>x t) (Lp.memLp x)
  rw [Lp.toLp_coeFn] at he
  rw [he]
  simpa only [Lp.toLp_coeFn] using actual_L2_product_norm μ f _ hf (Lp.memLp x) M hM hB

theorem actual_toeplitz_regulators_core_strong {ι:Type*} (l:Filter ι)
    (K:Submodule ℂ L) [CompleteSpace K]
    (f:X→ℂ) (hf:AEStronglyMeasurable f μ) (M:ℝ) (hM:0≤M) (hB:∀ᵐ x∂μ,‖f x‖≤M)
    (Df:K) (d:ι→ℂ) (φ:ι→L) (ψ:L)
    (hd:Tendsto d l (𝓝 0)) (hφ:Tendsto φ l (𝓝 ψ)):
    Tendsto (fun j=>d j • Df + K.orthogonalProjection (actualBoundedCoreMultiplier μ f hf M hM hB (φ j))) l
      (𝓝 (K.orthogonalProjection (actualBoundedCoreMultiplier μ f hf M hM hB ψ))) := by
  have hMap:=K.orthogonalProjection.continuous.tendsto (actualBoundedCoreMultiplier μ f hf M hM hB ψ) |>.comp
    ((actualBoundedCoreMultiplier μ f hf M hM hB).continuous.tendsto ψ |>.comp hφ)
  simpa only [zero_smul,zero_add] using (hd.smul (tendsto_const_nhds (x:=Df))).add hMap

#print axioms BOActual.actual_L2_product_mem
#print axioms BOActual.actual_L2_product_norm
#print axioms BOActual.actualBoundedCoreMultiplier
#print axioms BOActual.actual_core_multiplier_apply
#print axioms BOActual.actual_core_multiplier_opNorm
#print axioms BOActual.actual_toeplitz_regulators_core_strong
end BOActual
