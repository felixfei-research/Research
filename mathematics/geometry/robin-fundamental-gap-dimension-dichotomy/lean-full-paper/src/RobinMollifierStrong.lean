import RobinMollifierJensen
import SteklovL2FatouStrong

noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace RobinFull
variable (dim : ℕ)

def robinMollRadius (ε : ℝ) (n : ℕ) : ℝ := ε/((n:ℝ)+1)
theorem robin_moll_radius_pos {ε : ℝ} (hε : 0<ε) (n : ℕ) : 0<robinMollRadius ε n := by
  unfold robinMollRadius; positivity
theorem robin_moll_radius_le {ε : ℝ} (hε : 0<ε) (n : ℕ) : robinMollRadius ε n≤ε := by
  unfold robinMollRadius
  exact div_le_self hε.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem robin_moll_radius_tendsto (ε : ℝ) : Tendsto (robinMollRadius ε) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ=>ε/((n:ℝ)+1)) atTop (𝓝 0)
  simpa [div_eq_mul_inv,one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε

theorem robin_mollify_ae (ε : ℝ) (hε : 0<ε) (f : (Point dim)→ℝ) (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume,Tendsto (fun n=>robinMollify dim (robinMollRadius ε n)
      (robin_moll_radius_pos hε n) f x) atTop (𝓝 (f x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (K:=2) (φ:=fun n=>robinMollBump dim (robinMollRadius ε n) (robin_moll_radius_pos hε n)) ?_ ?_
    (hf.locallyIntegrable (by norm_num))
  · exact robin_moll_radius_tendsto ε
  · apply Eventually.of_forall
    intro n
    change robinMollRadius ε n≤2*(robinMollRadius ε n/2)
    ring_nf
    exact le_rfl

theorem robin_mollify_strong (ε : ℝ) (hε : 0<ε) (f : (Point dim)→ℝ) (hf : MemLp f 2 volume) :
    Tendsto (fun n=>(robin_mollify_memLp dim (robinMollRadius ε n) (robin_moll_radius_pos hε n) f hf).toLp
      (robinMollify dim (robinMollRadius ε n) (robin_moll_radius_pos hε n) f)) atTop (𝓝 (hf.toLp f)) :=
  SharpSteklov.steklov_L2_ae_contract_strong volume f _ hf
    (fun n=>robin_mollify_memLp dim _ _ _ hf) (robin_mollify_ae dim ε hε f hf)
    (fun n=>robin_mollify_norm_bound dim _ _ f hf)

#print axioms robin_mollify_ae
#print axioms robin_mollify_strong
end RobinFull
