import SteklovL2FatouStrong

noncomputable section
open Set Metric MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal Pointwise Topology NNReal ContDiff Convolution
namespace SharpSteklov

def steklovMollRadius (ε : ℝ) (n : ℕ) : ℝ := ε/((n:ℝ)+1)
theorem steklov_moll_radius_pos {ε : ℝ} (hε : 0<ε) (n : ℕ) : 0<steklovMollRadius ε n := by
  unfold steklovMollRadius; positivity
theorem steklov_moll_radius_le {ε : ℝ} (hε : 0<ε) (n : ℕ) : steklovMollRadius ε n≤ε := by
  unfold steklovMollRadius
  exact div_le_self hε.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])

theorem steklov_moll_radius_tendsto (ε : ℝ) : Tendsto (steklovMollRadius ε) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ=>ε/((n:ℝ)+1)) atTop (𝓝 0)
  simpa [div_eq_mul_inv,one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε

theorem steklov_mollify_ae (ε : ℝ) (hε : 0<ε) (f : Plane→ℝ) (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume,Tendsto (fun n=>steklovMollify (steklovMollRadius ε n)
      (steklov_moll_radius_pos hε n) f x) atTop (𝓝 (f x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (K:=2) (φ:=fun n=>steklovMollBump (steklovMollRadius ε n) (steklov_moll_radius_pos hε n)) ?_ ?_
    (hf.locallyIntegrable (by norm_num))
  · exact steklov_moll_radius_tendsto ε
  · apply Eventually.of_forall
    intro n
    change steklovMollRadius ε n≤2*(steklovMollRadius ε n/2)
    ring_nf
    exact le_rfl

theorem steklov_mollify_strong (ε : ℝ) (hε : 0<ε) (f : Plane→ℝ) (hf : MemLp f 2 volume) :
    Tendsto (fun n=>(steklov_mollify_memLp (steklovMollRadius ε n) (steklov_moll_radius_pos hε n) f hf).toLp
      (steklovMollify (steklovMollRadius ε n) (steklov_moll_radius_pos hε n) f)) atTop (𝓝 (hf.toLp f)) :=
  steklov_L2_ae_contract_strong volume f _ hf
    (fun n=>steklov_mollify_memLp _ _ _ hf) (steklov_mollify_ae ε hε f hf)
    (fun n=>steklov_mollify_norm_bound _ _ f hf)

#print axioms steklov_mollify_ae
#print axioms steklov_mollify_strong
end SharpSteklov
