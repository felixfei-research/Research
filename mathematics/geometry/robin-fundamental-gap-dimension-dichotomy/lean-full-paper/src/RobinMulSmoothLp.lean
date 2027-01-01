import RobinBulkMultiplier
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {X : Type*} [MeasurableSpace X]
theorem robin_mul_toLp (m : Measure X) (c : X→ℝ) (hc : AEStronglyMeasurable c m) (C : ℝ) (hC : 0≤C)
    (h : ∀ᵐ z ∂m,|c z|≤C) {f g : X→ℝ} (hf : MemLp f 2 m) (hg : MemLp g 2 m)
    (he : (fun z=>c z*f z)=ᵐ[m]g) :
    robinMulCLM m c hc C hC h (hf.toLp f)=hg.toLp g := by
  apply Lp.ext
  filter_upwards [robin_mul_ae m c hc C hC h (hf.toLp f),hf.coeFn_toLp,hg.coeFn_toLp,he] with z h1 h2 h3 h4
  exact h1.trans ((congrArg (fun t=>c z*t) h2).trans (h4.trans h3.symm))

theorem robin_mul_add_toLp (m : Measure X) {f g h : X→ℝ} (hf : MemLp f 2 m) (hg : MemLp g 2 m)
    (hh : MemLp h 2 m) (he : (fun z=>f z+g z)=ᵐ[m]h) :
    hf.toLp f+hg.toLp g=hh.toLp h := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (hf.toLp f) (hg.toLp g),hf.coeFn_toLp,hg.coeFn_toLp,hh.coeFn_toLp,he] with z h1 h2 h3 h4 h5
  rw [h1,Pi.add_apply,h2,h3,h4,h5]
#print axioms robin_mul_toLp
#print axioms robin_mul_add_toLp
end RobinFull
