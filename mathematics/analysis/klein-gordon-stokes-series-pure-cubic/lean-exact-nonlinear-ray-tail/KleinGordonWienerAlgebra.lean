import KleinGordonVolterraStep

open scoped ENNReal NNReal
open Finset Filter
namespace KGActual

local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

theorem toWiener_single (n : ℤ) (z : ℂ) : toWiener (AddMonoidAlgebra.single n z)=lp.single (1:ℝ≥0∞) n z := by
  ext k
  simp [toWiener_apply,Pi.single_apply,AddMonoidAlgebra.single_apply,eq_comm]

theorem denseRange_toWiener : DenseRange toWiener := by
  intro p
  have h := lp.hasSum_single (p:=(1:ℝ≥0∞)) (by simp) p
  apply mem_closure_of_tendsto h
  apply Eventually.of_forall
  intro s
  refine ⟨∑ n∈s,AddMonoidAlgebra.single n (p n),?_⟩
  rw [toWiener_sum]
  exact Finset.sum_congr rfl (fun n _=>toWiener_single n (p n))

theorem wienerConvolution_continuous : Continuous (fun p : Wiener×Wiener=>wienerConvolution p.1 p.2) :=
  (wienerConvolutionCLM.continuous.comp continuous_fst).clm_apply continuous_snd

/-- The genuine continuous Wiener product is an associative and commutative
extension of finite Laurent multiplication, by density of finite Fourier sums. -/
theorem wienerConvolution_assoc (p q r : Wiener) :
    wienerConvolution (wienerConvolution p q) r=wienerConvolution p (wienerConvolution q r) := by
  refine DenseRange.induction_on₃ denseRange_toWiener ?_ ?_ p q r
  · apply isClosed_eq
    · exact wienerConvolution_continuous.comp ((wienerConvolution_continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
    · exact wienerConvolution_continuous.comp (continuous_fst.prodMk (wienerConvolution_continuous.comp continuous_snd))
  · intro a b c
    rw [wienerConvolution_finite,wienerConvolution_finite,wienerConvolution_finite,wienerConvolution_finite,mul_assoc]

theorem wienerConvolution_comm (p q : Wiener) : wienerConvolution p q=wienerConvolution q p := by
  refine DenseRange.induction_on₂ denseRange_toWiener ?_ ?_ p q
  · apply isClosed_eq wienerConvolution_continuous
    exact wienerConvolution_continuous.comp (continuous_snd.prodMk continuous_fst)
  · intro a b
    rw [wienerConvolution_finite,wienerConvolution_finite,mul_comm]

theorem wienerConvolution_zero_left (p : Wiener) : wienerConvolution 0 p=0 := by
  change wienerConvolutionCLM 0 p=0
  rw [map_zero,ContinuousLinearMap.zero_apply]

theorem wienerConvolution_zero_right (p : Wiener) : wienerConvolution p 0=0 := by
  change wienerConvolutionCLM p 0=0
  rw [map_zero]

end KGActual

#print axioms KGActual.wienerConvolution_assoc
#print axioms KGActual.wienerConvolution_comm
