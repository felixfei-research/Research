import ASEP1DLineCylinderCopies
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
def lineCylinderCopyAverage (F:LineCylinderSpace) (V:Finset ℤ) (R n:ℕ):LineCylinderSpace:=
  (n:ℝ)⁻¹ • ∑i∈Finset.range n,lineCylinderCopy F V R i
theorem lineCylinderCopy_mean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (V:Finset ℤ) (R i:ℕ):
    (∫η,(lineCylinderCopy F V R i).1 η∂palmMeasure ρ hρ hρ1)=∫η,F.1 η∂palmMeasure ρ hρ hρ1:=by
  change (∫η,F.1 (η∘lineSwapWord (lineCopyShift R i) V.toList)∂palmMeasure ρ hρ hρ1)=_
  rw [←integral_map (linePermutation_measurable _).aemeasurable F.2.1.aestronglyMeasurable,linePermutation_preservesPalm ρ hρ hρ1]
theorem lineCylinderCopyAverage_normSq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:LineCylinderSpace) (V:Finset ℤ)
    (hF:orderCylinderSupport V F.1) (R:ℕ) (hV:∀x∈V,|x|≤(R:ℤ))
    (C:ℝ) (hC:0≤C) (hBd:∀η,|F.1 η|≤C) (hMean:(∫η,F.1 η∂palmMeasure ρ hρ hρ1)=0)
    (n:ℕ) (hn:0<n):
    ‖lineCylinderToLp ρ hρ hρ1 (lineCylinderCopyAverage F V R n)‖^2≤C^2/n:=by
  let μ:=palmMeasure ρ hρ hρ1
  let X:=fun i:ℕ=>(lineCylinderCopy F V R i).1
  have hX(i:ℕ):Measurable (X i):=(lineCylinderCopy F V R i).2.1
  have hB(i:ℕ)(η:ℤ→Bool):|X i η|≤C:=hBd _
  have hM(i:ℕ):(∫η,X i η∂μ)=0:=(lineCylinderCopy_mean ρ hρ hρ1 F V R i).trans hMean
  have hCross(i j:ℕ)(h:¬(j ≤ i+0 ∧ i ≤ j+0)):(∫η,X i η*X j η∂μ)=0:=by
    have hij:i≠j:=by omega
    have H:=lineCylinder_disjointIndep ρ hρ hρ1 _ _ (lineCopyShift_disjoint V R hV i j hij) _ _ (hX i) (hX j)
      (lineCylinderCopy_support F V hF R hV i) (lineCylinderCopy_support F V hF R hV j)
    rw [indepFun_integral_mul_real μ _ _ (hX i) (hX j) H,hM,hM,mul_zero]
  have H:=finiteDependenceRange_variance μ X hX C hC hB 0 hCross n
  norm_num at H
  rw [lineCylinderLp_normSq]
  have he:(fun η=>(lineCylinderCopyAverage F V R n).1 η^2)=fun η=>(n:ℝ)⁻¹^2*(∑i∈Finset.range n,X i η)^2:=by
    funext η
    simp [lineCylinderCopyAverage,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,mul_pow,X]
  rw [he,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans
  have hnr:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  field_simp
  <;> ring_nf
  <;> linarith
#print axioms lineCylinderCopy_mean
#print axioms lineCylinderCopyAverage_normSq
end
end ASEP1D
