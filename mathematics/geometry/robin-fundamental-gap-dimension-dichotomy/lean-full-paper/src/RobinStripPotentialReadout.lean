import RobinStripMassEndpointReadout
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1400000
theorem strip_potential_readout (J:Set ℝ) (a b k E:ℝ) (V:Lp ℝ 2 (volume:Measure (Point 2))) (A Q:ℝ→ℝ)
    (hA:∀ᵐ p:ℝ×ℝ ∂(volume:Measure (ℝ×ℝ)),V (stripCoordinates a b p)=A p.1*stripCosCut k p.2)
    {g:ℝ→ℝ} (hg:Measurable g) (hgS:Function.support g⊆J) (hQ:Measurable Q)
    {C l t:ℝ} (hC:0≤C) (hB:∀ x∈Icc l t,|Q x-E|≤C) (hSupp:∀ x∉Icc l t,g x=0) (hgL:MemLp g 2 volume):
    (∫ z,(Q (euclideanX z)-E)*stripTrialMass J a b k g z*V z)=
      stripCosMass k*(∫ x,(Q x-E)*g x*A x) := by
  let f (x:ℝ):=(Q x-E)*g x
  have hf:Measurable f:=(hQ.sub measurable_const).mul hg
  have hF:MemLp f 2 volume:=by
    apply (hgL.const_mul C).mono hf.aestronglyMeasurable
    exact ae_of_all _ fun x=>by
      change ‖(Q x-E)*g x‖≤‖C*g x‖
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hC]
      by_cases hx:x∈Icc l t
      · exact mul_le_mul_of_nonneg_right (hB x hx) (abs_nonneg _)
      · simp [hSupp x hx]
  have hS:Function.support f⊆J:=fun x hx=>hgS (right_ne_zero_of_mul hx)
  have H:=strip_mass_moment_readout J a b k V A hA hf hF hS (strip_cos_smooth k).continuous
  have hEq:(∫ z,(Q (euclideanX z)-E)*stripTrialMass J a b k g z*V z)=
    ∫ z,(limitStrip J a b).indicator (fun z=>f (euclideanX z)*stripCos k (euclideanY z-(a*euclideanX z+b))) z*V z:=by
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by
      change (Q (euclideanX z)-E)*stripTrialMass J a b k g z*V z=(limitStrip J a b).indicator (fun z=>f (euclideanX z)*stripCos k (euclideanY z-(a*euclideanX z+b))) z*V z
      by_cases hz:z∈limitStrip J a b
      · rw [stripTrialMass,indicator_of_mem hz,indicator_of_mem hz]
        unfold f stripCos stripMode
        rw [show euclideanY z-(a*euclideanX z+b)-1/2=euclideanY z-(a*euclideanX z+b+1/2) by ring]
        ring
      · simp [stripTrialMass,hz]
  rw [hEq,H]
  have he:(∫ y in Ioo (0:ℝ) 1,stripCos k y*stripCos k y)=stripCosMass k:=by unfold stripCosMass;apply integral_congr_ae;exact ae_of_all _ fun y=>by ring
  rw [he]
#print axioms strip_potential_readout
end RobinFull
