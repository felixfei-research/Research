import ASEPActualPalmCloudGraphDynkinMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmRightContinuousFixedAEAllAE {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (X Y:NNReal→Ω→ℝ)
    (hX:∀ᵐa ∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[≥] t) (𝓝 (X t.toNNReal a)))
    (hY:∀ᵐa ∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>Y v.toNNReal a) (𝓝[≥] t) (𝓝 (Y t.toNNReal a)))
    (hEq:∀t:NNReal,∀ᵐa ∂μ,X t a=Y t a):
    ∀ᵐa ∂μ,∀t:NNReal,X t a=Y t a:=by
  have hQ:∀ᵐa ∂μ,∀(N:ℕ) (r:ℚ),X (min (N:NNReal) (r:ℝ).toNNReal) a=Y (min (N:NNReal) (r:ℝ).toNNReal) a:=by
    rw [ae_all_iff]
    intro N
    rw [ae_all_iff]
    intro r
    exact hEq _
  have hN:∀ᵐa ∂μ,∀N:ℕ,X (N:NNReal) a=Y (N:NNReal) a:=by rw [ae_all_iff];intro N;exact hEq _
  filter_upwards [hQ,hN,hX,hY] with a hq hn hx hy
  intro t
  by_contra h
  obtain ⟨N,hN⟩:=exists_nat_ge t
  let D:=fun v a=>X v a-Y v a
  have hd:∀s:ℝ,0≤s→Tendsto (fun v:ℝ=>D v.toNNReal a) (𝓝[≥] s) (𝓝 (D s.toNNReal a)):=fun s hs=>(hx s hs).sub (hy s hs)
  have ht:0 < |D t a| :=abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨s,hs,hS⟩:=(actualPalmDenseMaximalTimesHit D a (N:NNReal) 0 hd).mp ⟨t,hN,ht⟩
  rcases hs with hs|hs
  · obtain ⟨r,rfl⟩:=hs
    change 0 < |X (min (N:NNReal) (r:ℝ).toNNReal) a-Y (min (N:NNReal) (r:ℝ).toNNReal) a| at hS
    rw [hq N r,sub_self,abs_zero] at hS
    exact lt_irrefl _ hS
  · have hs':s.1=(N:NNReal):=congrArg Subtype.val hs
    rw [hs'] at hS
    change 0 < |X (N:NNReal) a-Y (N:NNReal) a| at hS
    rw [hn N,sub_self,abs_zero] at hS
    exact lt_irrefl _ hS

#print axioms actualPalmRightContinuousFixedAEAllAE
end
end ASEPTwoPin
