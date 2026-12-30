import ASEPGenericJ1CadlagSeparable
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1HorizonPad (N:ℕ)(x:Fin N→ASEPJ1CadlagPath):ASEPJ1HorizonFamily:=⟨fun n=>if h:n<N then x ⟨n,h⟩ else asepJ1HorizonZero⟩
theorem asepJ1HorizonPadLipschitz (N:ℕ):LipschitzWith 2 (asepJ1HorizonPad N):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change asepJ1HorizonDist _ _≤_
  unfold asepJ1HorizonDist
  have hs:Summable (fun n=>asepJ1HorizonWeight n*dist x y):=asepJ1HorizonWeightSummable.mul_right _
  calc
    _≤∑'n:ℕ,asepJ1HorizonWeight n*dist x y:=by
      apply Summable.tsum_le_tsum _ (asepJ1HorizonDistSummable _ _) hs
      intro n
      apply mul_le_mul_of_nonneg_left _ (asepJ1HorizonWeightPos n).le
      unfold asepJ1HorizonPad
      by_cases h:n<N
      · simpa [h] using dist_le_pi_dist x y ⟨n,h⟩
      · simp [h,dist_nonneg]
    _=_:=by
      rw [tsum_mul_right]
      unfold asepJ1HorizonWeight
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
def asepJ1HorizonFinite (N:ℕ)(x:ASEPJ1HorizonFamily)(n:Fin N):ASEPJ1CadlagPath:=x.path n.val
theorem asepJ1HorizonPadFinite (N:ℕ)(x:ASEPJ1HorizonFamily):asepJ1HorizonPad N (asepJ1HorizonFinite N x)=asepJ1HorizonTruncate N x:=by
  congr 1
theorem asepJ1HorizonTruncateLimit (x:ASEPJ1HorizonFamily):Tendsto (fun n=>asepJ1HorizonTruncate n x) atTop (𝓝 x):=by
  have H:Tendsto (fun n:ℕ=>2*asepJ1HorizonWeight n) atTop (𝓝 0):=by
    unfold asepJ1HorizonWeight
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num: (1/2:ℝ)<1)).const_mul 2
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [H.eventually (gt_mem_nhds he)] with n hn
  exact (asepJ1HorizonTruncationBound n x).trans_lt hn
theorem asepJ1HorizonFamilyMeasurableOfCoordinates {Ω:Type*}[MeasurableSpace Ω](x:Ω→ASEPJ1HorizonFamily)
    (h:∀n,Measurable (fun a=>(x a).path n)):Measurable x:=by
  apply measurable_of_tendsto_metrizable (f:=fun n a=>asepJ1HorizonTruncate n (x a))
  · intro n
    simp_rw [←asepJ1HorizonPadFinite]
    exact (asepJ1HorizonPadLipschitz n).continuous.measurable.comp (measurable_pi_lambda _ fun i=>h i.val)
  · rw [tendsto_pi_nhds]
    exact fun a=>asepJ1HorizonTruncateLimit (x a)
theorem asepJ1HorizonFamilyMeasurableIff {Ω:Type*}[MeasurableSpace Ω](x:Ω→ASEPJ1HorizonFamily):
    Measurable x↔∀n,Measurable (fun a=>(x a).path n):=
  ⟨fun h n=>(asepJ1HorizonCoordinateLipschitz n).continuous.measurable.comp h,asepJ1HorizonFamilyMeasurableOfCoordinates x⟩
#print axioms asepJ1HorizonPadLipschitz
#print axioms asepJ1HorizonPadFinite
#print axioms asepJ1HorizonTruncateLimit
#print axioms asepJ1HorizonFamilyMeasurableOfCoordinates
#print axioms asepJ1HorizonFamilyMeasurableIff
end
end ASEPTwoPin
