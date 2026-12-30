import ASEPGenericJ1HorizonFamilyMeasurable
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepJ1HorizonFiniteMeasurable (N:ℕ):Measurable (asepJ1HorizonFinite N):=
  measurable_pi_lambda _ (fun i=>(asepJ1HorizonCoordinateLipschitz i.val).continuous.measurable)
theorem asepJ1HorizonTruncateMeasurable (N:ℕ):Measurable (asepJ1HorizonTruncate N):=by
  change Measurable ((asepJ1HorizonPad N)∘(asepJ1HorizonFinite N))
  exact (asepJ1HorizonPadLipschitz N).continuous.measurable.comp (asepJ1HorizonFiniteMeasurable N)
theorem asepJ1HorizonWeakFromFinite {ι:Type*}(l:Filter ι)(μ:ι→ProbabilityMeasure ASEPJ1HorizonFamily)(ν:ProbabilityMeasure ASEPJ1HorizonFamily)
    (H:∀N:ℕ,Tendsto (fun a=>(μ a).map (asepJ1HorizonFiniteMeasurable N).aemeasurable) l
      (𝓝 (ν.map (asepJ1HorizonFiniteMeasurable N).aemeasurable))):
    Tendsto μ l (𝓝 ν):=by
  apply asepGenericProbabilityWeakFromBL
  intro f L hL B hB hf
  have hI(σ:ProbabilityMeasure ASEPJ1HorizonFamily):Integrable f (σ:Measure ASEPJ1HorizonFamily):=
    Integrable.of_bound hL.continuous.measurable.aestronglyMeasurable B (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hf x)
  have hIT(σ:ProbabilityMeasure ASEPJ1HorizonFamily)(N:ℕ):Integrable (fun x=>f (asepJ1HorizonTruncate N x)) (σ:Measure ASEPJ1HorizonFamily):=
    Integrable.of_bound (hL.continuous.measurable.comp (asepJ1HorizonTruncateMeasurable N)).aestronglyMeasurable B (Eventually.of_forall fun x=>by simpa [Real.norm_eq_abs] using hf (asepJ1HorizonTruncate N x))
  have hErr(σ:ProbabilityMeasure ASEPJ1HorizonFamily)(N:ℕ):
    |(∫x,f x ∂(σ:Measure ASEPJ1HorizonFamily))-(∫x,f (asepJ1HorizonTruncate N x) ∂(σ:Measure ASEPJ1HorizonFamily))|≤(L:ℝ)*(2*asepJ1HorizonWeight N):=by
    rw [←integral_sub (hI σ) (hIT σ N),←Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (show ∀ᵐx∂(σ:Measure ASEPJ1HorizonFamily),‖f x-f (asepJ1HorizonTruncate N x)‖≤(L:ℝ)*(2*asepJ1HorizonWeight N) from
      Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,←Real.dist_eq,dist_comm];exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (asepJ1HorizonTruncationBound N x) L.coe_nonneg))
  have hConv(N:ℕ):Tendsto (fun a=>∫x,f (asepJ1HorizonTruncate N x) ∂(μ a:Measure ASEPJ1HorizonFamily)) l
      (𝓝 (∫x,f (asepJ1HorizonTruncate N x) ∂(ν:Measure ASEPJ1HorizonFamily))):=by
    let g:BoundedContinuousFunction (Fin N→ASEPJ1CadlagPath) ℝ:=
      ⟨⟨fun y=>f (asepJ1HorizonPad N y),hL.continuous.comp (asepJ1HorizonPadLipschitz N).continuous⟩,
       ⟨2*B,fun x y=>by rw [Real.dist_eq];exact (abs_sub _ _).trans (by linarith [hf (asepJ1HorizonPad N x),hf (asepJ1HorizonPad N y)])⟩⟩
    have HH:=(ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (H N)) g
    have heq(σ:ProbabilityMeasure ASEPJ1HorizonFamily):
      (∫x,g x ∂(σ.map (asepJ1HorizonFiniteMeasurable N).aemeasurable:Measure (Fin N→ASEPJ1CadlagPath)))=
      ∫x,f (asepJ1HorizonTruncate N x) ∂(σ:Measure ASEPJ1HorizonFamily):=by
      rw [show (σ.map (asepJ1HorizonFiniteMeasurable N).aemeasurable:Measure (Fin N→ASEPJ1CadlagPath))=Measure.map (asepJ1HorizonFinite N) (σ:Measure ASEPJ1HorizonFamily) from rfl,
        integral_map (asepJ1HorizonFiniteMeasurable N).aemeasurable g.continuous.measurable.aestronglyMeasurable]
      congr 1
    simpa only [heq] using HH
  have hlim:Tendsto (fun N:ℕ=>(L:ℝ)*(2*asepJ1HorizonWeight N)) atTop (𝓝 0):=by
    unfold asepJ1HorizonWeight
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)).const_mul 2).const_mul (L:ℝ)
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨N,hN⟩:∃N:ℕ,(L:ℝ)*(2*asepJ1HorizonWeight N)<e/4:=(hlim.eventually (gt_mem_nhds (by positivity))).exists
  filter_upwards [(Metric.tendsto_nhds.mp (hConv N)) (e/2) (by positivity)] with a ha
  rw [Real.dist_eq] at ha ⊢
  let u:=∫x,f x ∂(μ a:Measure ASEPJ1HorizonFamily)
  let v:=∫x,f (asepJ1HorizonTruncate N x) ∂(μ a:Measure ASEPJ1HorizonFamily)
  let w:=∫x,f (asepJ1HorizonTruncate N x) ∂(ν:Measure ASEPJ1HorizonFamily)
  let z:=∫x,f x ∂(ν:Measure ASEPJ1HorizonFamily)
  have h1:|u-v|<e/4:=(hErr (μ a) N).trans_lt hN
  have h2:|v-w|<e/2:=ha
  have h3:|w-z|<e/4:=by rw [abs_sub_comm];exact (hErr ν N).trans_lt hN
  change |u-z|<e
  linarith [abs_sub_le u v z,abs_sub_le v w z]
#print axioms asepJ1HorizonFiniteMeasurable
#print axioms asepJ1HorizonTruncateMeasurable
#print axioms asepJ1HorizonWeakFromFinite
end
end ASEPTwoPin
