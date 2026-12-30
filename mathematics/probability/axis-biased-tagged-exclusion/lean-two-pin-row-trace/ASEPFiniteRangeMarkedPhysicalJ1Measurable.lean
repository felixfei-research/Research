import ASEPGenericJ1FiniteCountStepLimit
import ASEPFiniteRangeGeneratingSupportPhysicalCoordinateFunctional
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepJ1FiniteGridMap (n:ℕ)(x:Fin (2^n+1)×Fin 2→ℝ):ASEPJ1Path:=
  ⟨fun k t=>x (⟨asepDyadicFloorIndex n t,Nat.lt_succ_of_le (asepDyadicFloorIndexLE n t)⟩,k)⟩
theorem asepJ1FiniteGridMapLipschitz (n:ℕ):LipschitzWith 1 (asepJ1FiniteGridMap n):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply asepJ1DistUniformControl _ _ _ dist_nonneg
  intro k t
  rw [dist_eq_norm]
  exact norm_le_pi_norm (x-y) (⟨asepDyadicFloorIndex n t,Nat.lt_succ_of_le (asepDyadicFloorIndexLE n t)⟩,k)
theorem asepJ1FloorStepMeasurable {Ω:Type*}[MeasurableSpace Ω](x:Ω→ASEPJ1Path)(h:∀k t,Measurable (fun z=>(x z).eval k t))(n:ℕ):
    Measurable (fun z=>asepJ1FloorStep n (x z)):=by
  let V:=fun z (i:Fin (2^n+1)×Fin 2)=>(x z).eval i.2 (asepDyadicNode n i.1.val (Nat.le_of_lt_succ i.1.isLt))
  have hV:Measurable V:=measurable_pi_lambda _ (fun i=>h i.2 _)
  have he:(fun z=>asepJ1FloorStep n (x z))=asepJ1FiniteGridMap n∘V:=by funext z;rfl
  rw [he]
  exact (asepJ1FiniteGridMapLipschitz n).continuous.measurable.comp hV
def asepFiniteRangePhysicalJ1Path (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ)(z:ASEPFiniteRangeMarkedRealTimePath D):ASEPJ1Path:=
  ⟨asepPhysicalScaledPath (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p) r z⟩
theorem asepFiniteRangeScaledCountRightConstant (D:Finset Site)(a:ASEPFiniteRangeMarkedRealTimePath D)(T:NNReal)
    (i:{z:Site // z∈D})(t:ℝ)(ht:0≤t):
    ∃u>t,∀v,t≤v→v<u→asepFiniteRangeMarkedCountRegularization D a (T*v.toNNReal) i=
      asepFiniteRangeMarkedCountRegularization D a (T*t.toNNReal) i:=by
  by_cases hT:T=0
  · refine ⟨t+1,by linarith,?_⟩;simp [hT]
  · have hT':0<(T:ℝ):=by exact_mod_cast (pos_iff_ne_zero.mpr hT)
    obtain ⟨U,hU,hc⟩:=asepFiniteRangeMarkedCountRegularizationRightConstant D a (T*t.toNNReal)
    refine ⟨(U:ℝ)/T,?_,?_⟩
    · apply (lt_div_iff₀ hT').2
      have h:((T*t.toNNReal:NNReal):ℝ)<U:=by exact_mod_cast hU
      push_cast at h
      rw [Real.coe_toNNReal _ ht] at h
      linarith
    · intro v htv hv
      have hv0:0≤v:=ht.trans htv
      apply congrFun (hc (T*v.toNNReal) (mul_le_mul_of_nonneg_left (Real.toNNReal_mono htv) T.2) ?_) i
      have H:v*(T:ℝ)<U:=(lt_div_iff₀ hT').mp hv
      apply NNReal.coe_lt_coe.mp
      push_cast
      rw [Real.coe_toNNReal _ hv0]
      linarith
theorem asepFiniteRangePhysicalJ1StepLimit (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ)(a:ASEPFiniteRangeMarkedRealTimePath D):
    Tendsto (fun n=>asepJ1FloorStep n (asepFiniteRangePhysicalJ1Path D ρ p r a)) atTop
      (𝓝 (asepFiniteRangePhysicalJ1Path D ρ p r a)):=by
  let T:NNReal:=(r^2).toNNReal
  let c:=fun (i:{z:Site // z∈D})(t:ℝ)=>asepFiniteRangeMarkedCountRegularization D a (T*t.toNNReal) i
  let w:=fun k (i:{z:Site // z∈D})=>r⁻¹*(actualPalmSiteAxis k i.val:ℝ)
  let b:=fun k:Fin 2=>r⁻¹*(T:ℝ)*(1-ρ)*asepFiniteRangeRateMean D p k
  have hc(i:{z:Site // z∈D}):Monotone (c i):=by
    intro x y hxy
    exact asepFiniteRangeMarkedCountRegularizationMono D a (mul_le_mul_of_nonneg_left (Real.toNNReal_mono hxy) T.2) i
  have hRc(i:{z:Site // z∈D})(t:ℝ)(ht:t∈Set.Icc (0:ℝ) 1):∃u>t,∀v,t≤v→v<u→c i v=c i t:=
    asepFiniteRangeScaledCountRightConstant D a T i t ht.1
  have he:asepFiniteRangePhysicalJ1Path D ρ p r a=asepJ1FiniteCountPath c w b:=by
    unfold asepFiniteRangePhysicalJ1Path asepJ1FiniteCountPath
    congr 1
    funext k t
    change asepPhysicalScaledPath (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p) r a k t=_
    unfold asepPhysicalScaledPath asepFiniteRangeMarkedCenteredAxisDisplacement asepFiniteRangeMarkedAxisDisplacement c w b T
    push_cast
    rw [Real.coe_toNNReal _ t.property.1,mul_sub,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl;intro i hi;ring
    · ring
  rw [he]
  exact asepJ1FiniteCountStepLimit c hc hRc w b
theorem asepFiniteRangePhysicalJ1PathMeasurable (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ):
    Measurable (asepFiniteRangePhysicalJ1Path D ρ p r):=by
  apply measurable_of_tendsto_metrizable (f:=fun n z=>asepJ1FloorStep n (asepFiniteRangePhysicalJ1Path D ρ p r z))
  · intro n
    apply asepJ1FloorStepMeasurable
    intro k t
    exact measurable_const.mul (asepFiniteRangeMarkedCenteredDisplacementMeasurable D ρ p k _)
  · rw [tendsto_pi_nhds]
    exact asepFiniteRangePhysicalJ1StepLimit D ρ p r
#print axioms asepJ1FiniteGridMapLipschitz
#print axioms asepJ1FloorStepMeasurable
#print axioms asepFiniteRangeScaledCountRightConstant
#print axioms asepFiniteRangePhysicalJ1StepLimit
#print axioms asepFiniteRangePhysicalJ1PathMeasurable
end
end ASEPTwoPin
