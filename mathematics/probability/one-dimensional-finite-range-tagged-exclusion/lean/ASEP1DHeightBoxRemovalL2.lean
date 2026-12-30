import ASEP1DHeightAffineSmoothedL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem heightWeightedSquare (V:Finset ℤ) (w f:ℤ→ℝ) (hw:∀k∈V,0≤w k) (hM:∑k∈V,w k=1):
    (∑k∈V,w k*f k)^2≤∑k∈V,w k*(f k)^2:=by
  have H:=Finset.sum_mul_sq_le_sq_mul_sq V (fun k=>Real.sqrt (w k)) (fun k=>Real.sqrt (w k)*f k)
  have he(k:ℤ)(hk:k∈V):Real.sqrt (w k)*(Real.sqrt (w k)*f k)=w k*f k:=by
    rw [←mul_assoc,←pow_two,Real.sq_sqrt (hw k hk)]
  have he'(k:ℤ)(hk:k∈V):(Real.sqrt (w k)*f k)^2=w k*(f k)^2:=by
    rw [mul_pow,Real.sq_sqrt (hw k hk)]
  rw [Finset.sum_congr rfl he,Finset.sum_congr rfl (fun k hk=>Real.sq_sqrt (hw k hk)),
    Finset.sum_congr rfl he',hM,one_mul] at H
  exact H
def heightBoxPointError (S V:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (N:ℕ) (y:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  heightBoxPhysicalAverage S V ρ p N y a t-actualCenteredHeight S ρ p a ⌊y⌋ t
theorem heightBoxPointError_representation (S V:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (N:ℕ) (hN:0<N) (y:ℝ) (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,
    heightBoxPointError S V ρ p N y a t=
      -(∑k∈Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ)),heightBoxWeight N y k*(∑r∈Finset.Ioc ⌊y⌋ k,labCenteredOcc ρ (actualLabOccupation S a t) r)):=by
  filter_upwards [actualHeightSpatial_sumAE S hS ρ hρ hρ1 p hp] with a ha
  intro t
  unfold heightBoxPointError heightBoxPhysicalAverage
  rw [←Finset.sum_subset hV (fun k hk hn=>by rw [heightBoxWeight_support N y k hn,zero_mul])]
  have H:=heightBoxWeight_massCore N hN y
  conv_lhs => rw [←one_mul (actualCenteredHeight S ρ p a ⌊y⌋ t),←H,Finset.sum_mul,←Finset.sum_sub_distrib]
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [←mul_sub,ha ⌊y⌋ k (Finset.mem_Icc.mp hk).1 t,mul_neg]
theorem heightBoxPointError_terminalL2 (S V:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (N:ℕ) (hN:0<N) (y:ℝ) (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) (t:NNReal):
    MemLp (fun a=>heightBoxPointError S V ρ p N y a t) 2 (pathLaw S ρ hρ hρ1 p hp)∧
      ρ*(∫a,(heightBoxPointError S V ρ p N y a t)^2∂pathLaw S ρ hρ hρ1 p hp)≤ρ*(1-ρ)*N:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let I:=Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))
  let f:=fun k a=>∑r∈Finset.Ioc ⌊y⌋ k,labCenteredOcc ρ (actualLabOccupation S a t) r
  let w:=heightBoxWeight N y
  have hState:Measurable (fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>actualLabOccupation S a t):=by
    have Hm:Measurable (fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>((a,t):PathTime S)):=measurable_id.prodMk measurable_const
    have H:=(actualLabOccupation_jointMeasurable S).comp Hm
    change Measurable (fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>actualLabOccupation S a t) at H
    exact H
  have hf(k:ℤ):Measurable (f k):=Finset.measurable_sum _ fun r hr=>(labCenteredOcc_measurable ρ r).comp hState
  have hb(k:ℤ)(a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):|f k a|≤(Finset.Ioc ⌊y⌋ k).card:=by
    unfold f
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _≤∑_r∈Finset.Ioc ⌊y⌋ k,(1:ℝ):=Finset.sum_le_sum (fun r hr=>labCenteredOcc_bound ρ hρ hρ1 (actualLabOccupation S a t) r)
      _=_:=by simp
  have hL(k:ℤ):MemLp (f k) 2 μ:=MemLp.of_bound (hf k).stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall (fun a=>by rw [Real.norm_eq_abs];exact hb k a))
  have hI(k:ℤ):Integrable (fun a=>(f k a)^2) μ:=(memLp_two_iff_integrable_sq (hL k).aestronglyMeasurable).mp (hL k)
  have hW:MemLp (fun a=>∑k∈I,w k*f k a) 2 μ:=memLp_finset_sum I (fun k hk=>(hL k).const_mul (w k))
  have he:(fun a=>heightBoxPointError S V ρ p N y a t)=ᵐ[μ] fun a=>-(∑k∈I,w k*f k a):=by
    filter_upwards [heightBoxPointError_representation S V hS ρ hρ hρ1 p hp N hN y hV] with a ha
    exact ha t
  refine ⟨(memLp_congr_ae he).mpr hW.neg,?_⟩
  change ρ*(∫a,(heightBoxPointError S V ρ p N y a t)^2∂μ)≤_
  have hEq:(∫a,(heightBoxPointError S V ρ p N y a t)^2∂μ)=∫a,(∑k∈I,w k*f k a)^2∂μ:=by
    apply integral_congr_ae
    filter_upwards [he] with a ha
    rw [ha,neg_sq]
  rw [hEq]
  have H:(∫a,(∑k∈I,w k*f k a)^2∂μ)≤∫a,∑k∈I,w k*(f k a)^2∂μ:=by
    apply integral_mono ((memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mp hW)
      (integrable_finset_sum _ fun k hk=>(hI k).const_mul _)
    intro a
    exact heightWeightedSquare I w (fun k=>f k a) (fun k hk=>heightBoxWeight_nonneg N y k) (heightBoxWeight_massCore N hN y)
  apply (mul_le_mul_of_nonneg_left H hρ.le).trans
  rw [integral_finset_sum _ (fun k hk=>(hI k).const_mul _),Finset.mul_sum]
  have hsum(k:ℤ)(hk:k∈I):ρ*(∫a,(f k a)^2∂μ)≤ρ*(1-ρ)*N:=by
    have hmk:⌊y⌋≤k:=(Finset.mem_Icc.mp hk).1
    have H:=actualHeightSpatial_terminalSqBound S hS hSym ρ hρ hρ1 p hp hpos _ k hmk t
    have hEq:(∫a,(actualCenteredHeight S ρ p a k t-actualCenteredHeight S ρ p a ⌊y⌋ t)^2∂μ)=∫a,(f k a)^2∂μ:=by
      apply integral_congr_ae
      filter_upwards [actualHeightSpatial_sumAE S hS ρ hρ hρ1 p hp] with a ha
      rw [ha ⌊y⌋ k hmk t,neg_sq]
    rw [hEq] at H
    have hupper:(k:ℝ)-((⌊y⌋:ℤ):ℝ)≤N:=by exact_mod_cast (show k-⌊y⌋≤(N:ℤ) by have hh:=Finset.mem_Icc.mp hk;omega)
    exact H.trans (mul_le_mul_of_nonneg_left hupper (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le)))
  calc
    _=∑k∈I,w k*(ρ*(∫a,(f k a)^2∂μ)):=by
      apply Finset.sum_congr rfl
      intro k hk
      rw [integral_const_mul]
      ring
    _≤∑k∈I,w k*(ρ*(1-ρ)*N):=Finset.sum_le_sum fun k hk=>mul_le_mul_of_nonneg_left (hsum k hk) (heightBoxWeight_nonneg N y k)
    _=_:=by rw [←Finset.sum_mul,heightBoxWeight_massCore N hN y,one_mul]
#print axioms heightWeightedSquare
#print axioms heightBoxPointError_terminalL2
end
end ASEP1D
