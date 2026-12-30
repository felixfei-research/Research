import ASEPGenericBrownianTimeInversion
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
def asepBrownianAugmentedTime {I:Type*}(t:I→NNReal):Option I→ASEPBrownianInterval
  | none=>⊤
  | some i=>asepBrownianTimeCompression (t i)
def asepBrownianAugmentedScalar {I:Type*}[Fintype I](t:I→NNReal)(w:I→ℝ):Option I→ℝ
  | none=> -(∑i:I,(t i:ℝ)*w i)
  | some i=>(1+(t i:ℝ))*w i
theorem asepBrownianAugmentedQuadratic {I:Type*}[Fintype I](t:I→NNReal)(w:I→ℝ):
    (∑i:Option I,∑j:Option I,min (asepBrownianAugmentedTime t i:ℝ) (asepBrownianAugmentedTime t j:ℝ)*
      asepBrownianAugmentedScalar t w i*asepBrownianAugmentedScalar t w j)=
    ∑i:I,∑j:I,min (t i:ℝ) (t j:ℝ)*w i*w j:=by
  let W:=∑i:I,(t i:ℝ)*w i
  let U:=fun i:I=>(asepBrownianTimeCompression (t i):ℝ)
  let V:=fun i:I=>(1+(t i:ℝ))*w i
  have hU(i:I):U i≤1:=(asepBrownianTimeCompression (t i)).property.2
  have hUV(i:I):U i*V i=(t i:ℝ)*w i:=by
    unfold U V asepBrownianTimeCompression
    change (t i:ℝ)/(1+(t i:ℝ))*((1+(t i:ℝ))*w i)=_
    have h:1+(t i:ℝ)≠0:=by positivity
    field_simp
  rw [Fintype.sum_option]
  simp_rw [Fintype.sum_option]
  change min 1 1*(-W)*(-W)+(∑j:I,min 1 (U j)*(-W)*V j)+
    ∑i:I,(min (U i) 1*V i*(-W)+ ∑j:I,min (U i) (U j)*V i*V j)=_
  simp_rw [min_self,min_eq_right (hU _),min_eq_left (hU _),one_mul,Finset.sum_add_distrib]
  have H1:(∑j:I,U j*(-W)*V j)=-W*W:=by
    unfold W at *
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have h:=hUV j
    rw [show U j*(-(∑i:I,(t i:ℝ)*w i))*V j=(-(∑i:I,(t i:ℝ)*w i))*(U j*V j) by ring,h]
  have H2:(∑i:I,U i*V i*(-W))=W*(-W):=by
    simp_rw [hUV]
    exact (Finset.sum_mul _ _ _).symm
  have H3:(∑i:I,∑j:I,min (U i) (U j)*V i*V j)=
      (∑i:I,∑j:I,min (t i:ℝ) (t j:ℝ)*w i*w j)+W*W:=by
    unfold W
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have h:=asepBrownianTimeCompressionCovariance (t i) (t j)
    change (1+(t i:ℝ))*(1+(t j:ℝ))*min (U i) (U j)-(t i:ℝ)*(t j:ℝ)=min (t i:ℝ) (t j:ℝ) at h
    unfold V
    calc
      _=((1+(t i:ℝ))*(1+(t j:ℝ))*min (U i) (U j))*w i*w j:=by ring
      _=(min (t i:ℝ) (t j:ℝ)+(t i:ℝ)*(t j:ℝ))*w i*w j:=by rw [show (1+(t i:ℝ))*(1+(t j:ℝ))*min (U i) (U j)=min (t i:ℝ) (t j:ℝ)+(t i:ℝ)*(t j:ℝ) by linarith]
      _=_:=by ring
  rw [H1,H2,H3]
  ring
#print axioms asepBrownianAugmentedQuadratic
end
end ASEPTwoPin
