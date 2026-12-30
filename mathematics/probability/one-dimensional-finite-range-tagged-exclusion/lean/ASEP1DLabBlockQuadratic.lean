import ASEP1DLabBackwardNaturalFuture
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
def labCenteredOcc (ρ:ℝ) (η:ℤ→Bool) (x:ℤ):ℝ:=labOccReal η x-ρ
def labBlockCountReal (V:Finset ℤ) (η:ℤ→Bool):ℝ:=∑x∈V,labOccReal η x
def labBlockMean (V:Finset ℤ) (η:ℤ→Bool):ℝ:=labBlockCountReal V η/(V.card:ℝ)
def labBlockQuadraticAverage (ρ:ℝ) (V:Finset ℤ) (η:ℤ→Bool):ℝ:=
    (∑x∈V,∑y∈V.erase x,labCenteredOcc ρ η x*labCenteredOcc ρ η y)/((V.card:ℝ)*((V.card:ℝ)-1))
theorem labOccReal_sq (η:ℤ→Bool) (x:ℤ):labOccReal η x ^ 2=labOccReal η x:=by
  unfold labOccReal;split_ifs<;>norm_num
theorem labBlockQuadratic_offDiagonal_sum (V:Finset ℤ) (f:ℤ→ℝ):
    (∑x∈V,∑y∈V.erase x,f x*f y)=(∑x∈V,f x)^2-∑x∈V,f x^2:=by
  have H:∀x∈V,(∑y∈V.erase x,f x*f y)=f x*(∑y∈V,f y)-f x^2:=by
    intro x hx
    rw [←Finset.mul_sum,←Finset.sum_erase_add V f hx]
    ring
  rw [Finset.sum_congr rfl H,Finset.sum_sub_distrib,←Finset.sum_mul,pow_two]
theorem labBlockQuadraticAverage_formula (ρ:ℝ) (V:Finset ℤ) (η:ℤ→Bool) (hV:2≤V.card):
    labBlockQuadraticAverage ρ V η=(labBlockMean V η-ρ)^2-labBlockMean V η*(1-labBlockMean V η)/((V.card:ℝ)-1):=by
  let N:ℝ:=V.card
  let A:=labBlockCountReal V η
  have hN:2≤N:=by unfold N;exact_mod_cast hV
  have hN0:N≠0:=by linarith
  have hN1:N-1≠0:=by linarith
  have H1:(∑x∈V,labCenteredOcc ρ η x)=A-N*ρ:=by
    simp [labCenteredOcc,Finset.sum_sub_distrib,labBlockCountReal,A,N]
  have H2:(∑x∈V,labCenteredOcc ρ η x ^ 2)=A-2*ρ*A+N*ρ^2:=by
    have h:∀x∈V,labCenteredOcc ρ η x ^ 2=labOccReal η x-2*ρ*labOccReal η x+ρ^2:=by
      intro x hx
      unfold labCenteredOcc
      nlinarith [labOccReal_sq η x]
    rw [Finset.sum_congr rfl h,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
    simp [A,N,labBlockCountReal]
  unfold labBlockQuadraticAverage labBlockMean
  rw [labBlockQuadratic_offDiagonal_sum,H1,H2]
  change ((A-N*ρ)^2-(A-2*ρ*A+N*ρ^2))/(N*(N-1))=(A/N-ρ)^2-A/N*(1-A/N)/(N-1)
  field_simp
  <;> ring
#print axioms labOccReal_sq
#print axioms labBlockQuadratic_offDiagonal_sum
#print axioms labBlockQuadraticAverage_formula
end
end ASEP1D
