import LondonActualSubgroupPartition
import LondonActualSpinfulDefectCrossPaid
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {I:Type*}[Fintype I][DecidableEq I]

/-- Common chemical, exterior and field budgets: all errors are paid
once by the actual charge deficit and exterior occupancy. No extensive
O(N) term enters this assembly. -/
theorem actual_london_uniform_charge_paid
    {θ c M C L d penalty:ℝ}(hθ:0<θ)(hθ1:θ<1/2)(hc:0<c)(hM:0<M)(hC:1≤C)(hL:0<L)
    (hPenalty:0<penalty)(hSmall:penalty≤c/2)(hSmall2:penalty*(2*M+3/2)≤(1/2-θ)/2)
    (hPay:2*(C/(M*L))≤penalty)(hd:0≤d)(hdPay:d≤(1/2-θ)/2)
    (n:I→ℕ)(nF:ℕ)(hcount:(∑i,n i)+nF=Fintype.card I)
    {m W C6 H0 NN Mix DE Cross Reserve Ionic Exterior BaseN BaseI Energy:ℝ}
    (hm:0≤m)(hDE:0≤DE)
    (hNeutral:-m*W*C6+DE/2≤H0+NN+Mix+DE+((penalty+2/L)*(nF:ℝ))*m)
    (hDefect:DE≤Cross+Reserve+(C/(M*L)*(∑i:I,|((n i:ℝ)-1)|)+(C/(M*L)+2/L)*(nF:ℝ))*m)
    (hIonic:(BaseI+(∑i:I,(θ*((n i:ℝ)-1)+(c/2)*|((n i:ℝ)-1)|)))*m≤Ionic)
    (hExt:((1/2:ℝ)-d)*(nF:ℝ)*m≤Exterior)
    (hEnergy:Energy=BaseN*m+H0+NN+Mix+Cross+Reserve+Ionic+Exterior):
    (BaseN+BaseI-W*C6)*m≤Energy:=by
  have hCount:∑i:I,θ*((n i:ℝ)-1)= -θ*(nF:ℝ):=actual_assignment_chemical_sum n nF θ hcount
  have hIonic':(BaseI-θ*(nF:ℝ)+(c/2)*(∑i:I,|((n i:ℝ)-1)|))*m≤Ionic:=by
    rw [Finset.sum_add_distrib,hCount,←Finset.mul_sum] at hIonic
    linarith only [hIonic]
  let z:=C/(M*L)
  have hz:0≤z:=by positivity
  change 2*z≤penalty at hPay
  have hzSmall:z≤c/2:=by linarith only [hPay,hSmall,hz]
  have hLz:1/L≤M*z:=by
    unfold z
    calc
      1/L≤C/L:=div_le_div_of_nonneg_right hC hL.le
      _=M*(C/(M*L)):=by field_simp [hL.ne',hM.ne']
  have hext:penalty+z+4/L≤(1/2-θ)/2:=by
    have H:4/L≤(2*M)*penalty:=by
      have H1:=mul_le_mul_of_nonneg_left hPay (by positivity : 0≤2*M)
      change (2*M)*(2*z)≤_ at H1
      have H2:4/L≤4*(M*z):=by convert mul_le_mul_of_nonneg_left hLz (by norm_num:0≤(4:ℝ)) using 1 <;> ring
      nlinarith only [H1,H2]
    nlinarith only [H,hPay,hSmall2]
  have hd2:d+penalty+z+4/L≤1/2-θ:=by linarith only [hext,hdPay]
  have hAbs:0≤∑i:I,|((n i:ℝ)-1)|:=Finset.sum_nonneg (fun i _=>abs_nonneg _)
  have hNf:0≤(nF:ℝ):=Nat.cast_nonneg _
  have hAbsPay:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hzSmall hAbs) hm
  have hExtPay:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd2 hNf) hm
  change DE≤Cross+Reserve+(z*(∑i:I,|((n i:ℝ)-1)|)+(z+2/L)*(nF:ℝ))*m at hDefect
  simp only [div_eq_mul_inv] at hNeutral hDefect hIonic' hExt hAbsPay hExtPay
  ring_nf at hNeutral hDefect hIonic' hExt hEnergy hAbsPay hExtPay ⊢
  linarith only [hNeutral,hDefect,hIonic',hExt,hEnergy,hDE,hAbsPay,hExtPay]

#print axioms actual_london_uniform_charge_paid
end
end LondonLower
