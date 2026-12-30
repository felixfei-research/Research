import ASEP1DReadyStratumCover
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def readyHorizon (a:NNReal) (N:ℕ):NNReal:=a*((N:NNReal)+1)^2
def readyPolynomialConstant (a h:NNReal) (A B C:ℝ):ℝ:=
  8*((a:ℝ)/(h:ℝ)+2)*(2*A+2*(B*((a:ℝ)+(h:ℝ))+C*((a:ℝ)+(h:ℝ))^2))
theorem readyHorizon_coe (a:NNReal) (N:ℕ):(readyHorizon a N:ℝ)=(a:ℝ)*((N:ℝ)+1)^2:=by simp [readyHorizon]
theorem readyPolynomialBound (a h:NNReal) (hh:0<h) (A B C:ℝ) (hA:0≤A) (hB:0≤B) (hC:0≤C) (N:ℕ):
    8*∑k∈Finset.range (⌈(readyHorizon a N:ℝ)/(h:ℝ)⌉₊+1),(2*A+2*(B*((k:ℝ)*(h:ℝ))+C*((k:ℝ)*(h:ℝ))^2))≤
      readyPolynomialConstant a h A B C*((N:ℝ)+1)^6:=by
  let T:ℝ:=readyHorizon a N
  let Z:ℝ:=(N:ℝ)+1
  let M:=⌈T/(h:ℝ)⌉₊
  let V:ℝ:=(a:ℝ)+(h:ℝ)
  have hh0:0<(h:ℝ):=by exact_mod_cast hh
  have hT:0≤T:=NNReal.coe_nonneg _
  have hZ:1≤Z:=by unfold Z;linarith [show 0≤(N:ℝ) by positivity]
  have hZ2:1≤Z^2:=by nlinarith
  have hZ4:1≤Z^4:=by nlinarith [sq_nonneg (Z^2-1)]
  have hZ24:Z^2≤Z^4:=by nlinarith [mul_nonneg (sub_nonneg.mpr hZ2) (sq_nonneg Z)]
  have hT' : T=(a:ℝ)*Z^2:=readyHorizon_coe a N
  have hceil:=Nat.ceil_lt_add_one (div_nonneg hT hh0.le)
  change (M:ℝ)<T/(h:ℝ)+1 at hceil
  have hM:(M:ℝ)+1≤((a:ℝ)/(h:ℝ)+2)*Z^2:=by
    rw [hT'] at hceil
    have e:(a:ℝ)*Z^2/(h:ℝ)=(a:ℝ)/(h:ℝ)*Z^2:=by ring
    rw [e] at hceil
    nlinarith only [hceil,hZ2]
  have hTime:∀k∈Finset.range (M+1),(k:ℝ)*(h:ℝ)≤V*Z^2:=by
    intro k hk
    have hk':(k:ℝ)≤(M:ℝ):=by exact_mod_cast (show k≤M by have H:=Finset.mem_range.mp hk;omega)
    have E:=mul_le_mul_of_nonneg_right (hk'.trans hceil.le) hh0.le
    rw [add_mul,div_mul_cancel₀ _ hh0.ne',one_mul,hT'] at E
    unfold V
    nlinarith only [E,mul_le_mul_of_nonneg_left hZ2 hh0.le]
  have hV:0≤V:=by unfold V;positivity
  let D:=2*A+2*(B*V+C*V^2)
  have hD:0≤D:=by unfold D;positivity
  have hEach:∀k∈Finset.range (M+1),2*A+2*(B*((k:ℝ)*(h:ℝ))+C*((k:ℝ)*(h:ℝ))^2)≤D*Z^4:=by
    intro k hk
    have H:=hTime k hk
    have H2:((k:ℝ)*(h:ℝ))^2≤(V*Z^2)^2:=(sq_le_sq₀ (by positivity) (by positivity)).mpr H
    have hBV:B*((k:ℝ)*(h:ℝ))≤B*V*Z^4:=(mul_le_mul_of_nonneg_left H hB).trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left hZ24 (mul_nonneg hB hV))
    have hCV:C*((k:ℝ)*(h:ℝ))^2≤C*V^2*Z^4:=by
      calc
        _≤C*(V*Z^2)^2:=mul_le_mul_of_nonneg_left H2 hC
        _=_:=by ring
    unfold D
    nlinarith only [hBV,hCV,mul_le_mul_of_nonneg_left hZ4 (show 0≤2*A by positivity)]
  change 8*∑k∈Finset.range (M+1),(2*A+2*(B*((k:ℝ)*(h:ℝ))+C*((k:ℝ)*(h:ℝ))^2))≤_
  calc
    _≤8*∑k∈Finset.range (M+1),D*Z^4:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum hEach) (by norm_num)
    _=8*((M:ℝ)+1)*(D*Z^4):=by simp [Finset.sum_const];ring
    _≤8*(((a:ℝ)/(h:ℝ)+2)*Z^2)*(D*Z^4):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) (by positivity)
    _=_:=by unfold readyPolynomialConstant D V Z;ring
#print axioms readyHorizon_coe
#print axioms readyPolynomialBound
end
end ASEP1D
