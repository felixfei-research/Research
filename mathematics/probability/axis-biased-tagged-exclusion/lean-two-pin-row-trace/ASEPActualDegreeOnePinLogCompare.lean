import ASEPActualDegreeOnePinTraceGreen
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle

theorem actualOnePinGreenLogCompare (z:UnitTorus2) (he:0<scalarTorusSymbol z):
    (actualOnePinGreenLog z)^2≤9*actualTransportLogWeight z:=by
  let r:=physicalMomentumRadius z
  let e:=scalarTorusSymbol z
  have hr:0<r:=by
    have hn:0≤r:=by unfold r physicalMomentumRadius;positivity
    have h:= (actualScalarSymbolRadiusBounds z).2
    change e≤r^2 at h
    by_contra hh;have hz:r=0:=by linarith
    rw [hz] at h;norm_num at h;exact not_lt_of_ge h he
  have h := (actualScalarSymbolRadiusBounds z).1
  change 4/Real.pi^2*r^2≤e at h
  have hpi:Real.pi^2≤16:=by nlinarith [Real.pi_le_four,Real.pi_pos]
  have hpi0:0<Real.pi^2:=by positivity
  have hc:1/4≤4/Real.pi^2:=by apply (le_div_iff₀ hpi0).mpr;linarith
  have he':r^2/4≤e:=by
    calc
      _=(1/4:ℝ)*r^2:=by ring
      _≤_:=(mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans h
  have hratio:2/e≤8/r^2:=by apply (div_le_div_iff₀ he (by positivity)).mpr;linarith
  let x:=2/r
  have hx:0≤x:=by unfold x;positivity
  have hxx:8/r^2=2*x^2:=by unfold x;field_simp;ring
  have hpow:2+2/e≤(2+x)^3:=by
    rw [hxx] at hratio
    nlinarith [sq_nonneg x,mul_nonneg hx (sq_nonneg x)]
  have hlo:actualOnePinGreenLog z≤3*Real.log (2+x):=by
    unfold actualOnePinGreenLog
    change Real.log (2+2/e)≤_
    have hp:0<2+2/e:=by positivity
    apply (Real.log_le_log hp hpow).trans_eq
    rw [Real.log_pow]
    norm_num
  have h0:0≤Real.log (2+x):=Real.log_nonneg (by linarith)
  have hs:actualOnePinGreenLog z^2≤(3*Real.log (2+x))^2:=(sq_le_sq₀ (actualOnePinGreenLog_pos z).le (by positivity)).mpr hlo
  unfold actualTransportLogWeight
  change _≤9*(1+Real.log (2+x)^2)
  nlinarith

#print axioms actualOnePinGreenLogCompare
end
end ASEPTwoPin
