import ASEPActualBallisticAllDegree
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem ballisticENNRealYoung (C A Z:ℝ≥0∞) (hC:C≠⊤) (hA:A≠⊤) (hZ:Z≠⊤)
    (eps:ℝ) (heps:0<eps):
    C*A^(1/2:ℝ)*Z^(1/2:ℝ)≤ENNReal.ofReal eps*Z+
      ENNReal.ofReal (C.toReal^2/(4*eps))*A:=by
  have hs (x:ℝ≥0∞) (hx:x≠⊤):ENNReal.ofReal (Real.sqrt x.toReal)=x^(1/2:ℝ):=by
    rw [Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num:0≤(1/2:ℝ)),ENNReal.ofReal_toReal hx]
  rw [←hs A hA,←hs Z hZ,←ENNReal.ofReal_toReal hC,←ENNReal.ofReal_toReal hA,←ENNReal.ofReal_toReal hZ]
  repeat rw [←ENNReal.ofReal_mul (by positivity)]
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h:=sq_nonneg (2*eps*Real.sqrt Z.toReal-C.toReal*Real.sqrt A.toReal)
  rw [show (2*eps*Real.sqrt Z.toReal-C.toReal*Real.sqrt A.toReal)^2=
    4*eps^2*(Real.sqrt Z.toReal)^2-4*eps*(C.toReal*Real.sqrt A.toReal*Real.sqrt Z.toReal)+C.toReal^2*(Real.sqrt A.toReal)^2 by ring,
    Real.sq_sqrt ENNReal.toReal_nonneg,Real.sq_sqrt ENNReal.toReal_nonneg] at h
  have hh: C.toReal*Real.sqrt A.toReal*Real.sqrt Z.toReal≤eps*Z.toReal+C.toReal^2/(4*eps)*A.toReal:=by
    have h0:0<4*eps:=by positivity
    apply (le_of_mul_le_mul_left _ h0)
    nlinarith [show 4*eps*(C.toReal^2/(4*eps)*A.toReal)=C.toReal^2*A.toReal by field_simp]
  simpa using hh

#print axioms ballisticENNRealYoung
end
end ASEPTwoPin
