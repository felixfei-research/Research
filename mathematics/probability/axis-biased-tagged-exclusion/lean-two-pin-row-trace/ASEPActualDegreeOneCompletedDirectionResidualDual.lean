import ASEPActualDegreeOneCompletedMoveDefectDual
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeOneCompletedDirectionResidual (ρ:ℝ) (u w:JointOrbitSeq) (j:TaggedShiftKind):ℂ:=
  (1-(ρ:ℂ))*actualDegreeOneCompletedMoveDefectPair u w j+
    actualDegreeOneCompletedMoveDefectPair u w (actualPalmReverseTagKind j)-
    (1-(ρ:ℂ))*actualDegreeOneCompletedPinPair u w j

theorem actualDegreeOneCompletedDirectionResidualDual (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (u w:JointOrbitSeq) (j:TaggedShiftKind) (R:Finset Site)
    (hR:∀a∉R,u (actualPalmSiteIndex a)=0∧w (actualPalmSiteIndex a)=0)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤)
    (hW:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)≠⊤):
    ‖actualDegreeOneCompletedDirectionResidual ρ u w j‖^2≤
      3246*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)).toReal:=by
  let U:=complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)
  let W:=complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)
  let D:=actualDegreeOneCompletedMoveDefectPair u w j
  let F:=actualDegreeOneCompletedMoveDefectPair u w (actualPalmReverseTagKind j)
  let P:=actualDegreeOneCompletedPinPair u w j
  let a:ℂ:=((2-ρ)/2:ℝ)
  let b:ℂ:=(-(ρ/2):ℝ)
  let c:ℂ:=(-(1-ρ):ℝ)
  have ha:‖a‖≤1:=by dsimp [a];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)];linarith
  have hb:‖b‖≤1:=by dsimp [b];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)];linarith
  have hc:‖c‖≤1:=by dsimp [c];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)];linarith
  have hS:‖D+F‖^2≤34*U.toReal*W.toReal:=actualDegreeOneCompletedMoveDefectSymmetric u w j R (fun x hx=>(hR x hx).2) hU hW
  have hT:‖D-F‖^2≤1032*U.toReal*W.toReal:=actualDegreeOneCompletedMoveDefectSkew u w j R hR hU hW
  have hP:‖P‖^2≤16*U.toReal*W.toReal:=by
    have h:=ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hU) hW)
      (actualDegreeOneCompletedPinPairDual u w j)
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] using h
  change ‖(1-(ρ:ℂ))*D+F-(1-(ρ:ℂ))*P‖^2≤3246*U.toReal*W.toReal
  rw [show (1-(ρ:ℂ))*D+F-(1-(ρ:ℂ))*P=a*(D+F)+b*(D-F)+c*P by dsimp [a,b,c];push_cast;ring]
  have h1:‖a*(D+F)‖≤‖D+F‖:=by rw [norm_mul];exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq (one_mul _)
  have h2:‖b*(D-F)‖≤‖D-F‖:=by rw [norm_mul];exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _)
  have h3:‖c*P‖≤‖P‖:=by rw [norm_mul];exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (one_mul _)
  have ht:‖a*(D+F)+b*(D-F)+c*P‖≤‖D+F‖+‖D-F‖+‖P‖:=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  have ht2:‖a*(D+F)+b*(D-F)+c*P‖^2≤(‖D+F‖+‖D-F‖+‖P‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht
  nlinarith [sq_nonneg (‖D+F‖-‖D-F‖),sq_nonneg (‖D+F‖-‖P‖),sq_nonneg (‖D-F‖-‖P‖)]

#print axioms actualDegreeOneCompletedDirectionResidualDual
end
end ASEPTwoPin
