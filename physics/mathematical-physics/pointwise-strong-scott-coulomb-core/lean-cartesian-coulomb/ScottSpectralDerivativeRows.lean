import ScottFiniteDimFourierLaplacian
import ScottActualFreeKinetic

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators FourierTransform
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1000000

def kineticBasis (i:Fin d):Space d:=EuclideanSpace.basisFun (Fin d) ℝ i
def derivativeWeight (i:Fin d)(k:Space d):ℂ:=derivMultiplier k (kineticBasis i)

theorem derivative_weight_norm_le (i:Fin d)(k:Space d):
    ‖derivativeWeight i k‖≤2*Real.pi*‖k‖:=by
  unfold derivativeWeight derivMultiplier
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_two,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I,mul_one,Complex.norm_real]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh:=abs_real_inner_le_norm k (kineticBasis i)
  have he:‖kineticBasis i‖=1:=(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one i
  rw [he,mul_one] at hh
  exact hh

theorem derivative_weight_measurable (i:Fin d):Measurable (derivativeWeight i (d:=d)):=by
  unfold derivativeWeight derivMultiplier
  fun_prop

theorem first_derivative_memLp (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i:Fin d):
    MemLp (fun k=>derivativeWeight i k • actualFourierUnitary (u:L) k) 2 volume:=by
  let f:=actualFourierUnitary (u:L)
  have hF:MemLp f 2 volume:=Lp.memLp f
  have hK:MemLp (fun k=>kineticWeight k • f k) 2 volume:=u.prop
  have hB:MemLp (fun k=>‖f k‖+‖kineticWeight k • f k‖) 2 volume:=hF.norm.add hK.norm
  apply hB.mono' ((derivative_weight_measurable i).aestronglyMeasurable.smul hF.1)
  filter_upwards [] with k
  change ‖derivativeWeight i k • f k‖≤‖f k‖+‖kineticWeight k • f k‖
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (kinetic_weight_nonnegative k)]
  have hh:‖derivativeWeight i k‖≤1+kineticWeight k:=by
    have h:=derivative_weight_norm_le i k
    unfold kineticWeight
    nlinarith only [h,sq_nonneg (2*Real.pi*‖k‖-1)]
  exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq (by ring)

theorem second_derivative_memLp (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i j:Fin d):
    MemLp (fun k=>(derivativeWeight i k*derivativeWeight j k) • actualFourierUnitary (u:L) k) 2 volume:=by
  let f:=actualFourierUnitary (u:L)
  have hF:MemLp f 2 volume:=Lp.memLp f
  have hK:MemLp (fun k=>kineticWeight k • f k) 2 volume:=u.prop
  apply hK.norm.mono' (((derivative_weight_measurable i).mul (derivative_weight_measurable j)).aestronglyMeasurable.smul hF.1)
  filter_upwards [] with k
  rw [norm_smul,norm_mul,norm_smul,Real.norm_of_nonneg (kinetic_weight_nonnegative k)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _≤(2*Real.pi*‖k‖)*(2*Real.pi*‖k‖):=mul_le_mul (derivative_weight_norm_le i k)
      (derivative_weight_norm_le j k) (norm_nonneg _) (by positivity)
    _=kineticWeight k:=by unfold kineticWeight;ring

/-- Actual candidate Hilbert L² weak derivative rows, constructed by the
full Fourier isometry. -/
def spectralFirstDerivative (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i:Fin d):L:=
  actualFourierUnitary.symm ((first_derivative_memLp u i).toLp _)
def spectralSecondDerivative (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i j:Fin d):L:=
  actualFourierUnitary.symm ((second_derivative_memLp u i j).toLp _)

theorem spectral_first_derivative_fourier (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i:Fin d):
    actualFourierUnitary (spectralFirstDerivative u i)=ᵐ[volume]
      (fun k=>derivativeWeight i k • actualFourierUnitary (u:L) k):=by
  unfold spectralFirstDerivative
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (first_derivative_memLp u i).coeFn_toLp

theorem spectral_second_derivative_fourier (u:(actualFreeKinetic (d:=d) (H:=H)).domain)(i j:Fin d):
    actualFourierUnitary (spectralSecondDerivative u i j)=ᵐ[volume]
      (fun k=>(derivativeWeight i k*derivativeWeight j k) • actualFourierUnitary (u:L) k):=by
  unfold spectralSecondDerivative
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (second_derivative_memLp u i j).coeFn_toLp

end
end ScottKinetic
#print axioms ScottKinetic.first_derivative_memLp
#print axioms ScottKinetic.second_derivative_memLp
#print axioms ScottKinetic.spectral_second_derivative_fourier
