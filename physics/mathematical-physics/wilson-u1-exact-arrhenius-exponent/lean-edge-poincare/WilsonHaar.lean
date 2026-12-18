import WilsonTilt
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section
namespace WilsonUpper
open MeasureTheory Set
open scoped ENNReal

instance fullTurn_positive : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem angleLaw_zero_haar :
    (angleLaw 0).map (fun x : ℝ => (x : AddCircle (2*Real.pi))) =
      AddCircle.haarAddCircle := by
  have hZ : angleZ 0 = 2*Real.pi := by
    unfold angleZ vonMisesWeight
    simp only [zero_mul,Real.exp_zero,intervalIntegral.integral_const,smul_eq_mul,mul_one]
    ring
  have hw : (fun t => (angleWeightNN 0 t : ℝ≥0∞)) = fun _ : ℝ => 1 := by
    funext t
    simp [angleWeightNN,vonMisesWeight]
  have hP := AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)
  have he : -Real.pi + 2*Real.pi = Real.pi := by ring
  rw [he] at hP
  rw [angleLaw,hZ,hw]
  change Measure.map ((↑) : ℝ → AddCircle (2*Real.pi))
    ((ENNReal.ofReal (2*Real.pi))⁻¹ • (volume.restrict (Ioc (-Real.pi) Real.pi)).withDensity 1) = _
  rw [withDensity_one,Measure.map_smul,hP.map_eq,AddCircle.volume_eq_smul_haarAddCircle,smul_smul]
  rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    one_smul]

#print axioms angleLaw_zero_haar
end WilsonUpper
end
