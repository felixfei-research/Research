import MZFilteredGeneratorClosedDraft
import MZStripLaplace
import Mathlib.Analysis.Convolution

open MeasureTheory Set Filter
noncomputable section
namespace MZResidue
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def primitive (f : ℝ → F) (t : ℝ) : F := ∫ s in (0:ℝ)..t, f s

def weightLaplace (z : ℂ) (f : ℝ → F) (t : ℝ) : F :=
  Complex.exp (-z*(t:ℂ)) • f t

theorem expLaplace_integrable (z : ℂ) (hz : 0<z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z*(t:ℂ))) (Ioi 0) := by
  convert laplaceInput_integrable (fun _ => (1:ℂ)) 1 0 continuousOn_const
    (by intro; simp) z (by simpa using hz) using 1
  ext t; simp [laplaceInput]

theorem expLaplace_integral (z : ℂ) (hz : 0<z.re) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-z*(t:ℂ)))=z⁻¹ := by
  have h := laplace_ibp (fun _ => (1:ℂ)) (fun _ => (0:ℂ)) 1 0 0 zero_le_one
    continuousOn_const continuousOn_const (fun t _ => hasDerivAt_const t 1)
    (by intro; simp) (by intro; simp) z (by simpa using hz)
  have hz0 : z≠0 := fun he => by simp [he] at hz
  apply mul_left_cancel₀ hz0
  simpa [laplace, mul_inv_cancel₀ hz0] using h

theorem primitive_weight_forward (z : ℂ) (f : ℝ → F) (t : ℝ)
    (ht : t∈Ioi (0:ℝ)) :
    weightLaplace z (primitive f) t =
      posConvolution (weightLaplace z f) (fun s : ℝ => Complex.exp (-z*(s:ℂ)))
        ((ContinuousLinearMap.lsmul ℝ ℂ (E:=F)).flip) volume t := by
  rw [weightLaplace,primitive,← intervalIntegral.integral_smul,posConvolution,indicator_of_mem ht]
  apply intervalIntegral.integral_congr
  intro s hs
  change Complex.exp (-z*(t:ℂ)) • f s =
    Complex.exp (-z*((t-s:ℝ):ℂ)) • (Complex.exp (-z*(s:ℂ)) • f s)
  rw [smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem primitive_laplace (z : ℂ) (hz : 0<z.re) (f : ℝ → F)
    (h : IntegrableOn (weightLaplace z f) (Ioi 0)) :
    IntegrableOn (weightLaplace z (primitive f)) (Ioi 0) ∧
      vectorLaplace (primitive f) z=z⁻¹ • vectorLaplace f z := by
  let L := (ContinuousLinearMap.lsmul ℝ ℂ (E:=F)).flip
  have hk := expLaplace_integrable z hz
  have hcon := integrable_posConvolution h hk L
  constructor
  · apply (hcon.integrableOn (s:=Ioi 0)).congr_fun ?_ measurableSet_Ioi
    exact fun t ht => (primitive_weight_forward z f t ht).symm
  · change (∫ t in Ioi (0:ℝ), weightLaplace z (primitive f) t) = _
    rw [setIntegral_congr_fun measurableSet_Ioi (primitive_weight_forward z f)]
    simp only [posConvolution, setIntegral_indicator, measurableSet_Ioi, inter_self]
    rw [integral_posConvolution (μ:=volume) (ν:=volume) h hk L]
    change (∫ t : ℝ in Ioi 0, Complex.exp (-z*(t:ℂ))) • vectorLaplace f z = _
    rw [expLaplace_integral z hz]

#print axioms primitive_laplace
end MZResidue
