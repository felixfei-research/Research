import ASEPActualUnitMomentumScale
import Mathlib.MeasureTheory.Integral.Prod
open Finset BigOperators ENNReal MeasureTheory Set Filter TopologicalSpace UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle) := by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle)
  infer_instance
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

abbrev UnitTorus2 := UnitAddTorus (Fin 2)
abbrev TorusL2 := Lp ℂ 2 (volume:Measure UnitTorus2)

def torusPair : UnitTorus2≃ᵐ UnitAddCircle×UnitAddCircle :=
  MeasurableEquiv.piFinTwo (fun _:Fin 2=>UnitAddCircle)

theorem torusPair_measurePreserving:MeasurePreserving torusPair (volume:Measure UnitTorus2)
    ((volume:Measure UnitAddCircle).prod volume):=by
  rw [volume_pi]
  exact measurePreserving_piFinTwo (fun _:Fin 2=>(volume:Measure UnitAddCircle))

def productSpectrum (v:TorusL2) (q:UnitAddCircle×UnitAddCircle):ℂ:=v (torusPair.symm q)

theorem productSpectrum_memLp (v:TorusL2):
    MemLp (productSpectrum v) 2 ((volume:Measure UnitAddCircle).prod volume):=
  (Lp.memLp v).comp_measurePreserving (MeasurePreserving.symm torusPair torusPair_measurePreserving)

def horizontalMode (m:ℤ) (v:TorusL2) (q:UnitAddCircle×UnitAddCircle):ℂ:=
  fourier (-m) q.1*productSpectrum v q

theorem horizontalMode_memLp (m:ℤ) (v:TorusL2):
    MemLp (horizontalMode m v) 2 ((volume:Measure UnitAddCircle).prod volume):=by
  apply (productSpectrum_memLp v).mono
  · exact ((fourier (-m)).continuous.comp continuous_fst).aestronglyMeasurable.mul (productSpectrum_memLp v).aestronglyMeasurable
  · apply Filter.Eventually.of_forall;intro q
    rw [horizontalMode,norm_mul,fourier_apply,Circle.norm_coe,one_mul]

def partialVerticalSpectrum (m:ℤ) (v:TorusL2) (y:UnitAddCircle):ℂ:=
  ∫ x:UnitAddCircle,horizontalMode m v (x,y)

theorem partialVertical_memLp (m:ℤ) (v:TorusL2):MemLp (partialVerticalSpectrum m v) 2 volume:=by
  let H:=horizontalMode m v
  have hH:=horizontalMode_memLp m v
  have hH1:=hH.integrable (by norm_num)
  have hH2:Integrable (fun q=>‖H q‖^2) ((volume:Measure UnitAddCircle).prod volume):=by
    have h:=hH.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using h
  have hai:Integrable (partialVerticalSpectrum m v) volume:=hH1.integral_prod_right
  apply (memLp_two_iff_integrable_sq_norm hai.aestronglyMeasurable).mpr
  apply Integrable.mono' hH2.integral_prod_right
  · exact hai.aestronglyMeasurable.norm.pow _
  · have hA:=hH1.prod_left_ae
    have hB:=hH2.prod_left_ae
    filter_upwards [hA,hB] with y hy1 hy2
    have hν:MeasureTheory.MemLp (fun x:UnitAddCircle=>H (x,y)) 2 volume:=
      (memLp_two_iff_integrable_sq_norm hy1.aestronglyMeasurable).mpr hy2
    have h:=norm_integral_le_integral_norm (μ:=volume) (fun x:UnitAddCircle=>H (x,y))
    have h2:Real.HolderConjugate (2:ℝ) 2:=by norm_num [Real.holderConjugate_iff]
    have hha:MemLp (fun x:UnitAddCircle=>‖H (x,y)‖) (ENNReal.ofReal 2) volume:=by simpa using hν.norm
    have hb:MemLp (fun _:UnitAddCircle=>(1:ℝ)) (ENNReal.ofReal 2) volume:=memLp_const 1
    have hh:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume) h2
      (Filter.Eventually.of_forall fun x=>norm_nonneg (H (x,y))) (Filter.Eventually.of_forall fun _=>zero_le_one) hha hb
    simp only [mul_one,integral_const,smul_eq_mul] at hh
    norm_num [Measure.real_def,MeasureTheory.measure_univ] at hh
    rw [←Real.sqrt_eq_rpow] at hh
    have hs:=h.trans hh
    have hq:0≤∫ x:UnitAddCircle,‖H (x,y)‖^2:=integral_nonneg fun _=>sq_nonneg _
    have hsq:‖∫ x:UnitAddCircle,H (x,y)‖^2≤∫ x:UnitAddCircle,‖H (x,y)‖^2:=by
      have he:‖∫ x:UnitAddCircle,H (x,y)‖^2≤(√(∫ x:UnitAddCircle,‖H (x,y)‖^2))^2:=
         (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hs
      rwa [Real.sq_sqrt hq] at he
    change ‖‖partialVerticalSpectrum m v y‖^2‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hsq

#print axioms partialVertical_memLp
end
end ASEPTwoPin
