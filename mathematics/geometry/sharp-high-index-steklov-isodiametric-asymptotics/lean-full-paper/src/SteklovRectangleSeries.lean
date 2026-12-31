import SteklovAxisParametric
import SteklovAxisDerivative
import SteklovNonnegativeSeriesIntegral
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace SharpSteklov
open EndoConnected
set_option maxHeartbeats 3000000
def steklovRectEnergy (a b : ℝ) (f : ℝ×ℝ→ℝ) : ℝ :=
  ∫ z, (fderiv ℝ f z (1,0))^2+(fderiv ℝ f z (0,1))^2 ∂endoRectVolume a b
def steklovRectLongTrace (a b : ℝ) (f : ℝ×ℝ→ℝ) : ℝ :=
  (∫ x in Icc 0 a,(f (x,0))^2)+(∫ x in Icc 0 a,(f (x,b))^2)
def steklovRectCoeffEnergy (a b : ℝ) (f : ℝ×ℝ→ℝ) (n : ℕ) : ℝ :=
  ∫ y in Icc 0 b, (steklovRectCoeffD a f n y)^2+(endoModeFreq a false n*steklovRectCoeff a f n y)^2

theorem steklov_rect_longTrace_series {a : ℝ} (ha : 0<a) (b : ℝ) {f : ℝ×ℝ→ℝ} (hf : Continuous f) :
    Summable (fun n=>steklovRectCoeff a f n 0 ^2+steklovRectCoeff a f n b ^2) ∧
    (∑' n,(steklovRectCoeff a f n 0 ^2+steklovRectCoeff a f n b ^2))=steklovRectLongTrace a b f := by
  obtain ⟨h0,H0⟩:=steklov_axis_parseval ha false (hf.comp (continuous_id.prodMk continuous_const) : Continuous (fun x=>f (x,0)))
  obtain ⟨hb,Hb⟩:=steklov_axis_parseval ha false (hf.comp (continuous_id.prodMk continuous_const) : Continuous (fun x=>f (x,b)))
  refine ⟨h0.add hb,?_⟩
  have H := (h0.tsum_add hb).trans (congrArg₂ (·+·) H0 Hb)
  simpa only [Function.comp_def, steklovRectLongTrace, steklovRectCoeff] using H

theorem steklov_rect_energy_series {a : ℝ} (ha : 0<a) (b : ℝ) {f : ℝ×ℝ→ℝ} (hf : ContDiff ℝ 1 f) :
    Summable (steklovRectCoeffEnergy a b f) ∧
    (∑' n,steklovRectCoeffEnergy a b f n)=steklovRectEnergy a b f := by
  let μ:=(volume:Measure ℝ).restrict (Icc 0 a)
  let ν:=(volume:Measure ℝ).restrict (Icc 0 b)
  let dx:=fun z : ℝ×ℝ=>fderiv ℝ f z (1,0)
  let dy:=fun z : ℝ×ℝ=>fderiv ℝ f z (0,1)
  have hdx : Continuous dx:=endo_rect_actual_partial_cont hf _
  have hdy : Continuous dy:=endo_rect_actual_partial_cont hf _
  let A (n : ℕ) (y : ℝ):=(steklovRectCoeff a dy n y)^2
  let B (n : ℕ) (y : ℝ):=(endoModeFreq a false n*steklovRectCoeff a f n y)^2
  let GX (y : ℝ):=∫ x,(dx (x,y))^2 ∂μ
  let GY (y : ℝ):=∫ x,(dy (x,y))^2 ∂μ
  have hGY : Integrable GY ν := (endo_rect_cont_integrable (a:=a) (b:=b) (hdy.pow 2)).integral_prod_right
  have hGX : Integrable GX ν := (endo_rect_cont_integrable (a:=a) (b:=b) (hdx.pow 2)).integral_prod_right
  have hA (n : ℕ) : Continuous (A n):=(steklov_axis_parametric_cont a dy hdy n).pow 2
  have hB (n : ℕ) : Continuous (B n):=(continuous_const.mul (steklov_axis_parametric_cont a f hf.continuous n)).pow 2
  have HA (y : ℝ) : Summable (fun n=>A n y) ∧(∑' n,A n y)=GY y :=
    steklov_axis_parseval ha false (hdy.comp (continuous_id.prodMk continuous_const))
  have HB (y : ℝ) : Summable (fun n=>B n y) ∧(∑' n,B n y)=GX y :=
    steklov_axis_dx_parseval ha (fun x=>f (x,y)) (fun x=>dx (x,y))
      (hf.continuous.comp (continuous_id.prodMk continuous_const)) (hdx.comp (continuous_id.prodMk continuous_const))
      (fun x=>endo_rect_actual_dx hf x y)
  have H:=steklov_integral_nonneg_tsum (μ:=ν) (fun n y=>A n y+B n y) (fun y=>GY y+GX y)
    (fun n=>((hA n).add (hB n)).measurable) (fun n y=>by unfold A B;positivity)
    (fun n=>((hA n).add (hB n)).continuousOn.integrableOn_compact isCompact_Icc)
    (hGY.add hGX) (fun y=>(HA y).1.add (HB y).1)
    (fun y=>by rw [(HA y).1.tsum_add (HB y).1,(HA y).2,(HB y).2])
  refine ⟨H.1,?_⟩
  change (∑' n,∫ y,A n y+B n y ∂ν)=_
  rw [H.2,integral_add hGY hGX]
  unfold GX GY steklovRectEnergy endoRectVolume
  rw [←integral_prod_symm _ (endo_rect_cont_integrable (a:=a) (b:=b) (hdy.pow 2)),
    ←integral_prod_symm _ (endo_rect_cont_integrable (a:=a) (b:=b) (hdx.pow 2))]
  change _=∫ z,dx z^2+dy z^2 ∂endoRectVolume a b
  rw [integral_add (endo_rect_cont_integrable (a:=a) (b:=b) (hdx.pow 2)) (endo_rect_cont_integrable (a:=a) (b:=b) (hdy.pow 2))]
  ac_rfl
#print axioms steklov_rect_longTrace_series
#print axioms steklov_rect_energy_series
end SharpSteklov
