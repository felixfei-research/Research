import SteklovSmoothRadialJet

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal Pointwise Topology Interval
namespace SharpSteklov

theorem steklov_weighted_interval_lintegral {R : ℝ} (hR : 0<R)
    (f : ℝ→ℝ) (hf : Continuous f) (hn : ∀ x∈Icc (0:ℝ) R,0≤f x) :
    ENNReal.ofReal (∫ x in (0:ℝ)..R,x*f x) =
      ∫⁻ x in Ioo (0:ℝ) R, ENNReal.ofReal x*ENNReal.ofReal (f x) := by
  have hC : Continuous (fun x=>x*f x):=continuous_id.mul hf
  rw [intervalIntegral.integral_of_le hR.le]
  have hI : IntegrableOn (fun x=>x*f x) (Ioc (0:ℝ) R) := (hC.intervalIntegrable 0 R).1
  rw [ofReal_integral_eq_lintegral_ofReal hI]
  · have hset : Ioc (0:ℝ) R =ᵐ[(volume : Measure ℝ)] Ioo 0 R :=
      (Ioc_ae_eq_Icc (μ:=volume)).trans (Ioo_ae_eq_Icc (μ:=volume)).symm
    rw [Measure.restrict_congr_set hset]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    rw [ENNReal.ofReal_mul hx.1.le]
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact mul_nonneg hx.1.le (hn x ⟨hx.1.le,hx.2⟩)

theorem steklov_weighted_interval_nonneg {R : ℝ} (hR : 0<R)
    (f : ℝ→ℝ) (hn : ∀ x∈Icc (0:ℝ) R,0≤f x) :
    0≤∫ x in (0:ℝ)..R,x*f x := by
  apply intervalIntegral.integral_nonneg hR.le
  intro x hx
  exact mul_nonneg hx.1 (hn x hx)

theorem steklov_weighted_trace_lintegral {R m M δ : ℝ}
    (hm : 0<m) (hmR : m≤R) (hRM : R≤M) (hδ : 0<δ) (hδ2 : δ≤1/2)
    (f df : ℝ→ℝ) (hf : Continuous f) (hd : Continuous df)
    (hderiv : ∀ x, HasDerivAt f (df x) x) :
    ENNReal.ofReal (δ*m^2)*ENNReal.ofReal ((f R)^2) ≤
      ENNReal.ofReal 4*(∫⁻ x in Ioo (0:ℝ) R,ENNReal.ofReal x*ENNReal.ofReal ((f x)^2))+
      ENNReal.ofReal (2*δ^2*M^2)*(∫⁻ x in Ioo (0:ℝ) R,ENNReal.ofReal x*ENNReal.ofReal ((df x)^2)) := by
  have hR : 0<R := hm.trans_le hmR
  have hF := steklov_weighted_interval_nonneg hR (fun x=>(f x)^2) (fun x _=>sq_nonneg _)
  have hD := steklov_weighted_interval_nonneg hR (fun x=>(df x)^2) (fun x _=>sq_nonneg _)
  have H := ENNReal.ofReal_le_ofReal (steklov_weighted_radial_trace hm hmR hRM hδ hδ2 f df hf hd hderiv)
  rw [ENNReal.ofReal_mul (by positivity : 0≤δ*m^2),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
    ENNReal.ofReal_mul (by positivity : 0≤2*δ^2*M^2),
    steklov_weighted_interval_lintegral hR _ (hf.pow 2) (fun x _=>sq_nonneg _),
    steklov_weighted_interval_lintegral hR _ (hd.pow 2) (fun x _=>sq_nonneg _)] at H
  exact H

theorem steklov_weighted_coercive_lintegral {R : ℝ} (hR : 0<R)
    (f df : ℝ→ℝ) (hf : Continuous f) (hd : Continuous df)
    (hderiv : ∀ x, HasDerivAt f (df x) x) :
    (∫⁻ x in Ioo (0:ℝ) R,ENNReal.ofReal x*ENNReal.ofReal ((f x)^2)) ≤
      ENNReal.ofReal (R^2)*ENNReal.ofReal ((f R)^2)+
      ENNReal.ofReal (R^2)*(∫⁻ x in Ioo (0:ℝ) R,ENNReal.ofReal x*ENNReal.ofReal ((df x)^2)) := by
  have hD := steklov_weighted_interval_nonneg hR (fun x=>(df x)^2) (fun x _=>sq_nonneg _)
  have H:=ENNReal.ofReal_le_ofReal (steklov_radial_coercive hR f df hf hd hderiv)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (sq_nonneg R),ENNReal.ofReal_mul (sq_nonneg R),
    steklov_weighted_interval_lintegral hR _ (hf.pow 2) (fun x _=>sq_nonneg _),
    steklov_weighted_interval_lintegral hR _ (hd.pow 2) (fun x _=>sq_nonneg _)] at H
  exact H

#print axioms steklov_weighted_interval_lintegral
#print axioms steklov_weighted_trace_lintegral
#print axioms steklov_weighted_coercive_lintegral

end SharpSteklov
