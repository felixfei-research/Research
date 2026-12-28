import LuRowlettActualOneDimTestBound
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

abbrev planarMeasure : Measure (ℝ×ℝ) := (volume:Measure ℝ).prod volume

theorem realL2SquareIntegrable {α:Type*} [MeasurableSpace α] {m:Measure α}
    (g:α→ℝ) (hg:MemLp g 2 m) : Integrable (fun x=>g x^2) m := by
  simpa [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hg.integrable_norm_rpow (by norm_num) (by norm_num)

theorem cauchyIntegralProducts {α:Type*} [MeasurableSpace α] {m:Measure α}
    (a b:α→ℝ) (ha:MemLp a 2 m) (hb:MemLp b 2 m) :
    (∫ x,|a x*b x| ∂m)≤Real.sqrt (∫ x,a x^2 ∂m)*Real.sqrt (∫ x,b x^2 ∂m) := by
  have h:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=m) Real.HolderConjugate.two_two
    (f:=fun x=>|a x|) (g:=fun x=>|b x|) (Eventually.of_forall (fun _=>abs_nonneg _)) (Eventually.of_forall (fun _=>abs_nonneg _))
    (by simpa using ha.abs) (by simpa using hb.abs)
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  simpa only [abs_mul,Real.rpow_two,sq_abs] using h

/-- Actual two-dimensional compact-support L4 estimate, proved by the two line
FTC estimates, Fubini and Cauchy–Schwarz. Only zero tails in the negative
coordinate directions and L² derivatives are required. -/
theorem planarL4Sobolev (φ dx dy:ℝ×ℝ→ℝ) (hφ:MemLp φ 2 planarMeasure)
    (hx:MemLp dx 2 planarMeasure) (hy:MemLp dy 2 planarMeasure)
    (hdx:∀ x y,HasDerivAt (fun t=>φ (t,y)) (dx (x,y)) x)
    (hdy:∀ x y,HasDerivAt (fun t=>φ (x,t)) (dy (x,y)) y)
    (c:ℝ) (hzeroX:∀ x≤c,∀ y,φ (x,y)=0) (hzeroY:∀ y≤c,∀ x,φ (x,y)=0) :
    MemLp φ 4 planarMeasure ∧
    Real.sqrt (∫ p,φ p^4 ∂planarMeasure)≤
      (∫ p,φ p^2 ∂planarMeasure)+(∫ p,dx p^2 ∂planarMeasure)+(∫ p,dy p^2 ∂planarMeasure) := by
  let A:=fun y:ℝ=>∫ x,|φ (x,y)*dx (x,y)|
  let B:=fun x:ℝ=>∫ y,|φ (x,y)*dy (x,y)|
  have hIx:Integrable (fun p=>φ p*dx p) planarMeasure:=hφ.integrable_mul hx
  have hIy:Integrable (fun p=>φ p*dy p) planarMeasure:=hφ.integrable_mul hy
  have hA:Integrable A volume:=hIx.abs.integral_prod_right
  have hB:Integrable B volume:=hIy.abs.integral_prod_left
  have hAnon:∀ y,0≤A y:=fun _=>integral_nonneg (fun _=>abs_nonneg _)
  have hBnon:∀ x,0≤B x:=fun _=>integral_nonneg (fun _=>abs_nonneg _)
  have hbound:∀ᵐ p∂planarMeasure,φ p^4≤4*(B p.1*A p.2):=by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hIx.prod_left_ae,
      Measure.quasiMeasurePreserving_fst.ae hIy.prod_right_ae] with p hpx hpy
    have hx2:φ p^2≤2*A p.2:=by
      simpa [A] using lineSquareBound (fun t=>φ (t,p.2)) (fun t=>dx (t,p.2))
        (fun t=>hdx t p.2) hpx c (fun t ht=>hzeroX t ht p.2) p.1
    have hy2:φ p^2≤2*B p.1:=by
      simpa [B] using lineSquareBound (fun t=>φ (p.1,t)) (fun t=>dy (p.1,t))
        (fun t=>hdy p.1 t) hpy c (fun t ht=>hzeroY t ht p.1) p.2
    have h:=mul_le_mul hx2 hy2 (sq_nonneg _) (mul_nonneg (by norm_num) (hAnon _))
    nlinarith only [h]
  have hG:Integrable (fun p=>4*(B p.1*A p.2)) planarMeasure:=(hB.mul_prod hA).const_mul _
  have hφ4:Integrable (fun p=>φ p^4) planarMeasure:=hG.mono'
    ((continuous_id.pow 4).comp_aestronglyMeasurable hφ.aestronglyMeasurable) (hbound.mono (fun p hp=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤φ p^4 by positivity)]; exact hp))
  have hMem:MemLp φ 4 planarMeasure:=by
    apply (integrable_norm_rpow_iff hφ.aestronglyMeasurable (by norm_num) (by norm_num)).1
    convert hφ4 using 1
    funext p
    rw [show (4:ℝ≥0∞).toReal=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs,←abs_pow,abs_of_nonneg (by positivity)]
  refine ⟨hMem,?_⟩
  let P:=∫ p,φ p^2 ∂planarMeasure
  let X:=∫ p,dx p^2 ∂planarMeasure
  let Y:=∫ p,dy p^2 ∂planarMeasure
  have hP:0≤P:=integral_nonneg (fun _=>sq_nonneg _)
  have hX:0≤X:=integral_nonneg (fun _=>sq_nonneg _)
  have hY:0≤Y:=integral_nonneg (fun _=>sq_nonneg _)
  have hAx:(∫ y,A y)≤Real.sqrt P*Real.sqrt X:=by
    rw [←integral_prod_symm (fun p=>|φ p*dx p|) hIx.abs]
    exact cauchyIntegralProducts φ dx hφ hx
  have hBy:(∫ x,B x)≤Real.sqrt P*Real.sqrt Y:=by
    rw [←integral_prod (fun p=>|φ p*dy p|) hIy.abs]
    exact cauchyIntegralProducts φ dy hφ hy
  have hmain:(∫ p,φ p^4 ∂planarMeasure)≤4*P*(Real.sqrt X*Real.sqrt Y):=by
    calc
      _≤∫ p,4*(B p.1*A p.2) ∂planarMeasure:=integral_mono_ae hφ4 hG hbound
      _=4*((∫ x,B x)*(∫ y,A y)):=by rw [integral_const_mul,integral_prod_mul]
      _≤4*((Real.sqrt P*Real.sqrt Y)*(Real.sqrt P*Real.sqrt X)):=mul_le_mul_of_nonneg_left
        (mul_le_mul hBy hAx (integral_nonneg hAnon) (by positivity)) (by norm_num)
      _=4*(Real.sqrt P)^2*(Real.sqrt X*Real.sqrt Y):=by ring
      _=4*P*(Real.sqrt X*Real.sqrt Y):=by rw [Real.sq_sqrt hP]
  have hxy:2*(Real.sqrt X*Real.sqrt Y)≤X+Y:=by
    nlinarith [sq_nonneg (Real.sqrt X-Real.sqrt Y),Real.sq_sqrt hX,Real.sq_sqrt hY]
  have hFinal:(∫ p,φ p^4 ∂planarMeasure)≤(P+X+Y)^2:=by
    calc
      _≤4*P*(Real.sqrt X*Real.sqrt Y):=hmain
      _≤2*P*(X+Y):=by nlinarith [mul_le_mul_of_nonneg_left hxy hP]
      _≤_:=by nlinarith [sq_nonneg P,sq_nonneg (X+Y)]
  exact (Real.sqrt_le_iff).2 ⟨by positivity,hFinal⟩

#print axioms planarL4Sobolev
end
end LuRowlettLogPotential
