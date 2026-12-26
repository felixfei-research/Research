import KleinGordonRegularPolePrimitive

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

/-- Fundamental theorem along a real-parameter complex affine path,
for a genuine complex primitive and a continuous derivative along it. -/
theorem affine_path_primitive_integral (P F : ℂ→Wiener) (a b : ℂ) (u v : ℝ)
    (hd : ∀ t∈uIcc u v,HasDerivAt P (F (a+(t:ℂ)*b)) (a+(t:ℂ)*b))
    (hc : ContinuousOn (fun t:ℝ=>F (a+(t:ℂ)*b)) (uIcc u v)) :
    (∫ t in u..v,b • F (a+(t:ℂ)*b))=P (a+(v:ℂ)*b)-P (a+(u:ℂ)*b) := by
  let H : ℝ→Wiener := fun t=>P (a+(t:ℂ)*b)
  let h : ℝ→Wiener := fun t=>b • F (a+(t:ℂ)*b)
  have hh (t : ℝ) (ht : t∈uIcc u v) : HasDerivAt H (h t) t := by
    let g : ℂ→ℂ := fun z=>a+z*b
    have hg : HasDerivAt g b (t:ℂ) := by
      simpa only [zero_add,one_mul,g] using (hasDerivAt_const (t:ℂ) a).add ((hasDerivAt_id (t:ℂ)).mul_const b)
    have he := (hd t ht).scomp (t:ℂ) hg
    have h0 : HasDerivAt (fun z:ℂ=>P (g z)) (h t) (t:ℂ) := he
    have hf := h0.complexToReal_fderiv'.comp_hasDerivAt t Complex.ofRealCLM.hasDerivAt
    simpa [H,g,Complex.ofRealCLM_apply] using hf
  have hi : IntervalIntegrable h volume u v := (continuousOn_const.smul hc).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hh hi

end KGActual
#print axioms KGActual.affine_path_primitive_integral
