import KleinGordonTransverseResolvent

open scoped ENNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

/-- Analytic dependence of the true Banach-space short-step inverse on an
analytic operator and forcing. The strict norm bound persists on a
parameter neighborhood; on that neighborhood the solution satisfies the
integral-operator equation exactly. -/
theorem analytic_volterra_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : ℂ→E→L[ℂ] E) (B : ℂ→E) (p0 : ℂ)
    (hA : AnalyticAt ℂ A p0) (hB : AnalyticAt ℂ B p0) (hsmall : ‖A p0‖<1) :
    ∃ G : ℂ→E, AnalyticAt ℂ G p0 ∧ ∀ᶠ p in nhds p0, G p=B p+A p (G p) := by
  let D : ℂ→E→L[ℂ] E := fun p=>1-A p
  let G : ℂ→E := fun p=>Ring.inverse (D p) (B p)
  have hD : AnalyticAt ℂ D p0 := analyticAt_const.sub hA
  have hu : IsUnit (D p0) := isUnit_one_sub_of_norm_lt_one hsmall
  have hinv : AnalyticAt ℂ Ring.inverse (D p0) := by
    exact analyticAt_inverse hu.unit
  have hInvD : AnalyticAt ℂ (fun p=>Ring.inverse (D p)) p0 := hinv.comp hD
  have hf : AnalyticAt ℂ G p0 := by
    exact AnalyticAt.comp (f:=fun p:ℂ=>(Ring.inverse (D p),B p)) (x:=p0)
      ((ContinuousLinearMap.apply ℂ E).flip.analyticAt_bilinear (Ring.inverse (D p0),B p0)) (hInvD.prod hB)
  refine ⟨G,hf,?_⟩
  have hev : ∀ᶠ p in nhds p0, ‖A p‖<1 := by
    exact hA.continuousAt.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds hsmall)
  filter_upwards [hev] with p hp
  have hunit : IsUnit (D p) := isUnit_one_sub_of_norm_lt_one hp
  have he : (D p) (G p)=B p := by
    change (D p) (Ring.inverse (D p) (B p))=_
    rw [←ContinuousLinearMap.mul_apply,Ring.mul_inverse_cancel _ hunit,ContinuousLinearMap.one_apply]
  change (1-A p) (G p)=B p at he
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply] at he
  exact sub_eq_iff_eq_add.mp he

end KGActual

#print axioms KGActual.analytic_volterra_inverse
