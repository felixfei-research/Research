import LondonActualSpinfulIMSLocalization
import LondonActualIMSDensity
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I J K:Type*}[Fintype I][DecidableEq I][Fintype J][DecidableEq J][Fintype K][DecidableEq K]

def londonLiteralShell (b:I→E)(χ:K→E→ℝ)(x:E):ℝ:=
  (1/2:ℝ)*∑k:K,∑j:I,(deriv (fun t:ℝ=>χ k (x+t•b j)) 0)^2

def londonLiteralComplexEnergyDensity (b:I→E)(V:(J→E)→ℝ)(F:(J→E)→ℂ)(q:J→E):ℝ:=
  (1/2:ℝ)*(∑i:J,∑j:I,‖londonComplexSiteSlope F q i (b j)‖^2)+V q*‖F q‖^2

lemma london_site_line_value_zero (q:J→E)(i:J)(v:E):londonSiteLine q i v 0=q:=by simp [londonSiteLine]

lemma london_complex_line_differentiable (F:(J→E)→ℂ)(hF:ContDiff ℝ 1 F)(q:J→E)(i:J)(v:E):
    DifferentiableAt ℝ (fun t:ℝ=>F (londonSiteLine q i v t)) 0:=by
  have hL:HasDerivAt (fun t:ℝ=>londonSiteLine q i v t) (Pi.single i v:J→E) 0:=by
    simp_rw [london_site_line_eq_add_single]
    simpa only [one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i v:J→E)).const_add q)
  exact ((hF.differentiable le_rfl).differentiableAt.comp 0 hL.differentiableAt)

lemma london_cutoff_line_differentiable (χ:E→ℝ)(hχ:ContDiff ℝ 1 χ)(x v:E):
    DifferentiableAt ℝ (fun t:ℝ=>χ (x+t•v)) 0:=by
  exact (hχ.differentiable le_rfl).differentiableAt.comp 0
    ((((hasDerivAt_id (0:ℝ)).smul_const v).const_add x).differentiableAt)

lemma london_assignment_cutoff_line (χ:K→E→ℝ)(home:J→K)(q:J→E)(i:J)(v:E)(t:ℝ):
    londonAssignmentCutoff χ home (londonSiteLine q i v t)=
      imsCoordinateLine (fun a k=>χ k (q a)) (fun k u=>χ k (q i+u•v)) i home t:=by
  rw [actual_ims_coordinate_line_product]
  unfold londonAssignmentCutoff imsPartial londonSiteLine
  apply Finset.prod_congr rfl
  intro a _;by_cases h:a=i
  · subst a;simp
  · simp [h]

lemma london_localized_site_slope (χ:K→E→ℝ)(home:J→K)(F:(J→E)→ℂ)(q:J→E)(i:J)(v:E)
    (hχ:∀k,ContDiff ℝ 1 (χ k))(hF:ContDiff ℝ 1 F):
    londonComplexSiteSlope (fun x=>londonAssignmentCutoff χ home x • F x) q i v=
      imsProduct (fun a k=>χ k (q a)) home • londonComplexSiteSlope F q i v+
        imsPartial (fun a k=>χ k (q a)) (fun a k=>deriv (fun t:ℝ=>χ k (q a+t•v)) 0) i home • F q:=by
  have h:=actual_ims_localized_line_derivative (fun a k=>χ k (q a))
    (fun a k=>deriv (fun t:ℝ=>χ k (q a+t•v)) 0) (fun k t=>χ k (q i+t•v)) i home 0
    (fun k=>by simp) (fun k=>(london_cutoff_line_differentiable (χ k) (hχ k) (q i) v).hasDerivAt)
    (fun t=>F (londonSiteLine q i v t)) (londonComplexSiteSlope F q i v)
    (london_complex_line_differentiable F hF q i v).hasDerivAt
  simp only [london_site_line_value_zero] at h
  unfold londonComplexSiteSlope
  simp_rw [london_assignment_cutoff_line]
  exact h.deriv

/-- Literal spin component IMS identity on arbitrary physical Euclidean
coordinates: the correction is precisely the summed squares of the true
single-particle directional derivatives. -/
theorem actual_london_literal_IMS_pointwise (b:I→E)(χ:K→E→ℝ)(V:(J→E)→ℝ)(F:(J→E)→ℂ)(q:J→E)
    (hPart:∀x:E,∑k:K,(χ k x)^2=1)(hχ:∀k,ContDiff ℝ 1 (χ k))(hF:ContDiff ℝ 1 F):
    (∑home:J→K,londonLiteralComplexEnergyDensity b (fun x=>V x-∑i:J,londonLiteralShell b χ (x i))
      (fun x=>londonAssignmentCutoff χ home x • F x) q)=londonLiteralComplexEnergyDensity b V F q:=by
  let c: J→K→ℝ:=fun a k=>χ k (q a)
  let d:=fun (j:I) (a:J) (k:K)=>deriv (fun t:ℝ=>χ k (q a+t•b j)) 0
  have hc(a:J):∑k:K,(c a k)^2=1:=hPart (q a)
  have hd(j:I)(a:J):∑k:K,c a k*d j a k=0:=by
    have H:=actual_ims_one_particle_cross (fun k t=>χ k (q a+t•b j)) (d j a) 0
      (fun k=>(london_cutoff_line_differentiable (χ k) (hχ k) (q a) (b j)).hasDerivAt)
      (fun t=>hPart (q a+t•b j))
    simpa [c] using H
  have hNorm:∑home:J→K,‖londonAssignmentCutoff χ home q • F q‖^2=‖F q‖^2:=
    actual_ims_localized_norm_partition c hc (F q)
  have hK(i:J)(j:I):
      (∑home:J→K,‖londonComplexSiteSlope (fun x=>londonAssignmentCutoff χ home x • F x) q i (b j)‖^2)=
        ‖londonComplexSiteSlope F q i (b j)‖^2+(∑k:K,(d j i k)^2)*‖F q‖^2:=by
    simp_rw [london_localized_site_slope χ _ F q i (b j) hχ hF]
    exact actual_ims_coordinate_kinetic c (d j) hc (hd j) i _ (F q)
  unfold londonLiteralComplexEnergyDensity
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hNorm]
  rw [Finset.sum_comm]
  have H(i:J):
      (∑home:J→K,∑j:I,‖londonComplexSiteSlope (fun x=>londonAssignmentCutoff χ home x • F x) q i (b j)‖^2)=
        ∑j:I,(‖londonComplexSiteSlope F q i (b j)‖^2+(∑k:K,(d j i k)^2)*‖F q‖^2):=by
    rw [Finset.sum_comm];simp_rw [hK]
  simp_rw [H,Finset.sum_add_distrib,←Finset.sum_mul]
  unfold londonLiteralShell
  simp_rw [←Finset.mul_sum]
  have hSwap(i:J):(∑j:I,∑k:K,(d j i k)^2)=∑k:K,∑j:I,(deriv (fun t:ℝ=>χ k (q i+t•b j)) 0)^2:=by
    unfold d;rw [Finset.sum_comm]
  simp_rw [hSwap]
  ring

#print axioms actual_london_literal_IMS_pointwise
end
end LondonLower
