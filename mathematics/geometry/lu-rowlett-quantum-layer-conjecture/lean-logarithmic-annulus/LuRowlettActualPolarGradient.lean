import LuRowlettActualRectanglePoincare
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

def closedAnnulus : Set ℂ:={w|1≤‖w‖ ∧ ‖w‖≤2}
def closedPolarRectangle : Set (ℝ×ℝ):=Icc 1 2×ˢ Icc (-Real.pi) Real.pi

def radialUnit (θ:ℝ):ℂ:=(Real.cos θ:ℂ)+(Real.sin θ:ℂ)*Complex.I
def angularUnit (θ:ℝ):ℂ:=(-Real.sin θ:ℂ)+(Real.cos θ:ℂ)*Complex.I

theorem polarPointRadialUnit (r θ:ℝ):polarPoint r θ=(r:ℂ)*radialUnit θ:=by
  simp [polarPoint,radialUnit,Complex.polarCoord_symm_apply]

theorem polarPointClosedAnnulus (p:ℝ×ℝ) (hp:p∈closedPolarRectangle):
    polarPoint p.1 p.2∈closedAnnulus:=by
  have he:‖polarPoint p.1 p.2‖=p.1:=by
    unfold polarPoint
    rw [Complex.norm_polarCoord_symm,abs_of_nonneg (by linarith [hp.1.1])]
  exact ⟨by rw [he];exact hp.1.1,by rw [he];exact hp.1.2⟩

theorem radialUnitDeriv (θ:ℝ):HasDerivAt radialUnit (angularUnit θ) θ:=by
  have hc:HasDerivAt (fun t:ℝ=>(Real.cos t:ℂ)) (-Real.sin θ:ℂ) θ:=by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
  have hs:HasDerivAt (fun t:ℝ=>(Real.sin t:ℂ)) (Real.cos θ:ℂ) θ:=by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)
  exact hc.add (hs.mul_const Complex.I)

theorem polarPointDerivR (r θ:ℝ):HasDerivAt (fun t=>polarPoint t θ) (radialUnit θ) r:=by
  have he:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (Complex.ofRealCLM.hasFDerivAt (x:=r)).hasDerivAt
  simpa only [polarPointRadialUnit,one_mul] using he.mul_const (radialUnit θ)

theorem polarPointDerivTheta (r θ:ℝ):HasDerivAt (fun t=>polarPoint r t) ((r:ℂ)*angularUnit θ) θ:=by
  simpa only [polarPointRadialUnit] using (radialUnitDeriv θ).const_mul (r:ℂ)

def actualPolarPullback (F:ℂ→ℝ) (p:ℝ×ℝ):ℝ:=F (polarPoint p.1 p.2)
def actualPolarGradR (F:ℂ→ℝ) (p:ℝ×ℝ):ℝ:=fderiv ℝ F (polarPoint p.1 p.2) (radialUnit p.2)
def actualPolarGradTheta (F:ℂ→ℝ) (p:ℝ×ℝ):ℝ:=fderiv ℝ F (polarPoint p.1 p.2) ((p.1:ℂ)*angularUnit p.2)

theorem actualPolarPullbackDerivR (F:ℂ→ℝ) (r θ:ℝ) (hF:DifferentiableAt ℝ F (polarPoint r θ)):
    HasDerivAt (fun t=>actualPolarPullback F (t,θ)) (actualPolarGradR F (r,θ)) r:=
  hF.hasFDerivAt.comp_hasDerivAt r (polarPointDerivR r θ)

theorem actualPolarPullbackDerivTheta (F:ℂ→ℝ) (r θ:ℝ) (hF:DifferentiableAt ℝ F (polarPoint r θ)):
    HasDerivAt (fun t=>actualPolarPullback F (r,t)) (actualPolarGradTheta F (r,θ)) θ:=
  hF.hasFDerivAt.comp_hasDerivAt θ (polarPointDerivTheta r θ)

theorem actualPolarPullbackContinuous (F:ℂ→ℝ) (hF:ContinuousOn F closedAnnulus):
    ContinuousOn (actualPolarPullback F) closedPolarRectangle := by
  have hp:Continuous (fun p:ℝ×ℝ=>polarPoint p.1 p.2):=by
    unfold polarPoint; simp only [Complex.polarCoord_symm_apply]; fun_prop
  exact hF.comp hp.continuousOn polarPointClosedAnnulus

theorem actualPolarGradientContinuous (F:ℂ→ℝ) (hF:ContinuousOn (fderiv ℝ F) closedAnnulus):
    ContinuousOn (actualPolarGradR F) closedPolarRectangle ∧
    ContinuousOn (actualPolarGradTheta F) closedPolarRectangle := by
  have hp:Continuous (fun p:ℝ×ℝ=>polarPoint p.1 p.2):=by
    unfold polarPoint; simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hR:Continuous (fun p:ℝ×ℝ=>radialUnit p.2):=by unfold radialUnit;fun_prop
  have hT:Continuous (fun p:ℝ×ℝ=>(p.1:ℂ)*angularUnit p.2):=by unfold angularUnit;fun_prop
  exact ⟨(hF.comp hp.continuousOn polarPointClosedAnnulus).clm_apply hR.continuousOn,
    (hF.comp hp.continuousOn polarPointClosedAnnulus).clm_apply hT.continuousOn⟩

theorem actualPolarGradientBound (F:ℂ→ℝ) (r θ:ℝ) (hr:1≤r ∧ r≤2):
    ‖actualPolarGradR F (r,θ)‖^2≤‖complexPartial F 1 (polarPoint r θ)‖^2+
        ‖complexPartial F Complex.I (polarPoint r θ)‖^2 ∧
    ‖actualPolarGradTheta F (r,θ)‖^2≤4*(‖complexPartial F 1 (polarPoint r θ)‖^2+
        ‖complexPartial F Complex.I (polarPoint r θ)‖^2) := by
  let L:=fderiv ℝ F (polarPoint r θ)
  let x:=L 1
  let y:=L Complex.I
  have hrunit: L (radialUnit θ)=Real.cos θ*x+Real.sin θ*y:=by
    rw [show radialUnit θ=Real.cos θ • (1:ℂ)+Real.sin θ • Complex.I by simp [radialUnit,Complex.real_smul],
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have htunit: L ((r:ℂ)*angularUnit θ)=r*((-Real.sin θ)*x+Real.cos θ*y):=by
    rw [show (r:ℂ)*angularUnit θ=r • ((-Real.sin θ) • (1:ℂ)+Real.cos θ • Complex.I) by simp [angularUnit,Complex.real_smul];ring,
      map_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  change ‖L (radialUnit θ)‖^2≤‖x‖^2+‖y‖^2 ∧ ‖L ((r:ℂ)*angularUnit θ)‖^2≤4*(‖x‖^2+‖y‖^2)
  rw [hrunit,htunit]
  simp only [Real.norm_eq_abs,sq_abs]
  have hRad:(Real.cos θ*x+Real.sin θ*y)^2≤x^2+y^2:=by
    nlinarith only [sq_nonneg (Real.sin θ*x-Real.cos θ*y),
      congrArg (fun t=>t*(x^2+y^2)) (Real.sin_sq_add_cos_sq θ)]
  have hAng:((-Real.sin θ)*x+Real.cos θ*y)^2≤x^2+y^2:=by
    nlinarith only [sq_nonneg (Real.cos θ*x+Real.sin θ*y),
      congrArg (fun t=>t*(x^2+y^2)) (Real.sin_sq_add_cos_sq θ)]
  refine ⟨hRad,?_⟩
  rw [mul_pow]
  have hr2:r^2≤4:=by nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (show 0≤r+2 by linarith [hr.1])]
  exact mul_le_mul hr2 hAng (sq_nonneg _) (by norm_num)

#print axioms actualPolarPullbackDerivR
#print axioms actualPolarGradientBound
end
end LuRowlettLogPotential
