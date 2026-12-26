import LondonActualSpinfulIMSPointwise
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

/-- Literal full Coulomb potential with distinct electron and nucleus
index sets. Diagonal inverse norms vanish by the usual totalized
inverse; collision sets are separately null in true physical measures. -/
def londonLiteralCoulombPotential (y:I→E)(q:J→E):ℝ:=
  -(∑i:I,∑j:J,londonCoulombKernel (y i) (q j))+
    (1/2:ℝ)*(∑i:I,∑k:I,londonCoulombKernel (y i) (y k))+
    (1/2:ℝ)*(∑j:J,∑k:J,londonCoulombKernel (q j) (q k))

lemma london_literal_coulomb_swap (x y:E):londonCoulombKernel x y=londonCoulombKernel y x:=by
  unfold londonCoulombKernel;rw [norm_sub_rev]

/-- Every genuine Coulomb term is integrable in the actual compact
complex wave, with true real and imaginary density readout. -/
theorem actual_london_complex_coulomb_integrable (hDim:Module.finrank ℝ E=3)
    (F:(J→E)→ℂ)(hF:Continuous F)(hFS:HasCompactSupport F)(y:I→E)(a:J→E):
    let ν:=londonManyMeasure μ J
    (∀i:I,∀j:J,Integrable (fun q=>londonCoulombKernel (y i) (a j+q j)*‖F q‖^2) ν)∧
    (∀j k:J,Integrable (fun q=>londonCoulombKernel (a j+q j) (a k+q k)*‖F q‖^2) ν)∧
    Integrable (fun q=>londonLiteralCoulombPotential y (fun j=>a j+q j)*‖F q‖^2) ν:=by
  intro ν
  let f:=fun q=>(F q).re
  let g:=fun q=>(F q).im
  have hf:Continuous f:=Complex.continuous_re.comp hF
  have hg:Continuous g:=Complex.continuous_im.comp hF
  have hfS:HasCompactSupport f:=hFS.comp_left (g:=Complex.re) (by simp)
  have hgS:HasCompactSupport g:=hFS.comp_left (g:=Complex.im) (by simp)
  have hN(i:I)(j:J):Integrable (fun q=>londonCoulombKernel (y i) (a j+q j)*‖F q‖^2) ν:=by
    have H1:=(actual_london_compact_nuclear_coulomb μ hDim f hf hfS j (a j) (y i)).1
    have H2:=(actual_london_compact_nuclear_coulomb μ hDim g hg hgS j (a j) (y i)).1
    simp_rw [london_literal_coulomb_swap (y i),london_complex_norm_sq_real_imag,mul_add]
    exact H1.add H2
  have hP(j k:J):Integrable (fun q=>londonCoulombKernel (a j+q j) (a k+q k)*‖F q‖^2) ν:=by
    by_cases h:j=k
    · subst k;simp [londonCoulombKernel]
    · have H1:=(actual_london_compact_pair_coulomb μ hDim f hf hfS j k h (a j) (a k)).1
      have H2:=(actual_london_compact_pair_coulomb μ hDim g hg hgS j k h (a j) (a k)).1
      simp_rw [london_complex_norm_sq_real_imag,mul_add];exact H1.add H2
  have hM:Integrable (fun q:J→E=>‖F q‖^2) ν:=((hF.memLp_of_hasCompactSupport hFS : MemLp F 2 ν).norm).integrable_sq
  refine ⟨hN,hP,?_⟩
  have A:Integrable (fun q:J→E=>∑i:I,∑j:J,londonCoulombKernel (y i) (a j+q j)*‖F q‖^2) ν:=
    integrable_finset_sum Finset.univ (fun i _=>integrable_finset_sum Finset.univ (fun j _=>hN i j))
  have B:Integrable (fun q:J→E=>(∑i:I,∑k:I,londonCoulombKernel (y i) (y k))*‖F q‖^2) ν:=hM.const_mul _
  have C:Integrable (fun q:J→E=>∑j:J,∑k:J,londonCoulombKernel (a j+q j) (a k+q k)*‖F q‖^2) ν:=
    integrable_finset_sum Finset.univ (fun j _=>integrable_finset_sum Finset.univ (fun k _=>hP j k))
  have H:=(A.neg.add (B.const_mul (1/2:ℝ))).add (C.const_mul (1/2:ℝ))
  convert H using 1
  funext q
  unfold londonLiteralCoulombPotential
  simp only [Pi.add_apply,Pi.neg_apply]
  simp_rw [←Finset.sum_mul]
  ring

lemma london_complex_site_slope_fderiv (F:(J→E)→ℂ)(hF:ContDiff ℝ 1 F)(q:J→E)(i:J)(v:E):
    londonComplexSiteSlope F q i v=fderiv ℝ F q (Pi.single i v):=by
  unfold londonComplexSiteSlope
  simp_rw [london_site_line_eq_add_single]
  have H:HasDerivAt (fun t:ℝ=>q+t•(Pi.single i v:J→E)) (Pi.single i v) 0:=by
    simpa only [one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i v:J→E)).const_add q)
  have HD:HasFDerivAt F (fderiv ℝ F q) (q+(0:ℝ)•(Pi.single i v:J→E)):=by simpa using ((hF.differentiable le_rfl) q).hasFDerivAt
  exact (HD.comp_hasDerivAt 0 H).deriv

theorem actual_london_complex_kinetic_integrable (F:(J→E)→ℂ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F)(i:J)(v:E):
    Integrable (fun q=>‖londonComplexSiteSlope F q i v‖^2) (londonManyMeasure μ J):=by
  simp_rw [london_complex_site_slope_fderiv F hF]
  have hC:Continuous (fun q:J→E=>fderiv ℝ F q (Pi.single i v)):=(hF.continuous_fderiv le_rfl).clm_apply continuous_const
  have hS:HasCompactSupport (fun q:J→E=>fderiv ℝ F q (Pi.single i v)):=
    (hFS.fderiv ℝ).comp_left (g:=fun A:(J→E)→L[ℝ]ℂ=>A (Pi.single i v)) (by simp)
  exact ((hC.memLp_of_hasCompactSupport hS : MemLp (fun q:J→E=>fderiv ℝ F q (Pi.single i v)) 2 (londonManyMeasure μ J)).norm).integrable_sq

lemma london_literal_shell_continuous (b:K→E)(χ:I→E→ℝ)(hχ:∀i,ContDiff ℝ 1 (χ i)):
    Continuous (londonLiteralShell b χ):=by
  have hD(i:I)(j:K)(x:E):deriv (fun t:ℝ=>χ i (x+t•b j)) 0=fderiv ℝ (χ i) x (b j):=by
    have HA:HasDerivAt (fun t:ℝ=>x+t•b j) (b j) 0:=by simpa only [one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const (b j)).const_add x)
    have HB:HasFDerivAt (χ i) (fderiv ℝ (χ i) x) (x+(0:ℝ)•b j):=by simpa using ((hχ i).differentiable le_rfl x).hasFDerivAt
    exact (HB.comp_hasDerivAt 0 HA).deriv
  unfold londonLiteralShell
  simp_rw [hD]
  exact continuous_const.mul (continuous_finset_sum _ (fun i _=>continuous_finset_sum _ (fun j _=>((hχ i).continuous_fderiv le_rfl).clm_apply continuous_const |>.pow 2)))

/-- Integration of the actual (not presumed bounded globally) IMS
correction against the compact physical wave. -/
theorem actual_london_literal_shell_integrable (b:K→E)(χ:I→E→ℝ)(hχ:∀i,ContDiff ℝ 1 (χ i))
    (F:(J→E)→ℂ)(hF:Continuous F)(hFS:HasCompactSupport F)(a:J→E):
    Integrable (fun q=>(∑i:J,londonLiteralShell b χ (a i+q i))*‖F q‖^2) (londonManyMeasure μ J):=by
  have hC:Continuous (fun q:J→E=>∑i:J,londonLiteralShell b χ (a i+q i)):=
    continuous_finset_sum _ (fun i _=>(london_literal_shell_continuous b χ hχ).comp (continuous_const.add (continuous_apply i)))
  have hFS2:HasCompactSupport (fun q:J→E=>‖F q‖^2):=hFS.comp_left (g:=fun z:ℂ=>‖z‖^2) (by simp)
  exact (hC.mul (hF.norm.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hFS2)

#print axioms actual_london_complex_coulomb_integrable
#print axioms actual_london_complex_kinetic_integrable
#print axioms actual_london_literal_shell_integrable
end
end LondonLower
