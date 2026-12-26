import LondonActualSignedGreenPointDivergence

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

lemma actual_london_soft_coulomb_symm (δ:ℝ)(x y:E):
    londonSoftCoulomb δ x y=londonSoftCoulomb δ y x:=by
  unfold londonSoftCoulomb
  rw [norm_sub_rev]

lemma actual_london_soft_gradient_antisymm (δ:ℝ)(x y:E):
    -londonSoftNewtonGradient δ y x=londonSoftNewtonGradient δ x y:=by
  unfold londonSoftNewtonGradient
  rw [actual_london_soft_coulomb_symm δ y x,←smul_neg,neg_sub]

theorem actual_london_soft_coulomb_spatial_derivative {δ:ℝ}(hd:0<δ)(x y:E):
    HasFDerivAt (fun u=>londonSoftCoulomb δ u y) (innerSL ℝ (londonSoftNewtonGradient δ x y)) x:=by
  have H:=actual_london_soft_newton_derivative hd y x
  convert H using 1
  · funext u
    exact actual_london_soft_coulomb_symm δ u y
  · rw [actual_london_soft_gradient_antisymm]

def londonSoftCoordinateGrad (δ:ℝ)(y e x:E):E:=
  (3*(londonSoftCoulomb δ x y)^2*inner ℝ e (y-x)) • londonSoftNewtonGradient δ x y-
    (londonSoftCoulomb δ x y)^3 • e

theorem actual_london_soft_coordinate_derivative {δ:ℝ}(hd:0<δ)(y e x:E):
    HasFDerivAt (fun u=>inner ℝ e (londonSoftNewtonGradient δ u y))
      (innerSL ℝ (londonSoftCoordinateGrad δ y e x)) x:=by
  have hK:=actual_london_soft_coulomb_spatial_derivative hd x y
  have hA:HasFDerivAt (fun u:E=>y-u) (-(ContinuousLinearMap.id ℝ E)) x:=by
    simpa using (hasFDerivAt_id x).const_sub y
  have hC:HasFDerivAt (fun u:E=>inner ℝ e (y-u)) (-innerSL ℝ e) x:=by
    convert (innerSL ℝ e).hasFDerivAt.comp x hA using 1
    ext v
    simp
  have H:HasFDerivAt (fun u=>londonSoftCoulomb δ u y^3 * inner ℝ e (y-u)) _ x:=(hK.pow 3).mul hC
  convert H using 1
  · funext u
    unfold londonSoftNewtonGradient
    rw [real_inner_smul_right]
  · ext v
    unfold londonSoftCoordinateGrad
    simp
    ring

theorem actual_london_soft_coordinate_grad_continuous {δ:ℝ}(hd:0<δ)(y e:E):
    Continuous (londonSoftCoordinateGrad δ y e):=by
  obtain ⟨hK,hG⟩:=actual_london_soft_newton_continuous hd y
  have hK':Continuous (fun x=>londonSoftCoulomb δ x y):=by
    convert hK using 1
    funext x
    exact actual_london_soft_coulomb_symm δ x y
  have hG':Continuous (fun x=>londonSoftNewtonGradient δ x y):=by
    convert hG.neg using 1
    funext x
    exact (actual_london_soft_gradient_antisymm δ x y).symm
  unfold londonSoftCoordinateGrad
  fun_prop

def londonSoftNewtonDensity (δ:ℝ)(y x:E):ℝ:=3*δ^2*(londonSoftCoulomb δ x y)^5

theorem actual_london_soft_newton_divergence
    (hDim:Module.finrank ℝ E=3){δ:ℝ}(hd:0<δ)(y x:E):
    (∑i:Fin (Module.finrank ℝ E),inner ℝ (stdOrthonormalBasis ℝ E i)
      (londonSoftCoordinateGrad δ y (stdOrthonormalBasis ℝ E i) x))=
      -londonSoftNewtonDensity δ y x:=by
  let b:=stdOrthonormalBasis ℝ E
  let K:=londonSoftCoulomb δ x y
  have hEq(i:Fin (Module.finrank ℝ E)):inner ℝ (b i) (londonSoftCoordinateGrad δ y (b i) x)=
      3*K^5*(inner ℝ (b i) (y-x))^2-K^3:=by
    unfold londonSoftCoordinateGrad londonSoftNewtonGradient
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one]
    unfold K
    ring
  have hSq:(∑i:Fin (Module.finrank ℝ E),(inner ℝ (b i) (y-x))^2)=‖y-x‖^2:=by
    have H:=b.sum_sq_norm_inner_right (y-x)
    simpa only [Real.norm_eq_abs,sq_abs] using H
  change (∑i,inner ℝ (b i) (londonSoftCoordinateGrad δ y (b i) x))=_
  simp_rw [hEq,Finset.sum_sub_distrib,←Finset.mul_sum,hSq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hDim,nsmul_eq_mul]
  norm_num
  unfold londonSoftNewtonDensity K londonSoftCoulomb
  have hp:0<δ^2+‖y-x‖^2:=by positivity
  have hs:=Real.sqrt_pos.2 hp
  have H:=Real.sq_sqrt hp.le
  field_simp [hs.ne']
  nlinarith only [H]

#print axioms actual_london_soft_coulomb_spatial_derivative
#print axioms actual_london_soft_coordinate_derivative
#print axioms actual_london_soft_coordinate_grad_continuous
#print axioms actual_london_soft_newton_divergence
end
end LondonLower
