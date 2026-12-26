import NativeFockR99

/-! Scalar cross IBP sums are exactly the shift-induced scalar terms.
All finite sums are expanded with actual integrable profiles. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {ι:Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem scalar_short_overlap_sum (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X)(i:ι):
    (∫ y,shortSActual c0 α i X y*actualEllSum c0 α X y)=
      ∑ j,∫ y,shortSActual c0 α i X y*fixedEll X c0 α j y := by
  unfold actualEllSum
  simp_rw [Finset.mul_sum]
  exact integral_finset_sum _ (fun j _=>actual_shortS_ell_integrable c0 α hc0 hα X hx i j)

theorem scalar_shortH_overlap_sum (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X)(i:ι)(l:Fin 3):
    (∫ y,shortHActual c0 α i l X y*actualEllSum c0 α X y)=
      ∑ j,∫ y,shortHActual c0 α i l X y*fixedEll X c0 α j y := by
  unfold actualEllSum
  simp_rw [Finset.mul_sum]
  exact integral_finset_sum _ (fun j _=>actual_shortH_ell_integrable c0 α hc0 hα X hx i j l)

theorem scalar_resid_overlap_sum (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X):
    (∫ y,actualResidSum c0 α X y*actualEllSum c0 α X y)=
      ∑ i,∑ l:Fin 3,actualParticleRadiusDerivative X c0 α i i l*
        (∑ j,∫ y,shortDActual c0 α i l X y*fixedEll X c0 α j y) := by
  have hD(i:ι)(l:Fin 3):Integrable (fun y=>shortDActual c0 α i l X y*actualEllSum c0 α X y) volume :=
    (shortDActual_memLp c0 α hc0 hα X hx i l).integrable_mul (actual_ell_sum_memLp c0 α hc0 hα X hx)
  unfold actualResidSum
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun l _=>(hD i l).const_mul _))]
  apply Finset.sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun l _=>(hD i l).const_mul _)]
  apply Finset.sum_congr rfl;intro l _
  rw [integral_const_mul]
  unfold actualEllSum
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun j _=>actual_shortD_ell_integrable c0 α hc0 hα X hx i j l),Finset.mul_sum]

theorem actual_scalar_IBP_sum (P:(ι→PhysSpace)→ℝ)
    (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X):
    (∑ i,∑ j,crossScalarIBP P c0 α i j X)=
      -P X*(∑ i,∫ y,shortSActual c0 α i X y*actualEllSum c0 α X y)+
      P X*(∫ y,actualResidSum c0 α X y*actualEllSum c0 α X y)+
      (∑ i,∑ l:Fin 3,fderiv ℝ P X (electronicDirection i (physBasis l))*
        (∫ y,shortHActual c0 α i l X y*actualEllSum c0 α X y)) := by
  simp_rw [crossScalarIBP, mul_assoc (P X), mul_comm (fixedEll X c0 α _ _) (shortSActual c0 α _ X _),
    integral_const_mul]
  have hD(i j:ι)(l:Fin 3)(y:PhysSpace):
      shortDActual c0 α i l X y*(P X*fixedEll X c0 α j y)=
      P X*(shortDActual c0 α i l X y*fixedEll X c0 α j y):=by ring
  have hH(i j:ι)(l:Fin 3)(y:PhysSpace):
      shortHActual c0 α i l X y*(fderiv ℝ P X (electronicDirection i (physBasis l))*fixedEll X c0 α j y)=
      fderiv ℝ P X (electronicDirection i (physBasis l))*(shortHActual c0 α i l X y*fixedEll X c0 α j y):=by ring
  simp_rw [hD,hH,integral_const_mul,Finset.sum_add_distrib,scalar_short_overlap_sum c0 α hc0 hα X hx,
    scalar_shortH_overlap_sum c0 α hc0 hα X hx,scalar_resid_overlap_sum c0 α hc0 hα X hx]
  simp_rw [←neg_mul,←Finset.mul_sum]
  have hs(i:ι):
    (∑ j,∑ l:Fin 3,actualParticleRadiusDerivative X c0 α i i l*
      (P X*∫ y,shortDActual c0 α i l X y*fixedEll X c0 α j y))=
        P X*(∑ l:Fin 3,actualParticleRadiusDerivative X c0 α i i l*
      (∑ j,∫ y,shortDActual c0 α i l X y*fixedEll X c0 α j y)):=by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro l _
    simp_rw [←mul_assoc,←Finset.mul_sum,mul_comm (P X)]
  have ht(i:ι):
    (∑ j,∑ l:Fin 3,fderiv ℝ P X (electronicDirection i (physBasis l))*
      (∫ y,shortHActual c0 α i l X y*fixedEll X c0 α j y))=
    ∑ l:Fin 3,fderiv ℝ P X (electronicDirection i (physBasis l))*
      (∑ j,∫ y,shortHActual c0 α i l X y*fixedEll X c0 α j y):=by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  simp_rw [hs,ht,←Finset.mul_sum]

theorem actual_scalar_cross_IBP_sum_integral_zero (P:(ι→PhysSpace)→ℝ)(hP:ContDiff ℝ 1 P)
    (hc:HasCompactSupport P)(δ S c0 α:ℝ)(hδ:0<δ)(hS:0<S)(hc0:0<c0)(hα:0<α)
    (hsep:∀ X∈tsupport P,∀ i j:ι,i≠j→4*δ≤dist (X i) (X j))
    (hwin:∀ X∈tsupport P,∀ i:ι,‖X i‖+globalRadius c0 α≤S/4):
    Integrable (fun X=>∑ i,∑ j∈Finset.univ.erase i,crossScalarIBP P c0 α i j X) (particleVolume ι) ∧
    (∫ X,∑ i,∑ j∈Finset.univ.erase i,crossScalarIBP P c0 α i j X ∂particleVolume ι)=0 := by
  have h(i j:ι)(hj:j∈Finset.univ.erase i):=actual_cross_scalar_IBP P hP hc δ S c0 α hδ hS hc0 hα i j
    (Ne.symm (Finset.mem_erase.mp hj).1) (fun X hX=>hsep X hX i j (Ne.symm (Finset.mem_erase.mp hj).1))
    (fun X hX=>hwin X hX i)
  refine ⟨integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j hj=>(h i j hj).1)),?_⟩
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j hj=>(h i j hj).1))]
  apply Finset.sum_eq_zero;intro i _
  rw [integral_finset_sum _ (fun j hj=>(h i j hj).1)]
  exact Finset.sum_eq_zero (fun j hj=>(h i j hj).2)

theorem actual_scalar_IBP_with_self_correction (P:(ι→PhysSpace)→ℝ)
    (c0 α:ℝ)(hc0:0<c0)(hα:0<α)(X:ι→PhysSpace)(hx:Function.Injective X):
    (∑ i,∑ j∈Finset.univ.erase i,crossScalarIBP P c0 α i j X)=
      -P X*(∑ i,∫ y,shortSActual c0 α i X y*actualEllSum c0 α X y)+
      P X*(∫ y,actualResidSum c0 α X y*actualEllSum c0 α X y)+
      (∑ i,∑ l:Fin 3,fderiv ℝ P X (electronicDirection i (physBasis l))*
        (∫ y,shortHActual c0 α i l X y*actualEllSum c0 α X y))+
      P X*(frameRadiusCost X c0 α)*selfShortLongConst := by
  have he(i:ι): (∑ j,crossScalarIBP P c0 α i j X)=
      (∑ j∈Finset.univ.erase i,crossScalarIBP P c0 α i j X)+crossScalarIBP P c0 α i i X := by
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have H:=actual_scalar_IBP_sum P c0 α hc0 hα X hx
  simp_rw [he,Finset.sum_add_distrib,actual_self_scalar_IBP_value P c0 α hc0 hα X hx,←Finset.sum_mul,←Finset.mul_sum] at H
  change _ + -P X*frameRadiusCost X c0 α*selfShortLongConst = _ at H
  linarith only [H]

end NeutralFrohlichFock
