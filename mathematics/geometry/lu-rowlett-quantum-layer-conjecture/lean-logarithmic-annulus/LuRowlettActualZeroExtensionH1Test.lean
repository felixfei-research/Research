import LuRowlettActualWeakCurvatureVectorIdentity
open Set Filter Metric Real MeasureTheory ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Pointwise
namespace LuRowlettLogPotential
noncomputable section

/-- A plane test's actual zero extension has the specified weak partials
against any L² test with actual classical line derivatives. In particular
this includes all compactly supported smooth tests, not only tests supported
in the same annulus. -/
theorem annularTestGlobalWeakGradient (T:AnnularSmoothTest)
    (G Gx Gy:ℝ×ℝ→ℝ)
    (hG:MemLp G 2 planarMeasure) (hGx:MemLp Gx 2 planarMeasure) (hGy:MemLp Gy 2 planarMeasure)
    (hDx:∀ x y,HasDerivAt (fun t=>G (t,y)) (Gx (x,y)) x)
    (hDy:∀ x y,HasDerivAt (fun t=>G (x,t)) (Gy (x,y)) y):
    (∫ p,T.φ p*Gx p ∂planarMeasure)= -(∫ p,T.dx p*G p ∂planarMeasure) ∧
    (∫ p,T.φ p*Gy p ∂planarMeasure)= -(∫ p,T.dy p*G p ∂planarMeasure) := by
  have hA:Integrable (fun p=>T.dx p*G p) planarMeasure:=T.dxL2.integrable_mul hG
  have hB:Integrable (fun p=>T.φ p*Gx p) planarMeasure:=T.φL2.integrable_mul hGx
  have hC:Integrable (fun p=>T.dy p*G p) planarMeasure:=T.dyL2.integrable_mul hG
  have hD:Integrable (fun p=>T.φ p*Gy p) planarMeasure:=T.φL2.integrable_mul hGy
  let Ax:=fun p=>T.dx p*G p
  let Bx:=fun p=>T.φ p*Gx p
  let Ay:=fun p=>T.dy p*G p
  let By:=fun p=>T.φ p*Gy p
  have hx:∫ p,(Ax+Bx) p ∂planarMeasure=0:=by
    change ∫ p,(Ax+Bx) p ∂((volume:Measure ℝ).prod volume)=0
    rw [integral_prod_symm _ (hA.add hB)]
    apply integral_eq_zero_of_ae
    filter_upwards [(hA.add hB).prod_left_ae] with y hy
    exact actualLineCompactDerivativeIntegralZero (fun t=>T.φ (t,y)*G (t,y))
      (fun t=>(Ax+Bx) (t,y)) (fun t=>(T.derivX t y).mul (hDx t y)) hy
      (fun t ht=>by simp [testZeroBeyondX T t y ht])
      (fun t ht=>by
        obtain ⟨hz,hx,_⟩:=pairComplex_testSupport T (t,y) (pairComplexOutsideX t y ht)
        simp [Ax,Bx,hz,hx])
  have hy:∫ p,(Ay+By) p ∂planarMeasure=0:=by
    change ∫ p,(Ay+By) p ∂((volume:Measure ℝ).prod volume)=0
    rw [integral_prod _ (hC.add hD)]
    apply integral_eq_zero_of_ae
    filter_upwards [(hC.add hD).prod_right_ae] with x hx
    exact actualLineCompactDerivativeIntegralZero (fun t=>T.φ (x,t)*G (x,t))
      (fun t=>(Ay+By) (x,t)) (fun t=>(T.derivY x t).mul (hDy x t)) hx
      (fun t ht=>by simp [testZeroBeyondY T x t ht])
      (fun t ht=>by
        obtain ⟨hz,_,hy⟩:=pairComplex_testSupport T (x,t) (pairComplexOutsideY x t ht)
        simp [Ay,By,hz,hy])
  change (∫ p,T.dx p*G p+T.φ p*Gx p ∂planarMeasure)=0 at hx
  change (∫ p,T.dy p*G p+T.φ p*Gy p ∂planarMeasure)=0 at hy
  rw [integral_add hA hB] at hx
  rw [integral_add hC hD] at hy
  exact ⟨by linarith,by linarith⟩

#print axioms annularTestGlobalWeakGradient
end
end LuRowlettLogPotential
