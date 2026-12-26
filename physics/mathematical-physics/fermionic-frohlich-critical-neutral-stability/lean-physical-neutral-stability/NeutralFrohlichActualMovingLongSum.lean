import NeutralFrohlichActualMovingLongCoordinate

/-! At a configuration whose moving radii have the stated actual
directional derivatives, the derivative of the full long field
is exactly the physical finite sum appearing in the scalar
commutator, almost everywhere in the field coordinate. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace NeutralFrohlichGram
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def movingCenter (x:ι→PhysSpace) (i j:ι) (l:Fin 3) (t:ℝ):PhysSpace :=
  x j+((if i=j then 1 else 0)*t:ℝ) • physBasis l

theorem actual_moving_long_sum_derivative_ae (x:ι→PhysSpace) (R:ι→ℝ) (hR:∀ i,0<R i)
    (r:ι→Fin 3→ι→ℝ→ℝ) (g:ι→ι→Fin 3→ℝ)
    (hr0:∀ i l j,r i l j 0=R j) (hr:∀ i l j,HasDerivAt (r i l j) (g i j l) 0)
    (i:ι) (l:Fin 3):
    ∀ᵐ y:PhysSpace ∂volume,HasDerivAt
      (fun t:ℝ=>∑ j,scaledShortProfile (r i l j t) (((r i l j t)⁻¹)^2) fixedRadialLong (movingCenter x i j l t) y)
      (∑ j,longCoordinateDerivative x R g i j l y) 0 := by
  have hnull(j:ι)(z:ℝ)(hz:0≤z):volume {y:PhysSpace|‖y-x j‖^2/(R j)^2=z}=0 :=
    measure_mono_null (actual_radius_value_sphere_subset (R j) z (hR j) hz (x j)) (Measure.addHaar_sphere volume (x j) _)
  have hsingle(j:ι): ∀ᵐ y:PhysSpace ∂volume,HasDerivAt
      (fun t:ℝ=>scaledShortProfile (r i l j t) (((r i l j t)⁻¹)^2) fixedRadialLong (movingCenter x i j l t) y)
      (longCoordinateDerivative x R g i j l y) 0 := by
    have ha:∀ᵐ y:PhysSpace ∂volume,‖y-x j‖^2/(R j)^2≠cutoffA := by
      rw [ae_iff];simpa using hnull j cutoffA (by norm_num [cutoffA])
    have hb:∀ᵐ y:PhysSpace ∂volume,‖y-x j‖^2/(R j)^2≠cutoffB := by
      rw [ae_iff];simpa using hnull j cutoffB (by norm_num [cutoffB])
    have hn:∀ᵐ y:PhysSpace ∂volume,y≠x j := by rw [ae_iff];simp
    filter_upwards [ha,hb,hn] with y ha hb hn
    have h:=actual_moving_long_coordinate_derivative (r i l j) (R j) (g i j l) (if i=j then 1 else 0)
      (hR j) (hr0 i l j) (hr i l j) (x j) y l hn ha hb
    by_cases hij:i=j <;> simpa [movingCenter,longCoordinateDerivative,hij] using h
  filter_upwards [eventually_all.mpr hsingle] with y hy
  exact HasDerivAt.fun_sum (fun j _=>hy j)

theorem actual_moving_long_scalar_error (x:ι→PhysSpace) (R:ι→ℝ) (hR:∀ i,0<R i)
    (hdisj:∀ i j,i≠j→Disjoint (Metric.ball (x i) (R i)) (Metric.ball (x j) (R j)))
    (r:ι→Fin 3→ι→ℝ→ℝ) (g:ι→ι→Fin 3→ℝ)
    (hr0:∀ i l j,r i l j 0=R j) (hr:∀ i l j,HasDerivAt (r i l j) (g i j l) 0)
    (hg:∀ i l,|g i i l|≤1/4):
    let H (i:ι)(l:Fin 3):=scaledShortProfile (R i) (R i)⁻¹ (fixedRadialH l) (x i)
    let Lpoint (i:ι)(l:Fin 3)(y:PhysSpace)(t:ℝ):=∑ j,scaledShortProfile (r i l j t)
      (((r i l j t)⁻¹)^2) fixedRadialLong (movingCenter x i j l t) y
    (∀ i l,Integrable (fun y=> H i l y*deriv (Lpoint i l y) 0) volume) ∧
    |∑ i,∑ l:Fin 3,∫ y,H i l y*deriv (Lpoint i l y) 0|≤
      fixedCommutatorScalarConst*(∑ i,(R i)⁻¹) := by
  dsimp only
  let H(i:ι)(l:Fin 3):=scaledShortProfile (R i) (R i)⁻¹ (fixedRadialH l) (x i)
  let Lpoint(i:ι)(l:Fin 3)(y:PhysSpace)(t:ℝ):=∑ j,scaledShortProfile (r i l j t)
      (((r i l j t)⁻¹)^2) fixedRadialLong (movingCenter x i j l t) y
  have he (i:ι)(l:Fin 3): (fun y=>H i l y*(∑ j,longCoordinateDerivative x R g i j l y))=ᵐ[volume]
      (fun y=>H i l y*deriv (Lpoint i l y) 0) := by
    filter_upwards [actual_moving_long_sum_derivative_ae x R hR r g hr0 hr i l] with y hy
    change _ = H i l y*deriv (Lpoint i l y) 0
    exact congrArg (fun v:ℝ=>H i l y*v) hy.deriv.symm
  obtain ⟨h1,h2⟩:=actual_scalar_long_pairing_bound x R hR hdisj g hg
  refine ⟨fun i l=>(h1 i l).congr (he i l),?_⟩
  have hEq: (∑ i,∑ l:Fin 3,∫ y,H i l y*deriv (Lpoint i l y) 0)=
      ∑ i,∑ l:Fin 3,∫ y,H i l y*(∑ j,longCoordinateDerivative x R g i j l y) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    exact integral_congr_ae (he i l).symm
  exact hEq ▸ h2

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_moving_long_sum_derivative_ae
#print axioms NeutralFrohlichGram.actual_moving_long_scalar_error
