import LondonActualNewtonPair

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I] {J:Type*} [Fintype J] [DecidableEq J]

/-- A physical charged cell of any size has the actual artificial
self-energy bound, with no supplied double-integrability or kernel cap. -/
theorem actual_london_physical_group_self_bound
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(hζ:Continuous ζ)
    (hζint:Integrable ζ μ)(hMass:(∫z,ζ z ∂μ)=1)(hPos:∀z,0≤ζ z)
    {B:ℝ}(hB:0≤B)(hCap:∀z,ζ z≤B)(x:J→E)(w:J→ℝ)(hW:∀j,|w j|≤1)
    {R:ℝ}(hR:0<R)(T:Finset J):
    londonCoulombEnergy μ (londonSignedDensity ζ w x (fun _=>R) T)≤
      (1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1))*((T.card:ℝ)^2)/R:=by
  let C:=1+(8/3:ℝ)*B*μ.real (closedBall (0:E) 1)
  have hC:0≤C:=by unfold C;positivity
  refine actual_london_group_self_energy_bound μ ζ w x (fun _=>R) ?_ T hC hR hW ?_
  · intro i j
    exact (actual_london_smear_pair_bound μ hDim ζ hζ hζint hMass hPos hB hCap (x i) (x j) hR hR).1
  · intro i _ j _
    have H:=(actual_london_smear_pair_bound μ hDim ζ hζ hζint hMass hPos hB hCap (x i) (x j) hR hR).2
    exact ⟨H.1,H.2.trans_eq (by ring)⟩

/-- Actual geometry: the supports of distinct localized ions and
assigned electrons are disjoint under adaptive site separation. -/
theorem actual_london_local_smear_separated
    (y:I→E)(s ell:I→ℝ)(M:ℝ)(hs:∀i,0<s i)
    (hsep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hSmall:∀i,(M+1)*ell i≤s i/100)
    (i j:I)(hij:i≠j)(u v:E)(hu:dist u (y i)≤ell i)(hv:dist v (y j)≤ell j):
    M*ell i+M*ell j≤dist u v:=by
  have H1:=hsep i j hij
  have H2:=hsep j i hij.symm
  rw [dist_comm (y j) (y i)] at H2
  have HT1:=dist_triangle (y i) u (y j)
  have HT2:=dist_triangle u v (y j)
  rw [dist_comm (y i) u] at HT1
  have H3:=hSmall i
  have H4:=hSmall j
  nlinarith only [H1,H2,HT1,HT2,H3,H4,hu,hv,hs i,hs j]

/-- Actual sum of softening losses for negative exterior electrons
against the ionic nuclei. The pointwise Newton theorem is classical
input, but uniqueness of every exceptional nuclear center, the full
kernel comparison, and the true n_F scaling are proved. -/
theorem actual_london_exterior_attraction_loss
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(hζ:Continuous ζ)
    (hζint:Integrable ζ μ)(hMass:(∫z,ζ z ∂μ)=1)(hPos:∀z,0≤ζ z)
    {B:ℝ}(hB:0≤B)(hCap:∀z,ζ z≤B)
    (hSupp:∀z,1≤‖z‖→ζ z=0)
    (hNewton:∀(x y:E)(r:ℝ),0 < r → x ≠ y → londonSmearPotential μ ζ y r x≤londonCoulombKernel x y)
    (hExterior:∀(x y:E)(r:ℝ),0 < r → r ≤ dist x y → londonSmearPotential μ ζ y r x=londonCoulombKernel x y)
    (y:I→E)(z:J→E)(s R:I→ℝ){U L:ℝ}(hU:0<U)(hL:0<L)
    (hs:∀i,0<s i)(hRad:∀i,0<R i)(hsep:∀i k,i≠k→s i≤dist (y i) (y k))
    (hSmall:∀i,R i+U≤s i/100)
    (hOut:∀i j,L/2≤dist (y i) (z j)):
    (∑i,∑j,(londonCoulombKernel (y i) (z j)-londonSmearPair μ ζ (y i) (z j) (R i) U))≤
      (2/L)*(Fintype.card J:ℝ):=by
  let d:=fun i j=>londonCoulombKernel (y i) (z j)-londonSmearPair μ ζ (y i) (z j) (R i) U
  have hNe(i:I)(j:J):y i≠z j:=by
    intro h
    have H:=hOut i j
    rw [h,dist_self] at H
    linarith
  have hBound(i:I)(j:J):d i j≤2/L:=by
    have hP:0≤londonSmearPair μ ζ (y i) (z j) (R i) U:=
      (actual_london_smear_pair_bound μ hDim ζ hζ hζint hMass hPos hB hCap (y i) (z j) (hRad i) hU).2.1
    have hK:londonCoulombKernel (y i) (z j)≤2/L:=by
      unfold londonCoulombKernel
      rw [←dist_eq_norm]
      have H:=inv_le_inv₀ (by linarith only [hOut i j,hL]:0<dist (y i) (z j)) (by positivity:0<L/2)
      exact ((H.mpr (hOut i j)).trans_eq (by field_simp [hL.ne']))
    unfold d
    linarith only [hP,hK]
  have hZero(i:I)(j:J)(h:z j∉ball (y i) (R i+U)):d i j=0:=by
    have hd:R i+U≤dist (y i) (z j):=by
      rw [dist_comm]
      exact not_lt.mp (fun hlt=>h (mem_ball.mpr hlt))
    have eq:=(actual_london_newton_pair_comparison μ hDim ζ hζ hζint hMass hPos hB hCap hSupp
      hNewton hExterior (y i) (z j) (hNe i j) (hRad i) hU).2 hd
    unfold d
    linarith only [eq]
  have hCol(j:J):(∑i,d i j)≤2/L:=by
    by_cases h:∃i,z j∈ball (y i) (R i+U)
    · obtain ⟨i,hi⟩:=h
      rw [Finset.sum_eq_single i]
      · exact hBound i j
      · intro k _ hk
        exact hZero k j (fun hh=>hk (actual_exterior_unique_neighborhood y s (fun i=>R i+U)
          hs hsep hSmall (z j) hh hi))
      · simp
    · have H:∀i,d i j=0:=fun i=>hZero i j (fun hh=>h ⟨i,hh⟩)
      simp only [H,Finset.sum_const_zero]
      positivity
  change (∑i,∑j,d i j)≤_
  rw [Finset.sum_comm]
  calc
    _≤∑j:J,2/L:=Finset.sum_le_sum (fun j _=>hCol j)
    _=_:=by simp [nsmul_eq_mul,mul_comm]

#print axioms actual_london_physical_group_self_bound
#print axioms actual_london_local_smear_separated
#print axioms actual_london_exterior_attraction_loss
end
end LondonLower
