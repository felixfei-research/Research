import IwaniecActualFourierLowerWitness

/-! Full real-Hilbert Euclidean transference for any actual finite CAR
family. The proof of periodic compact transfer is coefficient-generic,
including when the Hilbert space is the realification of complex forms. -/
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 120000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace IwaniecMartin
variable {n : ℕ}
local notation "d" => Fin (n+1)
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [FiniteDimensional ℝ U]
variable [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]

theorem literal_euclidean_CAR_primitive_unit_cube
    (B : d→U→L[ℝ]U)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (F G : ActualEuclideanC1Test d U) (c p : ℝ) (hc : c<1/2) (hp : 2<p)
    (hF : ActualCubeSupport c F.value) (hG : ActualCubeSupport c G.value)
    (hFj : ∀ j,ActualCubeSupport c (F.jet j)) (hGj : ∀ j,ActualCubeSupport c (G.jet j)) :
    let X := actualEuclideanExteriorContinuous B F
    let Y := actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) G
    (∫ x,‖X x+Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖X x-Y x‖^p)^(1/p) := by
  let φ := actualPeriodizedC1 F c hc hF hFj
  let ψ := actualPeriodizedC1 G c hc hG hGj
  let X := actualEuclideanExteriorContinuous B F
  let Y := actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) G
  let P (x : d→ℝ) := ‖X x+Y x‖^p
  let Q (x : d→ℝ) := ‖X x-Y x‖^p
  have hX : ActualCubeSupport c X := actual_euclidean_exterior_support _ F c hFj
  have hY : ActualCubeSupport c Y := actual_euclidean_exterior_support _ G c hGj
  have hP : ActualCubeSupport c P := by
    intro x hx
    simp only [P,hX x hx,hY x hx,add_zero,norm_zero,Real.zero_rpow (by linarith : p≠0)]
  have hQ : ActualCubeSupport c Q := by
    intro x hx
    simp only [Q,hX x hx,hY x hx,sub_zero,norm_zero,Real.zero_rpow (by linarith : p≠0)]
  have hPC : Continuous P := ((X.continuous.add Y.continuous).norm.rpow_const (fun _=>Or.inr (by linarith : 0≤p)))
  have hQC : Continuous Q := ((X.continuous.sub Y.continuous).norm.rpow_const (fun _=>Or.inr (by linarith : 0≤p)))
  have hiP := actual_fundamental_cube_integral_eq P c hc hP hPC
  have hiQ := actual_fundamental_cube_integral_eq Q c hc hQ hQC
  have h := literal_periodic_sharp_norm_from_actual_primitives B hCAR hExterior φ ψ p hp
  dsimp only at h
  have h1 (q : ActualTorus d) : ‖actualExteriorContinuous B φ q+
      actualExteriorContinuous (fun j=>(B j).adjoint) ψ q‖^p=actualPeriodize P q := rfl
  have h2 (q : ActualTorus d) : ‖actualExteriorContinuous B φ q-
      actualExteriorContinuous (fun j=>(B j).adjoint) ψ q‖^p=actualPeriodize Q q := rfl
  simp_rw [h1,h2,hiP,hiQ] at h
  exact h

theorem literal_euclidean_compact_CAR_primitive_norm
    (B : d→U→L[ℝ]U)
    (hCAR : ∀ i j v,(B i).adjoint (B j v)+B j ((B i).adjoint v)=if i=j then v else 0)
    (hExterior : ∀ i j v,B i (B j v)+B j (B i v)=0)
    (F G : ActualEuclideanC1Test d U) (c p : ℝ) (hc : 0≤c) (hp : 2<p)
    (hF : ActualCubeSupport c F.value) (hG : ActualCubeSupport c G.value)
    (hFj : ∀ j,ActualCubeSupport c (F.jet j)) (hGj : ∀ j,ActualCubeSupport c (G.jet j)) :
    let X := actualEuclideanExteriorContinuous B F
    let Y := actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) G
    (∫ x,‖X x+Y x‖^p)^(1/p)≤(p-1)*(∫ x,‖X x-Y x‖^p)^(1/p) := by
  let L := 4*(c+1)
  have hL : 0<L := by dsimp [L]; positivity
  have hC : c/L<1/2 := by
    apply (div_lt_iff₀ hL).mpr
    dsimp [L]
    linarith
  let F' := actualScaleEuclideanTest F L hL
  let G' := actualScaleEuclideanTest G L hL
  have hFs := actual_scaled_primitive_support F L c hL hF hFj
  have hGs := actual_scaled_primitive_support G L c hL hG hGj
  have h := literal_euclidean_CAR_primitive_unit_cube B hCAR hExterior F' G' (c/L) p hC hp hFs.1 hGs.1 hFs.2 hGs.2
  dsimp only at h
  let X := actualEuclideanExteriorContinuous B F
  let Y := actualEuclideanExteriorContinuous (fun j=>(B j).adjoint) G
  let A := (L ^ Module.finrank ℝ (d→ℝ))⁻¹
  have hA : 0<A := inv_pos.mpr (pow_pos hL _)
  have hP : (∫ x,‖X (L • x)+Y (L • x)‖^p)=A*(∫ x,‖X x+Y x‖^p) :=
    Measure.integral_comp_smul_of_nonneg volume (fun x=>‖X x+Y x‖^p) L (hR:=hL.le)
  have hQ : (∫ x,‖X (L • x)-Y (L • x)‖^p)=A*(∫ x,‖X x-Y x‖^p) :=
    Measure.integral_comp_smul_of_nonneg volume (fun x=>‖X x-Y x‖^p) L (hR:=hL.le)
  change (∫ x,‖X (L • x)+Y (L • x)‖^p)^(1/p)≤
    (p-1)*(∫ x,‖X (L • x)-Y (L • x)‖^p)^(1/p) at h
  rw [hP,hQ,Real.mul_rpow hA.le (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)),
    Real.mul_rpow hA.le (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _))] at h
  have he : 0<A^(1/p) := Real.rpow_pos_of_pos hA _
  rw [mul_left_comm (p-1) (A^(1/p))] at h
  exact le_of_mul_le_mul_left h he

#print axioms IwaniecMartin.literal_euclidean_CAR_primitive_unit_cube
#print axioms IwaniecMartin.literal_euclidean_compact_CAR_primitive_norm
end IwaniecMartin
