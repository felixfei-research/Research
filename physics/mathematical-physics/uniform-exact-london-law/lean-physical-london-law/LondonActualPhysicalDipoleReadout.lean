import LondonActualFourierPairing

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Module
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]

def londonOneDipoleField (ζ:E→ℝ)(y:S→E)(s:S→ℝ)(p:S×Fin 3→ℝ)(i:S)(x:E)(k:Fin 3):ℝ:=
  p (i,k)*londonBlob ζ (y i) (s i/4) x

/-- Actual off-site negative Coulomb Hessian in orthonormal coordinates.
The same-site blocks are zero, not interpreted by a singular formula. -/
def londonHessianTensor (coord:E→Fin 3→ℝ)(y:S→E)(u v:S×Fin 3):ℝ:=
  if u.1=v.1 then 0 else
  (if u.2=v.2 then (1:ℝ) else 0)/(dist (y u.1) (y v.1))^3-
    3*(coord (y u.1) u.2-coord (y v.1) u.2)*(coord (y u.1) v.2-coord (y v.1) v.2)/
      (dist (y u.1) (y v.1))^5

lemma actual_london_hessian_symm (coord:E→Fin 3→ℝ)(y:S→E)(u v:S×Fin 3):
    londonHessianTensor coord y u v=londonHessianTensor coord y v u:=by
  unfold londonHessianTensor
  by_cases h:u.1=v.1
  · simp [h]
  · simp only [if_neg h,if_neg (Ne.symm h)]
    rw [dist_comm (y v.1) (y u.1)]
    by_cases h2:u.2=v.2
    · simp [h2];ring
    · simp [h2,Ne.symm h2];ring

/-- Classical Plancherel and measurable Fourier realization of each
actual field. The multiplier bound itself is proved, not a readout. -/
structure LondonFourierReadout (coord:E→Fin 3→ℝ)(F:E→Fin 3→ℝ):Prop where
  int : ∀k,Integrable (fun ξ=>(londonFourierComponent μ coord F ξ k).re^2+
      (londonFourierComponent μ coord F ξ k).im^2) μ
  meas : AEStronglyMeasurable (fun ξ=>londonLongitudinalSq (coord ξ)
      (londonFourierComponent μ coord F ξ)) μ
  plan : ∀k,(∫ ξ,(londonFourierComponent μ coord F ξ k).re^2+
      (londonFourierComponent μ coord F ξ k).im^2 ∂μ)=∫ x,(F x k)^2 ∂μ

theorem actual_london_one_dipole_field_weight (hDim:Module.finrank ℝ E=3)
    (ζ:E→ℝ)(y:S→E)(s:S→ℝ)(p:S×Fin 3→ℝ)(hs:∀i,0<s i)(i:S):
    (∑k,∫x,(londonOneDipoleField ζ y s p i x k)^2 ∂μ)=
      (64*(∫x,(ζ x)^2 ∂μ))*∑k,(s i^3)⁻¹*(p (i,k))^2:=by
  unfold londonOneDipoleField
  simp_rw [mul_pow,integral_const_mul,actual_london_blob_square μ hDim ζ (y i) (r:=s i/4) (div_pos (hs i) (by norm_num))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  field_simp [(hs i).ne']
  <;> ring

/-- Actual positive Fourier Coulomb form of full physical blob field
and the sum of individual self forms, both with the same N-independent
weighted bound, derived from Plancherel and genuine disjoint support. -/
theorem actual_london_dipole_full_self_bounds (hDim:Module.finrank ℝ E=3)
    (coord:E→Fin 3→ℝ)(ζ:E→ℝ)(y:S→E)(s:S→ℝ)(p:S×Fin 3→ℝ)
    (hs:∀i,0<s i)(hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ)
    (hFull:LondonFourierReadout μ coord (londonDipoleField ζ y s p))
    (hOne:∀i,LondonFourierReadout μ coord (londonOneDipoleField ζ y s p i)):
    let C:=(2*Real.pi)*(64*(∫ x,(ζ x)^2 ∂μ))
    let W:=weightedSq (fun u:S×Fin 3=>(s u.1^3)⁻¹) p
    (0≤londonFourierCoulomb μ coord (londonDipoleField ζ y s p) ∧
      londonFourierCoulomb μ coord (londonDipoleField ζ y s p)≤C*W) ∧
    (0≤∑i,londonFourierCoulomb μ coord (londonOneDipoleField ζ y s p i)) ∧
      (∑i,londonFourierCoulomb μ coord (londonOneDipoleField ζ y s p i))≤C*W:=by
  have hF:=actual_london_fourier_coulomb_bound μ coord _ hFull.int hFull.meas hFull.plan
  rw [actual_london_vector_field_weight μ hDim ζ y s p hs hSep hζ hInt] at hF
  have hO(i:S):=actual_london_fourier_coulomb_bound μ coord _ (hOne i).int (hOne i).meas (hOne i).plan
  dsimp
  refine ⟨⟨hF.1,hF.2.trans_eq (by ring)⟩,Finset.sum_nonneg (fun i _=>(hO i).1),?_⟩
  have H:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>(hO i).2)
  simp_rw [actual_london_one_dipole_field_weight μ hDim ζ y s p hs] at H
  rw [←Finset.mul_sum,←Finset.mul_sum] at H
  unfold weightedSq
  rw [Fintype.sum_prod_type]
  exact H.trans_eq (by ring)

#print axioms actual_london_hessian_symm
#print axioms actual_london_one_dipole_field_weight
#print axioms actual_london_dipole_full_self_bounds
end
end LondonLower
