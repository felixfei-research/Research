import LondonActualRealDipoleCoordinates
import LondonActualPolarizationSplit
import LondonActualRadialC2DipoleBlob
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 22000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*}[Fintype S][DecidableEq S]

/-- Actual vector-space L² norm of the separated physical blob polarization.
This is the real-space norm (rather than coordinate Fourier integrability). -/
theorem actual_london_real_space_field_norm (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis (Fin 3) ℝ E)(ζ:E→ℝ)(y:S→E)(s:S→ℝ)(p:S×Fin 3→ℝ)
    (hs:∀i,0<s i)(hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hζ:∀z,1≤‖z‖→ζ z=0)(hInt:Integrable (fun x=>(ζ x)^2) μ):
    (∫x,‖londonPolarization (fun i=>londonBlob ζ (y i) (s i/4)) (londonDipoleDirection b p) x‖^2 ∂μ)=
      (64*(∫x,(ζ x)^2 ∂μ))*weightedSq (fun a:S×Fin 3=>(s a.1^3)⁻¹) p:=by
  let f:=fun i=>londonBlob ζ (y i) (s i/4)
  let d:=londonDipoleDirection b p
  have hSq(x:E):‖londonPolarization f d x‖^2=∑i,(f i x)^2*‖d i‖^2:=by
    unfold londonPolarization
    have hp(i:S)(hi:x∉ball (y i) (s i/4)):f i x=0:=
      actual_london_blob_support ζ (y i) (div_pos (hs i) (by norm_num)) hζ x hi
    by_cases h:∃i,x∈ball (y i) (s i/4)
    · obtain ⟨i,hi⟩:=h
      have ho(j:S)(hj:j≠i):f j x=0:=hp j (fun hx=>Set.disjoint_left.mp (actual_london_quarter_balls_disjoint y s hs hSep j i hj) hx hi)
      rw [Finset.sum_eq_single i,Finset.sum_eq_single i,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      · intro j _ hj;simp [ho j hj]
      · simp
      · intro j _ hj;simp [ho j hj]
      · simp
    · have hz(i:S):f i x=0:=hp i (fun hi=>h ⟨i,hi⟩)
      simp [hz]
  change (∫x,‖londonPolarization f d x‖^2 ∂μ)=_
  simp_rw [hSq]
  rw [integral_finset_sum _ (fun i _=>(actual_london_blob_square_integrable μ ζ (y i) (div_pos (hs i) (by norm_num)) hInt).mul_const _)]
  simp_rw [integral_mul_const]
  unfold d
  have hB(i:S):=(actual_london_blob_square μ hDim ζ (y i) (div_pos (hs i) (by norm_num:0<(4:ℝ))))
  simp_rw [hB,london_dipole_direction_norm]
  unfold weightedSq
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((s i/4)^3)⁻¹*(∫x,(ζ x)^2 ∂μ))*(∑k:Fin 3,(p (i,k))^2)=(64*(∫x,(ζ x)^2 ∂μ))*∑k:Fin 3,(s i^3)⁻¹*(p (i,k))^2
  rw [←Finset.mul_sum]
  field_simp [(hs i).ne']
  <;>ring

#print axioms actual_london_real_space_field_norm
end
end LondonLower
