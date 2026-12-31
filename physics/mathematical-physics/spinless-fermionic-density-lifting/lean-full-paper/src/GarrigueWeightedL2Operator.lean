import GarrigueWeightedFatou

noncomputable section
open scoped ENNReal NNReal Topology
open MeasureTheory Filter Set
namespace GarrigueFull
variable {X H:Type*} [MeasurableSpace X] {μ:Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def potentialWeightRoot (w:X→ℝ≥0∞) (x:X) := Real.sqrt (w x).toReal

theorem weightedRoot_square_integrand (w:X→ℝ≥0∞) {x:X} (hx:w x≠⊤) (u:X→H) :
    ‖potentialWeightRoot w x • u x‖ₑ^(2:ℝ) = w x*‖u x‖ₑ^(2:ℝ) := by
  unfold potentialWeightRoot
  rw [← ofReal_norm_eq_enorm,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),ENNReal.rpow_ofNat]
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx,ofReal_norm_eq_enorm,ENNReal.rpow_ofNat]

theorem weightedRoot_memLp (w:X→ℝ≥0∞) (hw:AEMeasurable w μ)
    (hfin:∀ᵐ x ∂μ,w x≠⊤) (u:X→H) (hu:AEStronglyMeasurable u μ)
    (hcost:weightedSquareLIntegral (μ:=μ) w u≠⊤) :
    MemLp (fun x=>potentialWeightRoot w x • u x) 2 μ := by
  have hroot : AEStronglyMeasurable (potentialWeightRoot w) μ :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable hw.ennreal_toReal).aestronglyMeasurable
  refine ⟨hroot.smul hu,?_⟩
  apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)).mpr
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_congr_ae (hfin.mono fun x hx=>weightedRoot_square_integrand w hx u)]
  exact lt_top_iff_ne_top.mpr hcost

theorem weightedRootLp_norm (w:X→ℝ≥0∞) (hfin:∀ᵐ x ∂μ,w x≠⊤)
    (u:X→H) (hu:MemLp (fun x=>potentialWeightRoot w x • u x) 2 μ) :
    ‖hu.toLp (fun x=>potentialWeightRoot w x • u x)‖ₑ^(2:ℝ) =
      weightedSquareLIntegral (μ:=μ) w u := by
  rw [← lp_square_lintegral]
  have h := hu.coeFn_toLp
  rw [lintegral_congr_ae (h.mono fun x hx=>show ‖(hu.toLp _) x‖ₑ^(2:ℝ)=_
      from by rw [hx])]
  exact lintegral_congr_ae (hfin.mono fun x hx=>weightedRoot_square_integrand w hx u)

theorem weightedRootLp_difference (w:X→ℝ≥0∞)
    (u v:X→H)
    (hu:MemLp (fun x=>potentialWeightRoot w x • u x) 2 μ)
    (hv:MemLp (fun x=>potentialWeightRoot w x • v x) 2 μ)
    (hfin:∀ᵐ x ∂μ,w x≠⊤) :
    ‖hu.toLp _-hv.toLp _‖ₑ^(2:ℝ) =
      weightedSquareLIntegral (μ:=μ) w (fun x=>u x-v x) := by
  rw [← lp_square_lintegral]
  have h := Lp.coeFn_sub (hu.toLp (fun x=>potentialWeightRoot w x • u x))
    (hv.toLp (fun x=>potentialWeightRoot w x • v x))
  have hv' := hv.coeFn_toLp
  have hu' := hu.coeFn_toLp
  apply lintegral_congr_ae
  filter_upwards [h,hv',hu',hfin] with x hx hvx hux hfx
  change ‖(hu.toLp _-hv.toLp _) x‖ₑ^(2:ℝ)=_
  rw [hx,Pi.sub_apply,hux,hvx,← smul_sub]
  exact weightedRoot_square_integrand w hfx (fun x=>u x-v x)

#print axioms weightedRoot_square_integrand
#print axioms weightedRoot_memLp
#print axioms weightedRootLp_norm
#print axioms weightedRootLp_difference
end GarrigueFull
