import LondonActualSmearPair

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- Actual Fubini comparison of the two physical charge blobs from
the classical single radial Newton potential inequalities. The
remaining classical Newton theorem is explicit in hNewton/hExterior. -/
theorem actual_london_newton_pair_comparison
    (hDim:Module.finrank ℝ E=3)(ζ:E→ℝ)(hζ:Continuous ζ)
    (hζint:Integrable ζ μ)(hMass:(∫z,ζ z ∂μ)=1)(hPos:∀z,0≤ζ z)
    {B:ℝ}(hB:0≤B)(hCap:∀z,ζ z≤B)
    (hSupp:∀z,1≤‖z‖→ζ z=0)
    (hNewton:∀(x y:E)(r:ℝ),0 < r → x ≠ y →londonSmearPotential μ ζ y r x≤londonCoulombKernel x y)
    (hExterior:∀(x y:E)(r:ℝ),0 < r → r ≤ dist x y →londonSmearPotential μ ζ y r x=londonCoulombKernel x y)
    (x y:E)(hxy:x≠y){r s:ℝ}(hr:0<r)(hs:0<s):
    londonSmearPair μ ζ x y r s≤londonCoulombKernel x y ∧
    (r+s ≤ dist x y →londonSmearPair μ ζ x y r s=londonCoulombKernel x y):=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let F:=fun p:E×E=>londonBlob ζ x r p.1*londonCoulombKernel p.1 p.2*londonBlob ζ y s p.2
  have hI:= (actual_london_smear_pair_bound μ hDim ζ hζ hζint hMass hPos hB hCap x y hr hs).1
  have hR(u:E):(∫v,F (u,v) ∂μ)=londonBlob ζ x r u*londonSmearPotential μ ζ y s u:=by
    unfold londonSmearPotential F
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun v=>by ring)
  have hPair:londonSmearPair μ ζ x y r s=
      ∫u,londonBlob ζ x r u*londonSmearPotential μ ζ y s u ∂μ:=by
    unfold londonSmearPair
    rw [integral_prod F hI]
    exact integral_congr_ae (Eventually.of_forall hR)
  have hOuter:Integrable (fun u=>londonBlob ζ x r u*londonSmearPotential μ ζ y s u) μ:=
    hI.integral_prod_left.congr (Eventually.of_forall hR)
  have hSym(u v:E):londonCoulombKernel u v=londonCoulombKernel v u:=by
    unfold londonCoulombKernel;rw [norm_sub_rev u v]
  have hG:(fun u=>londonBlob ζ x r u*londonCoulombKernel u y)=
      fun u=>londonBlob ζ x r u*londonCoulombKernel y u:=by
    funext u;rw [hSym u y]
  have hPoint:Integrable (fun u=>londonBlob ζ x r u*londonCoulombKernel u y) μ:=by
    rw [hG]
    exact (actual_london_smear_potential_bound μ hDim ζ hζ.measurable hζint hMass hPos hB hCap y x hr).1
  have hae:∀ᵐ u ∂μ,u≠y:=by
    rw [ae_iff]
    simp
  have H:londonSmearPair μ ζ x y r s≤londonSmearPotential μ ζ x r y:=by
    rw [hPair]
    apply le_trans (integral_mono_ae hOuter hPoint ?_)
    rw [hG]
    exact le_rfl
    filter_upwards [hae] with u hu
    exact mul_le_mul_of_nonneg_left (hNewton u y s hs hu) (actual_london_blob_nonnegative ζ hPos x hr u)
  refine ⟨H.trans ((hNewton y x r hr (Ne.symm hxy)).trans_eq (hSym y x)),?_⟩
  intro hd
  have HE:londonSmearPair μ ζ x y r s=londonSmearPotential μ ζ x r y:=by
    rw [hPair]
    unfold londonSmearPotential
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    change londonBlob ζ x r u*londonSmearPotential μ ζ y s u=londonBlob ζ x r u*londonCoulombKernel y u
    by_cases hu:u∈ball x r
    · have H1:dist u x<r:=mem_ball.mp hu
      have H2:s≤dist u y:=by
        have HT:=dist_triangle x u y
        rw [dist_comm x u] at HT
        linarith
      rw [hExterior u y s hs H2,hSym u y]
    · rw [actual_london_blob_support ζ x hr hSupp u hu,zero_mul,zero_mul]
  rw [HE,hExterior y x r hr (by rw [dist_comm y x];linarith),hSym y x]

#print axioms actual_london_newton_pair_comparison
end
end LondonLower
