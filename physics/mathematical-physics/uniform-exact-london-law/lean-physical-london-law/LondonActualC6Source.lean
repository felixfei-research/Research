import LondonActualGroupRegularityMain
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonC6Source (e:E)(p:E×E):ℝ:=
  londonDipoleAngular e p.1 p.2*londonHydrogenOrbital μ p.1*londonHydrogenOrbital μ p.2

/-- The true dipole source D_e(g⊗g) belongs to physical L², is odd in
both variables, is nonzero for every unit e, and has the uniform
squared norm bound 144 from the actual hydrogen second moment. -/
theorem actual_london_c6_physical_source (hDim:Module.finrank ℝ E=3)(e:E)(he:‖e‖=1):
    MemLp (londonC6Source μ e) 2 (μ.prod μ) ∧
    0<(∫p:E×E,(londonC6Source μ e p)^2 ∂μ.prod μ) ∧
    (∫p:E×E,(londonC6Source μ e p)^2 ∂μ.prod μ)≤144 ∧
    (∀x z:E,londonC6Source μ e (-x,z)= -londonC6Source μ e (x,z)) ∧
    (∀x z:E,londonC6Source μ e (x,-z)= -londonC6Source μ e (x,z)):=by
  let g:=londonHydrogenOrbital μ
  let f:=fun x:E=>‖x‖^2*g x^2
  let F:=londonC6Source μ e
  have hG:=actual_london_hydrogen_normalized_density μ hDim
  have hMom:=actual_london_hydrogen_physical_second_moment μ hDim
  have hFC:Continuous F:=by
    unfold F londonC6Source londonDipoleAngular londonHydrogenOrbital londonHydrogenRaw
    fun_prop
  have hfI:Integrable f μ:=hMom.1
  have hfN:(∫x:E,f x ∂μ)=3:=hMom.2
  have hBd:∀p:E×E,F p^2≤16*(f p.1*f p.2):=by
    intro p
    have H:=london_dipole_angular_bound e p.1 p.2 he
    have H':(londonDipoleAngular e p.1 p.2)^2≤(4*‖p.1‖*‖p.2‖)^2:=by
      rw [←sq_abs (londonDipoleAngular e p.1 p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) H _
    unfold F f londonC6Source g
    simp only [mul_pow]
    have hN:=mul_le_mul_of_nonneg_right H' (mul_nonneg (sq_nonneg (londonHydrogenOrbital μ p.1)) (sq_nonneg (londonHydrogenOrbital μ p.2)))
    nlinarith only [hN]
  have hI:Integrable (fun p:E×E=>F p^2) (μ.prod μ):=by
    apply ((hfI.mul_prod hfI).const_mul 16).mono' (hFC.pow 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hBd p
  have hAt:F (e,e)≠0:=by
    unfold F londonC6Source londonDipoleAngular
    simp only [real_inner_self_eq_norm_sq,he,one_pow]
    have hge:0<londonHydrogenOrbital μ e:=hG.2.2.1 e
    exact mul_ne_zero (mul_ne_zero (by norm_num) hge.ne') hge.ne'
  refine ⟨(memLp_two_iff_integrable_sq hFC.aestronglyMeasurable).2 hI,
    integral_pos_of_integrable_nonneg_nonzero (hFC.pow 2) hI (fun _=>sq_nonneg _) (pow_ne_zero _ hAt),?_,?_,?_⟩
  · have H:=integral_mono hI ((hfI.mul_prod hfI).const_mul 16) hBd
    rw [integral_const_mul,integral_prod_mul,hfN] at H
    norm_num at H
    exact H
  · intro x z
    unfold londonC6Source londonDipoleAngular
    rw [hG.2.2.2 x]
    simp only [inner_neg_left,inner_neg_right]
    ring
  · intro x z
    unfold londonC6Source londonDipoleAngular
    rw [hG.2.2.2 z]
    simp only [inner_neg_left,inner_neg_right]
    ring

#print axioms actual_london_c6_physical_source
end
end LondonLower
