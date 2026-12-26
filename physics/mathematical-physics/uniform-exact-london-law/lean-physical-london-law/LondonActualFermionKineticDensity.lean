import LondonActualFermionSpinIntertwiner
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {I:Type*} [Fintype I]

def londonFermionSlope (y:S→E)(F:(S→E)→ℝ)(ζ:(S→Fin 2)→ℂ)
    (x:S→E)(s:S→Fin 2)(k:S)(v:E):ℂ:=
    deriv (fun t:ℝ=>londonFermionTrial y F ζ (londonSiteLine x k v t) s) 0

def londonFermionSlopeTerm (y:S→E)(F:(S→E)→ℝ)(ζ:(S→Fin 2)→ℂ)
    (π:Equiv.Perm S)(x:S→E)(s:S→Fin 2)(k:S)(v:E):ℂ:=
  londonPermutationSign π*(londonSiteSlope F (londonAssignedCoordinates y π x) (π.symm k) v:ℂ)*ζ (londonSpinPermuted π s)

lemma london_assigned_site_line (y:S→E)(π:Equiv.Perm S)(x:S→E)(k:S)(v:E)(t:ℝ):
  londonAssignedCoordinates y π (londonSiteLine x k v t)=
     londonSiteLine (londonAssignedCoordinates y π x) (π.symm k) v t:=by
  funext i
  by_cases h:i=π.symm k
  · subst i
    unfold londonAssignedCoordinates londonSiteLine
    rw [π.apply_symm_apply,Function.update_self,Function.update_self]
    simp only [π.apply_symm_apply]
    abel
  · have hπ:π i≠k:=fun hh=>h (π.eq_symm_apply.mpr hh)
    simp [londonAssignedCoordinates,londonSiteLine,Function.update_of_ne h,Function.update_of_ne hπ]

lemma london_site_slope_outside_zero (r:S→ℝ)(F:(S→E)→ℝ)
    (hF:∀x i,r i≤‖x i‖→F x=0)(x:S→E)(i k:S)(v:E)(hi:r i<‖x i‖):
    londonSiteSlope F x k v=0:=by
  have hC:Continuous (fun t:ℝ=>‖(londonSiteLine x k v t) i‖):=by
    rw [show (fun t:ℝ=>‖(londonSiteLine x k v t) i‖)=(fun t:ℝ=>‖(x+t•(Pi.single k v:S→E)) i‖) by simp_rw [london_site_line_eq_add_single]]
    fun_prop
  have hAt:‖(londonSiteLine x k v 0) i‖=‖x i‖:=by simp [london_site_line_eq_add_single]
  have hE:∀ᶠ t:ℝ in 𝓝 0,r i<‖(londonSiteLine x k v t) i‖:=(hC.tendsto 0).eventually (eventually_gt_nhds (hAt.symm ▸ hi))
  have hEq:(fun t:ℝ=>F (londonSiteLine x k v t))=ᶠ[𝓝 0]fun _=>0:=by
    filter_upwards [hE] with t ht
    exact hF _ i ht.le
  unfold londonSiteSlope
  exact ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hEq).deriv

lemma london_assignment_strict_outside (y:S→E)(r:S→ℝ)
    (hsep:∀(i j:S),i≠j→(r i+r j<‖y i-y j‖))(π ρ:Equiv.Perm S)(hne:π≠ρ)(x:S→E):
    (∃i:S,r i<‖londonAssignedCoordinates y π x i‖)∨(∃i:S,r i<‖londonAssignedCoordinates y ρ x i‖):=by
  by_contra H
  push_neg at H
  have hI:∃i:S,π i≠ρ i:=by by_contra hn;push_neg at hn;exact hne (Equiv.Perm.ext hn)
  obtain ⟨i,hi⟩:=hI
  let j:=ρ.symm (π i)
  have hj:j≠i:=by
    intro he
    have heq:ρ j=π i:=ρ.apply_symm_apply _
    exact hi (by rw [he] at heq;exact heq.symm)
  have h1:‖x (π i)-y i‖≤r i:=H.1 i
  have h2:‖x (ρ j)-y j‖≤r j:=H.2 j
  rw [show ρ j=π i from ρ.apply_symm_apply _] at h2
  have hT:‖y i-y j‖≤‖x (π i)-y i‖+‖x (π i)-y j‖:=by
    have HT:=norm_sub_le (x (π i)-y j) (x (π i)-y i)
    rw [show (x (π i)-y j)-(x (π i)-y i)=y i-y j by abel,add_comm] at HT
    exact HT
  linarith [hsep i j hj.symm]

/-- Exact actual directional derivatives of the signed complex
position-spin trial and diagonal kinetic density on disjoint
nuclear assignments. The a.e. differentiability premise is
already proven for the actual single/group spatial trial in R26. -/
theorem actual_london_fermion_kinetic_density
    (y:S→E)(r:S→ℝ)(hsep:∀(i j:S),i≠j→(r i+r j<‖y i-y j‖))
    (F:(S→E)→ℝ)(hF:∀x i,r i≤‖x i‖→F x=0)
    (ζ:(S→Fin 2)→ℂ)(x:S→E)(s:S→Fin 2)(k:S)(v:E)
    (hD:∀π:Equiv.Perm S,DifferentiableAt ℝ (fun t:ℝ=>F
      (londonSiteLine (londonAssignedCoordinates y π x) (π.symm k) v t)) 0):
    HasDerivAt (fun t:ℝ=>londonFermionTrial y F ζ (londonSiteLine x k v t) s)
      (londonFermionSlope y F ζ x s k v) 0 ∧
    ‖londonFermionSlope y F ζ x s k v‖^2=
      (Fintype.card (Equiv.Perm S):ℝ)⁻¹*∑π:Equiv.Perm S,
        (londonSiteSlope F (londonAssignedCoordinates y π x) (π.symm k) v)^2*
          ‖ζ (londonSpinPermuted π s)‖^2:=by
  let u:=fun π=>londonFermionSlopeTerm y F ζ π x s k v
  let C:= (londonFermionNormalization S:ℂ)
  have hTerms:∀π:Equiv.Perm S,HasDerivAt
      (fun t:ℝ=>londonFermionTerm y F ζ π (londonSiteLine x k v t) s) (u π) 0:=by
    intro π
    have H:=(((hD π).hasDerivAt.ofReal_comp).const_mul (londonPermutationSign π)).mul_const (ζ (londonSpinPermuted π s))
    simpa only [u,londonFermionSlopeTerm,londonFermionTerm,londonSiteSlope,london_assigned_site_line] using H
  have hDer:HasDerivAt (fun t:ℝ=>londonFermionTrial y F ζ (londonSiteLine x k v t) s) (C*∑π,u π) 0:=
    (HasDerivAt.fun_sum (fun π _=>hTerms π)).const_mul C
  have hDerEq:londonFermionSlope y F ζ x s k v=C*∑π,u π:=hDer.deriv
  refine ⟨hDerEq ▸ hDer,?_⟩
  rw [hDerEq,norm_mul,mul_pow]
  have hU:∀π ρ:Equiv.Perm S,π≠ρ→u π=0∨u ρ=0:=by
    intro π ρ hne
    rcases london_assignment_strict_outside y r hsep π ρ hne x with ⟨i,hi⟩|⟨i,hi⟩
    · left;simp [u,londonFermionSlopeTerm,london_site_slope_outside_zero r F hF _ i _ v hi]
    · right;simp [u,londonFermionSlopeTerm,london_site_slope_outside_zero r F hF _ i _ v hi]
  have hN:0<(Fintype.card (Equiv.Perm S):ℝ):=by exact_mod_cast Fintype.card_pos
  have hNs:‖C‖^2=(Fintype.card (Equiv.Perm S):ℝ)⁻¹:=by
    unfold C
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold londonFermionNormalization;positivity),londonFermionNormalization,inv_pow,Real.sq_sqrt hN.le]
  rw [hNs,london_disjoint_complex_sum_sq u hU]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  unfold u londonFermionSlopeTerm
  rw [norm_mul,norm_mul,london_permutation_sign_norm,one_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

#print axioms actual_london_fermion_kinetic_density
end
end LondonLower
