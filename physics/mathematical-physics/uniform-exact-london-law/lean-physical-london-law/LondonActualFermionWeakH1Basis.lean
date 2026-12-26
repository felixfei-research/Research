import LondonActualFermionPhysicalForm
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {I:Type*} [Fintype I]

def londonFermionSpinCoefficient (ζ:(S→Fin 2)→ℂ)(s:S→Fin 2)(π:Equiv.Perm S):ℂ:=
  (londonFermionNormalization S:ℂ)*londonPermutationSign π*ζ (londonSpinPermuted π s)

lemma london_fermion_trial_coeff_sum (y:S→E)(F:(S→E)→ℝ)(ζ:(S→Fin 2)→ℂ)(s:S→Fin 2)(x:S→E):
    londonFermionTrial y F ζ x s=
      ∑π:Equiv.Perm S,londonFermionSpinCoefficient ζ s π*(F (londonAssignedCoordinates y π x):ℂ):=by
  unfold londonFermionTrial londonFermionTerm londonFermionSpinCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _;ring

lemma london_fermion_slope_coeff_sum (y:S→E)(F:(S→E)→ℝ)(ζ:(S→Fin 2)→ℂ)
    (s:S→Fin 2)(x:S→E)(k:S)(v:E)
    (hD:∀π:Equiv.Perm S,DifferentiableAt ℝ (fun t:ℝ=>F
      (londonSiteLine (londonAssignedCoordinates y π x) (π.symm k) v t)) 0):
    HasDerivAt (fun t:ℝ=>londonFermionTrial y F ζ (londonSiteLine x k v t) s)
       (londonFermionSlope y F ζ x s k v) 0 ∧
    londonFermionSlope y F ζ x s k v=
      ∑π:Equiv.Perm S,londonFermionSpinCoefficient ζ s π*
       (londonSiteSlope F (londonAssignedCoordinates y π x) (π.symm k) v:ℂ):=by
  let c:=londonFermionSpinCoefficient ζ s
  have hd:∀π:Equiv.Perm S,HasDerivAt
      (fun t:ℝ=>c π*(F (londonSiteLine (londonAssignedCoordinates y π x) (π.symm k) v t):ℂ))
      (c π*(londonSiteSlope F (londonAssignedCoordinates y π x) (π.symm k) v:ℂ)) 0:=
      fun π=>((hD π).hasDerivAt.ofReal_comp).const_mul (c π)
  have H:=HasDerivAt.fun_sum (u:=Finset.univ) (fun π _=>hd π)
  have H1:HasDerivAt (fun t:ℝ=>londonFermionTrial y F ζ (londonSiteLine x k v t) s)
      (∑π,c π*(londonSiteSlope F (londonAssignedCoordinates y π x) (π.symm k) v:ℂ)) 0:=by
    simpa only [london_fermion_trial_coeff_sum,london_assigned_site_line,c] using H
  refine ⟨?_,H1.deriv⟩
  rw [show londonFermionSlope y F ζ x s k v=∑π,c π*(londonSiteSlope F (londonAssignedCoordinates y π x) (π.symm k) v:ℂ) from H1.deriv]
  exact H1

lemma london_assigned_lip (y:S→E)(π:Equiv.Perm S)(x z:S→E):
    ‖londonAssignedCoordinates y π x-londonAssignedCoordinates y π z‖≤‖x-z‖:=by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  change ‖(x (π i)-y i)-(z (π i)-y i)‖≤‖x-z‖
  rw [show (x (π i)-y i)-(z (π i)-y i)=x (π i)-z (π i) by abel]
  exact norm_le_pi_norm (x-z) (π i)

lemma londonBoundedLip.assigned {F:(S→E)→ℝ}(hF:londonBoundedLip F)(y:S→E)(π:Equiv.Perm S):
    londonBoundedLip (fun x=>F (londonAssignedCoordinates y π x)):=by
  obtain ⟨⟨B,hB,hB0⟩,⟨K,hK,hK0⟩⟩:=hF
  exact ⟨⟨B,hB,fun x=>hB0 _⟩,⟨K,hK,fun x z=>(hK0 _ _).trans (mul_le_mul_of_nonneg_left (london_assigned_lip y π x z) hK)⟩⟩

lemma london_fermion_trial_real_imag_sum (y:S→E)(F:(S→E)→ℝ)(ζ:(S→Fin 2)→ℂ)(s:S→Fin 2)(x:S→E):
    (londonFermionTrial y F ζ x s).re=
       ∑π:Equiv.Perm S,(londonFermionSpinCoefficient ζ s π).re*F (londonAssignedCoordinates y π x) ∧
    (londonFermionTrial y F ζ x s).im=
       ∑π:Equiv.Perm S,(londonFermionSpinCoefficient ζ s π).im*F (londonAssignedCoordinates y π x):=by
  rw [london_fermion_trial_coeff_sum,Complex.re_sum,Complex.im_sum]
  constructor <;> simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,zero_add,add_zero]

lemma london_fermion_trial_compact_parts (y:S→E)(r:S→ℝ)
    (F:(S→E)→ℝ)(hF:∀x i,r i≤‖x i‖→F x=0)(ζ:(S→Fin 2)→ℂ)(s:S→Fin 2):
    HasCompactSupport (fun x:S→E=>(londonFermionTrial y F ζ x s).re) ∧
    HasCompactSupport (fun x:S→E=>(londonFermionTrial y F ζ x s).im):=by
  let M:ℝ:=∑i:S,(‖y i‖+|r i|+1)
  let K: Set (S→E):={x|∀i:S,x i∈closedBall (0:E) M}
  have hK:IsCompact K:=isCompact_pi_infinite (fun i:S=>isCompact_closedBall (0:E) M)
  have hM:∀i:S,‖y i‖+r i≤M:=by
    intro i
    have H:=Finset.single_le_sum (fun j (_:j∈Finset.univ)=>show 0≤‖y j‖+|r j|+1 from by positivity) (Finset.mem_univ i)
    linarith [le_abs_self (r i)]
  have hZero:∀x:S→E,x∉K→londonFermionTrial y F ζ x s=0:=by
    intro x hx
    have H:∃k:S,M<‖x k‖:=by
      by_contra h;push_neg at h;apply hx
      intro k;simpa [mem_closedBall,dist_zero_right] using h k
    obtain ⟨k,hk⟩:=H
    have hP:∀π:Equiv.Perm S,F (londonAssignedCoordinates y π x)=0:=by
      intro π
      let i:=π.symm k
      have Hi:π i=k:=π.apply_symm_apply _
      have hT:‖x k‖≤‖x k-y i‖+‖y i‖:=by simpa using norm_add_le (x k-y i) (y i)
      apply hF _ i
      change r i≤‖x (π i)-y i‖
      rw [Hi]
      linarith [hM i]
    simp [london_fermion_trial_coeff_sum,hP]
  exact ⟨HasCompactSupport.intro hK (fun x hx=>by simp [hZero x hx]),HasCompactSupport.intro hK (fun x hx=>by simp [hZero x hx])⟩

#print axioms london_fermion_slope_coeff_sum
end
end LondonLower
