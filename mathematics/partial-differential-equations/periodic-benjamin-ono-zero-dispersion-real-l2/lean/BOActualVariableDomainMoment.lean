import BOActualBoundedToeplitzResolvent

/-! Uniform common-vector moment and nonzero limit, retaining each
regulator's actual operator domain. The bounded zero-regulator
resolvent is never asserted to take values in H¹. -/
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Filter Topology Set Complex ContinuousLinearMap
open scoped ENNReal ComplexConjugate
namespace BOActual
variable {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem actual_variable_domain_weak_limit_diagonal_nonzero {ι:Type*} (l:Filter ι) [NeBot l]
    (D:ι→Submodule ℂ K) (A:∀ j,D j→ₗ[ℂ]K)
    (hSym:∀ j (f g:D j),inner ℂ (A j f) (g:K)=inner ℂ (f:K) (A j g))
    (z:ℂ) (hv:0<z.im) (R:∀ j,ActualDomainResolvent (D j) (A j) z)
    (h:K) (hDom:∀ j,h∈D j) (hn:‖h‖=1) (C:ℝ) (hC:0≤C)
    (hA:∀ j,‖A j ⟨h,hDom j⟩‖≤C) (m:ℂ)
    (hT:Tendsto (fun j=>actualPair ((R j).op h) h) l (𝓝 m)):
    m≠0 := by
  have hL:Tendsto (fun j=>(actualPair ((R j).op h) h).im) l (𝓝 m.im):=
    (Complex.continuous_im.tendsto m).comp hT
  have hB:z.im/(C+‖z‖)^2≤m.im:=ge_of_tendsto hL
    (Filter.Eventually.of_forall fun j=>actual_domain_resolvent_unit_core_lower (D j) (A j) (hSym j) z hv (R j) ⟨h,hDom j⟩ hn C hC (hA j))
  have hz:z≠0:=by intro e;rw [e,Complex.zero_im] at hv;exact lt_irrefl _ hv
  have hp:0<z.im/(C+‖z‖)^2:=div_pos hv (sq_pos_of_pos (add_pos_of_nonneg_of_pos hC (norm_pos_iff.mpr hz)))
  intro hm
  rw [hm,Complex.zero_im] at hB
  exact hp.not_ge hB

theorem actual_variable_domain_core_high_error {ι:Type*} (D:ι→Submodule ℂ K)
    (A:∀ j,D j→ₗ[ℂ]K)
    (hSym:∀ j (f g:D j),inner ℂ (A j f) (g:K)=inner ℂ (f:K) (A j g))
    (Y:ℝ) (hY:0<Y) (R:∀ j,ActualDomainResolvent (D j) (A j) ((Y:ℂ)*I))
    (h:K) (hDom:∀ j,h∈D j) (hn:‖h‖=1) (C:ℝ)
    (hA:∀ j,‖A j ⟨h,hDom j⟩‖≤C) (j:ι):
    ‖1+(Y:ℂ)*I*actualPair ((R j).op h) h‖≤C/Y :=
  (actual_domain_resolvent_core_high_error (D j) (A j) (hSym j) Y hY (R j) ⟨h,hDom j⟩ hn).trans
    (div_le_div_of_nonneg_right (hA j) hY.le)

end BOActual
#print axioms BOActual.actual_variable_domain_weak_limit_diagonal_nonzero
#print axioms BOActual.actual_variable_domain_core_high_error
