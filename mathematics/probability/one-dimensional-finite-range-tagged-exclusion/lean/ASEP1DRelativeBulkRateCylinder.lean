import ASEP1DRelativeBulkCountHistory
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem relativeBulkRate_nonneg (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (η:ℤ→Bool):
    0≤relativeBulkRate p b w η:=by unfold relativeBulkRate;split_ifs <;> simp [hp]
theorem relativeBulkRate_bound (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (η:ℤ→Bool):
    |relativeBulkRate p b w η|≤p w:=by unfold relativeBulkRate;split_ifs <;> simp [abs_of_nonneg (hp w),hp]
theorem relativeBulkRate_support (p:ℤ→ℝ) (b w:ℤ) (η ξ:Site→Bool)
    (h:∀x∈relativeBulkCountSupport b w,η x=ξ x):
    relativeBulkRate p b w (lineConfig η)=relativeBulkRate p b w (lineConfig ξ):=by
  have h1:=h (lineSite (squeeze b)) (by simp [relativeBulkCountSupport])
  have h2:=h (lineSite (squeeze (b+w))) (by simp [relativeBulkCountSupport])
  unfold relativeBulkRate bulkGate lineConfig
  rw [h1,h2]
def relativeBulkRateObservable (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ):asepFiniteRangeMarkedSupClosure (embeddedSupport S):=
  ⟨asepFiniteRangeMarkedBoundedOf (embeddedSupport S) (fun v=>(relativeBulkRate p b w (lineConfig v.1):ℂ)) (p w)
    (fun v=>by simpa [Complex.norm_real,Real.norm_eq_abs] using relativeBulkRate_bound p hp b w (lineConfig v.1)),
    (asepFiniteRangeMarkedSubmodule (embeddedSupport S)).le_topologicalClosure ⟨relativeBulkCountSupport b w,
      fun η ξ c h=>congrArg Complex.ofReal (relativeBulkRate_support p b w η ξ h)⟩⟩
theorem relativeBulkRateObservable_apply (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    (relativeBulkRateObservable S p hp b w).1 u=(relativeBulkRate p b w (lineConfig u.1):ℂ):=rfl
theorem relativeBulkRateObservable_norm (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (b w:ℤ):
    ‖relativeBulkRateObservable S p hp b w‖≤p w:=by
  apply lp.norm_le_of_forall_le (hp w)
  intro v;change ‖(relativeBulkRateObservable S p hp b w).1 v‖≤_
  rw [relativeBulkRateObservable_apply]
  simpa [Complex.norm_real,Real.norm_eq_abs] using relativeBulkRate_bound p hp b w (lineConfig v.1)
#print axioms relativeBulkRate_nonneg
#print axioms relativeBulkRate_bound
#print axioms relativeBulkRate_support
#print axioms relativeBulkRateObservable_apply
#print axioms relativeBulkRateObservable_norm
end
end ASEP1D
