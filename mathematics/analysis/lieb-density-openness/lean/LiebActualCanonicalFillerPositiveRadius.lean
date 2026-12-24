import LiebActualCanonicalLatticeFillerContinuity

/-! Joint continuity at every positive radius, without an extra
uniform-lower-bound assumption on the supplied sequence. Clip
only the finitely many irrelevant initial radii. -/
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {d N : ℕ}
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "I" => (Fin (N+1)×Fin (d+1))

theorem actual_canonical_filler_radius_congr (F : ActualPhysicalRootApprox d) (r s : ℝ)
    (hr : 0<r) (hs : 0<s) (he : r=s) :
    actualCanonicalLatticeFiller N F r hr=actualCanonicalLatticeFiller N F s hs ∧
      actualCanonicalLatticeFillerJet N F r hr=actualCanonicalLatticeFillerJet N F s hs := by
  subst s
  exact ⟨rfl,rfl⟩

theorem actual_canonical_filler_positive_radius_continuity
    (F : ℕ→ActualPhysicalRootApprox d) (F0 : ActualPhysicalRootApprox d)
    (ell : ℕ→ℝ) (ell0 : ℝ) (hPos : ∀ n,0<ell n) (hPos0 : 0<ell0)
    (hT : Tendsto ell atTop (𝓝 ell0))
    (hS : Tendsto (fun n=>∫ x,((F n).f x-F0.f x)^2) atTop (𝓝 0))
    (hSd : ∀ j,Tendsto (fun n=>∫ x,((F n).df j x-F0.df j x)^2) atTop (𝓝 0)) :
    let V n := actualCanonicalLatticeFiller N (F n) (ell n) (hPos n)
    let v := actualCanonicalLatticeFiller N F0 ell0 hPos0
    let W n := actualCanonicalLatticeFillerJet N (F n) (ell n) (hPos n)
    let w := actualCanonicalLatticeFillerJet N F0 ell0 hPos0
    Tendsto (fun n=>∫ x,(V n x-v x)^2) atTop (𝓝 0) ∧
      ∀ i : I,Tendsto (fun n=>∫ x,(W n i x-w i x)^2) atTop (𝓝 0) := by
  let a := ell0/2
  have ha : 0<a := by unfold a; positivity
  have ha0 : a<ell0 := by unfold a; linarith
  let r n := max a (ell n)
  have hL n : a≤r n := le_max_left _ _
  have hEq : ∀ᶠ n in atTop,r n=ell n := by
    filter_upwards [hT.eventually (lt_mem_nhds ha0)] with n hn
    exact max_eq_right hn.le
  have hrT : Tendsto r atTop (𝓝 ell0) :=
    hT.congr' (hEq.mono fun n hn=>hn.symm)
  have H := actual_canonical_physical_lattice_filler_joint_strong (N:=N) F F0 r ell0 a ha hL ha0.le hrT hS hSd
  have he : ∀ᶠ n in atTop,
      actualCanonicalLatticeFiller N (F n) (r n) (ha.trans_le (hL n))=
        actualCanonicalLatticeFiller N (F n) (ell n) (hPos n) ∧
      actualCanonicalLatticeFillerJet N (F n) (r n) (ha.trans_le (hL n))=
        actualCanonicalLatticeFillerJet N (F n) (ell n) (hPos n) := by
    filter_upwards [hEq] with n hn
    exact actual_canonical_filler_radius_congr (F n) (r n) (ell n) _ _ hn
  refine ⟨?_,fun i=>?_⟩
  · apply H.1.congr'
    filter_upwards [he] with n hn
    rw [hn.1]
  · apply (H.2 i).congr'
    filter_upwards [he] with n hn
    rw [hn.2]

#print axioms actual_canonical_filler_radius_congr
#print axioms actual_canonical_filler_positive_radius_continuity
end LiebFiniteSpinSewing
