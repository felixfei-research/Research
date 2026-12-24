import LiebActualH1InfiniteDimension

/-! Infinite-dimensional complete real Hilbert space punctured
at zero contracts via the explicit shift path constructed above.
The same proof works for any topological retract of this space. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing
variable {H X:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace X]
local notation "I" => Set.Icc (0:ℝ) 1
local notation "P" => {z:H // z≠0}

theorem actual_Hilbert_punctured_contraction (hInf:¬FiniteDimensional ℝ H) :
    ∃ z0:P,∃ C:P×I→P,Continuous C ∧ (∀ z,C (z,⟨0,by norm_num⟩)=z) ∧
      ∀ z,C (z,⟨1,by norm_num⟩)=z0 := by
  obtain ⟨B,b,_⟩:=exists_hilbertBasis ℝ H
  letI : Infinite B:=actual_infinite_Hilbert_basis_index b hInf
  let e:=Infinite.natEmbedding B
  let g (q:P×I):H:=actualHilbertShiftPath b e q.1.1 q.2
  have hg:Continuous g := (actual_Hilbert_shift_path_continuous b e).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have h0 (q:P×I):g q≠0 := actual_Hilbert_shift_path_nonzero b e _ q.1.2 q.2
  let z0:H:=b.repr.symm (actualLpShiftBase e)
  have hz0:z0≠0 := by
    intro he
    have hh:actualLpShiftBase e=0 := by
      apply b.repr.symm.injective
      rw [map_zero]
      exact he
    have hj:=congrArg (fun v:lp (fun _ : B=>ℝ) 2=>v (e 0)) hh
    change actualLpShiftBase e (e 0)=0 at hj
    rw [actual_lp_shift_base_first] at hj
    norm_num at hj
  refine ⟨⟨z0,hz0⟩,fun q=>⟨g q,h0 q⟩,hg.subtype_mk _,?_,?_⟩
  · intro z
    apply Subtype.ext
    exact actual_Hilbert_shift_path_initial b e _
  · intro z
    apply Subtype.ext
    exact actual_Hilbert_shift_path_final b e _

theorem actual_retract_punctured_Hilbert_contraction (hInf:¬FiniteDimensional ℝ H)
    (i:X→P) (r:P→X) (hi:Continuous i) (hr:Continuous r) (hid:∀ x,r (i x)=x) :
    ∃ x0:X,∃ C:X×I→X,Continuous C ∧ (∀ x,C (x,⟨0,by norm_num⟩)=x) ∧
      ∀ x,C (x,⟨1,by norm_num⟩)=x0 := by
  obtain ⟨z0,H,hH,h0,h1⟩:=actual_Hilbert_punctured_contraction hInf
  refine ⟨r z0,fun q=>r (H (i q.1,q.2)),hr.comp (hH.comp ((hi.comp continuous_fst).prodMk continuous_snd)),?_,?_⟩
  · intro x
    change r (H (i x,⟨0,by norm_num⟩))=x
    rw [h0,hid]
  · intro x
    change r (H (i x,⟨1,by norm_num⟩))=r z0
    rw [h1]

#print axioms actual_Hilbert_punctured_contraction
#print axioms actual_retract_punctured_Hilbert_contraction
end LiebFiniteSpinSewing
