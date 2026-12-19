import VacancyShift
noncomputable section
open scoped ENNReal InnerProductSpace
namespace WannierVacuum
open Classical
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def putPlane (v : H) : Layers H := lp.single 2 0 v

theorem putPlane_apply (v : H) (j : ℤ) : putPlane v j=if j=0 then v else 0 := by
  by_cases h : j=0
  · subst j; simp [putPlane]
  · simp [putPlane,h,lp.single_apply_ne]

theorem plane_fixed_iff (P : H→L[ℂ] H) (hP : ‖P‖≤1) (u : Layers H) :
    stackOp P hP {0} u=u ↔ P (u 0)=u 0 ∧ putPlane (u 0)=u := by
  constructor
  · intro h
    have h0 := congrArg (fun w : Layers H=>w 0) h
    change stackOp P hP {0} u 0=u 0 at h0
    rw [stackOp_apply,if_pos (by simp)] at h0
    refine ⟨h0,?_⟩
    ext j
    rw [putPlane_apply]
    by_cases hj : j=0
    · subst j; simp
    · have hh := congrArg (fun w : Layers H=>w j) h
      change stackOp P hP {0} u j=u j at hh
      rw [stackOp_apply,if_neg (by simpa using hj)] at hh
      simpa [hj] using hh
  · rintro ⟨h0,h⟩
    ext j
    rw [stackOp_apply,←h,putPlane_apply]
    by_cases hj : j=0
    · subst j; simpa [putPlane] using h0
    · simp [hj]

theorem putPlane_inner (v w : H) : ⟪putPlane v,putPlane w⟫_ℂ=⟪v,w⟫_ℂ := by
  rw [lp.inner_eq_tsum,tsum_eq_single (0:ℤ)]
  · simp [putPlane]
  · intro j hj
    rw [putPlane_apply,if_neg hj]; simp

def totalInProjection {ι : Type*} (P : H→L[ℂ] H) (u : ι→H) : Prop :=
  (∀ i,P (u i)=u i) ∧ Orthonormal ℂ u ∧
    ∀ v,P v=v → (∀ i,⟪u i,v⟫_ℂ=0) → v=0

theorem actual_ONB_restrict_layer_zero {ι : Type*} (P : H→L[ℂ] H) (hP : ‖P‖≤1)
    (u : ι→Layers H) (hu : totalInProjection (stackOp P hP {0}) u) :
    totalInProjection P (fun i=>u i 0) := by
  have hf (i : ι) := (plane_fixed_iff P hP (u i)).mp (hu.1 i)
  have hi (i j : ι) : ⟪u i 0,u j 0⟫_ℂ=⟪u i,u j⟫_ℂ := by
    rw [←(hf i).2,←(hf j).2,putPlane_inner]
    simp [putPlane]
  refine ⟨fun i=>(hf i).1,?_,?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    exact (hi i j).trans ((orthonormal_iff_ite.mp hu.2.1) i j)
  · intro v hv hV
    have hz : stackOp P hP {0} (putPlane v)=putPlane v := by
      apply (plane_fixed_iff P hP _).2
      simp [putPlane,hv]
    have h0 : putPlane v=0 := hu.2.2 _ hz (fun i=>by
      rw [←(hf i).2,putPlane_inner]; exact hV i)
    have he := congrArg (fun z : Layers H=>z 0) h0
    simpa [putPlane] using he
end WannierVacuum
