import OseenActualCartesianDifferentiability
open Real
noncomputable section
namespace OseenRecovery

def linearMatrix (L : Vec3→L[ℝ]Vec3) : Fin 3→Fin 3→ℝ := fun i j=>L (Pi.single j 1) i

theorem linearMatrix_apply (L:Vec3→L[ℝ]Vec3) (v:Vec3) :
    matVec (linearMatrix L) v=L v := by
  have he : v = v 0 • (Pi.single 0 (1:ℝ):Vec3)+v 1 • (Pi.single 1 (1:ℝ):Vec3)+v 2 • (Pi.single 2 (1:ℝ):Vec3) := by
    funext i; fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply,Pi.single_apply]
  funext i
  conv_rhs => rw [he]
  simp [matVec,linearMatrix,vdot,Pi.add_apply,Pi.smul_apply]
  ring

def frameEntry (θ φ:ℝ) (i j:Fin 3) :=
  eR θ φ i*eR θ φ j+eθ θ φ i*eθ θ φ j+eφ φ i*eφ φ j

theorem frameEntry_complete (θ φ:ℝ) (i j:Fin 3) : frameEntry θ φ i j=if i=j then 1 else 0 := by
  have hθ:=Real.sin_sq_add_cos_sq θ
  have hφ:=Real.sin_sq_add_cos_sq φ
  fin_cases i <;> fin_cases j <;> simp [frameEntry,eR,eθ,eφ]
  · calc
      _ = Real.cos φ^2*(Real.sin θ^2+Real.cos θ^2)+Real.sin φ^2 := by ring
      _ = _ := by rw [hθ]; nlinarith only [hφ]
  · calc
      _ = Real.cos φ*Real.sin φ*(Real.sin θ^2+Real.cos θ^2-1) := by ring
      _ = _ := by rw [hθ]; ring
  · ring
  · calc
      _ = Real.cos φ*Real.sin φ*(Real.sin θ^2+Real.cos θ^2-1) := by ring
      _ = _ := by rw [hθ]; ring
  · calc
      _ = Real.sin φ^2*(Real.sin θ^2+Real.cos θ^2)+Real.cos φ^2 := by ring
      _ = _ := by rw [hθ]; nlinarith only [hφ]
  · ring
  · ring
  · ring
  · nlinarith only [hθ]

theorem frameTrace (θ φ:ℝ) (J:Fin 3→Fin 3→ℝ) :
    vdot (eR θ φ) (matVec J (eR θ φ)) + vdot (eθ θ φ) (matVec J (eθ θ φ)) +
      vdot (eφ φ) (matVec J (eφ φ))=J 0 0+J 1 1+J 2 2 := by
  calc
    _ = J 0 0*frameEntry θ φ 0 0+J 0 1*frameEntry θ φ 0 1+J 0 2*frameEntry θ φ 0 2+
      J 1 0*frameEntry θ φ 1 0+J 1 1*frameEntry θ φ 1 1+J 1 2*frameEntry θ φ 1 2+
      J 2 0*frameEntry θ φ 2 0+J 2 1*frameEntry θ φ 2 1+J 2 2*frameEntry θ φ 2 2 := by unfold matVec vdot frameEntry; ring
    _ = _ := by simp only [frameEntry_complete]; simp [show (0:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,
      show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

theorem scaleFrameTrace (θ φ R:ℝ) (L:Vec3→L[ℝ]Vec3) :
    vdot (eR θ φ) (L (R • eR θ φ))+vdot (eθ θ φ) (L (R • eθ θ φ))+
      vdot (eφ φ) (L (R • eφ φ))=R*(linearMatrix L 0 0+linearMatrix L 1 1+linearMatrix L 2 2) := by
  have h:=frameTrace θ φ (linearMatrix L)
  rw [linearMatrix_apply,linearMatrix_apply,linearMatrix_apply] at h
  calc
    _ = R*(vdot (eR θ φ) (L (eR θ φ))+vdot (eθ θ φ) (L (eθ θ φ))+vdot (eφ φ) (L (eφ φ))) := by
      simp [vdot,Pi.smul_apply]; ring
    _ = _ := by rw [h]

theorem scaleFrameDirection (θ φ R a b c:ℝ) (L:Vec3→L[ℝ]Vec3) :
    L (R • frameComb θ φ a b c) =
      fun i=>a*L (R • eR θ φ) i+b*L (R • eθ θ φ) i+c*L (R • eφ φ) i := by
  have he : frameComb θ φ a b c = a • eR θ φ+b • eθ θ φ+c • eφ φ := by
    funext i; rfl
  rw [he,smul_add,smul_add,smul_comm R a,smul_comm R b,smul_comm R c]
  funext i; simp [Pi.add_apply,Pi.smul_apply]

#print axioms linearMatrix_apply
#print axioms frameTrace
#print axioms scaleFrameTrace
#print axioms scaleFrameDirection
end OseenRecovery
