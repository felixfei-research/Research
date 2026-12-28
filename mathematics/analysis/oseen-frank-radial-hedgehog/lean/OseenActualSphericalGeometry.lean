import OseenActualAnsatzDerivatives

open Real
noncomputable section
namespace OseenRecovery

abbrev Vec3 := Fin 3 → ℝ
def eR (θ φ : ℝ) : Vec3 := ![Real.sin θ*Real.cos φ,Real.sin θ*Real.sin φ,Real.cos θ]
def eθ (θ φ : ℝ) : Vec3 := ![Real.cos θ*Real.cos φ,Real.cos θ*Real.sin φ,-Real.sin θ]
def eφ (φ : ℝ) : Vec3 := ![-Real.sin φ,Real.cos φ,0]
def vdot (u v : Vec3) : ℝ := u 0*v 0+u 1*v 1+u 2*v 2

theorem sphericalFrame (θ φ : ℝ) :
    vdot (eR θ φ) (eR θ φ) = 1 ∧ vdot (eθ θ φ) (eθ θ φ) = 1 ∧
    vdot (eφ φ) (eφ φ) = 1 ∧ vdot (eR θ φ) (eθ θ φ) = 0 ∧
    vdot (eR θ φ) (eφ φ) = 0 ∧ vdot (eθ θ φ) (eφ φ) = 0 := by
  simp [vdot,eR,eθ,eφ]
  have hθ := Real.sin_sq_add_cos_sq θ
  have hφ := Real.sin_sq_add_cos_sq φ
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      _ = Real.sin θ^2*(Real.sin φ^2+Real.cos φ^2)+Real.cos θ^2 := by ring
      _ = _ := by rw [hφ]; nlinarith only [hθ]
  · calc
      _ = Real.cos θ^2*(Real.sin φ^2+Real.cos φ^2)+Real.sin θ^2 := by ring
      _ = _ := by rw [hφ]; nlinarith only [hθ]
  · nlinarith only [hφ]
  · calc
      _ = Real.sin θ*Real.cos θ*(Real.sin φ^2+Real.cos φ^2-1) := by ring
      _ = _ := by rw [hφ]; ring
  · ring
  · ring

theorem polarFrameDerivative (θ φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun x => eR x φ i) (eθ θ φ i) θ ∧
    HasDerivAt (fun x => eθ x φ i) (-eR θ φ i) θ ∧
    HasDerivAt (fun _ : ℝ => eφ φ i) 0 θ := by
  fin_cases i <;> simp [eR,eθ,eφ]
  · exact ⟨(Real.hasDerivAt_sin θ).mul_const _,by simpa [neg_mul] using (Real.hasDerivAt_cos θ).mul_const _,hasDerivAt_const _ _⟩
  · exact ⟨(Real.hasDerivAt_sin θ).mul_const _,by simpa [neg_mul] using (Real.hasDerivAt_cos θ).mul_const _,hasDerivAt_const _ _⟩
  · exact ⟨Real.hasDerivAt_cos θ,(Real.hasDerivAt_sin θ).neg,hasDerivAt_const _ _⟩

theorem azimuthFrameDerivative (θ φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun x => eR θ x i) (Real.sin θ*eφ φ i) φ ∧
    HasDerivAt (fun x => eθ θ x i) (Real.cos θ*eφ φ i) φ ∧
    HasDerivAt (fun x => eφ x i) (-Real.sin θ*eR θ φ i-Real.cos θ*eθ θ φ i) φ := by
  fin_cases i <;> simp [eR,eθ,eφ]
  · refine ⟨by simpa [mul_neg] using (Real.hasDerivAt_cos φ).const_mul _, by simpa [mul_neg] using (Real.hasDerivAt_cos φ).const_mul _,?_⟩
    convert (Real.hasDerivAt_sin φ).neg using 1
    calc
      _ = -(Real.sin θ^2+Real.cos θ^2)*Real.cos φ := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
  · refine ⟨(Real.hasDerivAt_sin φ).const_mul _, (Real.hasDerivAt_sin φ).const_mul _,?_⟩
    convert Real.hasDerivAt_cos φ using 1
    calc
      _ = -(Real.sin θ^2+Real.cos θ^2)*Real.sin φ := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
  · refine ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,?_⟩
    convert hasDerivAt_const φ (0:ℝ) using 1
    ring

def frameComb (θ φ a b c : ℝ) : Vec3 :=
  fun i => a*eR θ φ i+b*eθ θ φ i+c*eφ φ i

theorem vdot_comm (u v : Vec3) : vdot u v = vdot v u := by unfold vdot; ring

theorem frameComb_dots (θ φ a b c d e f : ℝ) :
    vdot (frameComb θ φ a b c) (frameComb θ φ d e f) = a*d+b*e+c*f := by
  obtain ⟨hR,hT,hP,hRT,hRP,hTP⟩ := sphericalFrame θ φ
  calc
    _ = a*d*vdot (eR θ φ) (eR θ φ)+b*e*vdot (eθ θ φ) (eθ θ φ)+c*f*vdot (eφ φ) (eφ φ)+
      (a*e+b*d)*vdot (eR θ φ) (eθ θ φ)+(a*f+c*d)*vdot (eR θ φ) (eφ φ)+
      (b*f+c*e)*vdot (eθ θ φ) (eφ φ) := by unfold frameComb vdot; ring
    _ = _ := by rw [hR,hT,hP,hRT,hRP,hTP]; ring

theorem temporalFrameDerivative {a b c : ℝ→ℝ} {t θ φ atime bt ct : ℝ}
    (ha : HasDerivAt a atime t) (hb : HasDerivAt b bt t) (hc : HasDerivAt c ct t) (i : Fin 3) :
    HasDerivAt (fun x => frameComb θ φ (a x) (b x) (c x) i)
      (frameComb θ φ atime bt ct i) t := by
  exact (((ha.mul_const _).add (hb.mul_const _)).add (hc.mul_const _))

theorem polarCombinationDerivative {a b c : ℝ→ℝ} {θ φ aθ bθ cθ : ℝ}
    (ha : HasDerivAt a aθ θ) (hb : HasDerivAt b bθ θ) (hc : HasDerivAt c cθ θ) (i : Fin 3) :
    HasDerivAt (fun x => frameComb x φ (a x) (b x) (c x) i)
      (frameComb θ φ (aθ-b θ) (bθ+a θ) cθ i) θ := by
  obtain ⟨hr,hθ,hφ⟩ := polarFrameDerivative θ φ i
  convert (((ha.mul hr).add (hb.mul hθ)).add (hc.mul hφ)) using 1
  unfold frameComb
  ring

theorem azimuthCombinationDerivative (a b c θ φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun x => frameComb θ x a b c i)
      (frameComb θ φ (-c*Real.sin θ) (-c*Real.cos θ) (a*Real.sin θ+b*Real.cos θ) i) φ := by
  obtain ⟨hr,hθ,hφ⟩ := azimuthFrameDerivative θ φ i
  convert (((hr.const_mul a).add (hθ.const_mul b)).add (hφ.const_mul c)) using 1
  unfold frameComb
  ring

-- The scaled directional derivatives after t = -log r in the orthonormal frame.
def dr (θ φ atime bt ct : ℝ) := frameComb θ φ (-atime) (-bt) (-ct)
def dθ (θ φ a b c aθ bθ cθ : ℝ) := frameComb θ φ (aθ-b) (bθ+a) cθ
def dφ (θ φ a b c : ℝ) := frameComb θ φ (-c) (-c*(Real.cos θ/Real.sin θ)) (a+b*(Real.cos θ/Real.sin θ))

theorem sphericalDivergence (θ φ a b c atime bt ct aθ bθ cθ : ℝ) :
    vdot (eR θ φ) (dr θ φ atime bt ct) +
      vdot (eθ θ φ) (dθ θ φ a b c aθ bθ cθ) +
      vdot (eφ φ) (dφ θ φ a b c) =
      2*a-atime+bθ+b*(Real.cos θ/Real.sin θ) := by
  have hr : eR θ φ = frameComb θ φ 1 0 0 := by funext i; simp [frameComb]
  have ht : eθ θ φ = frameComb θ φ 0 1 0 := by funext i; simp [frameComb]
  have hp : eφ φ = frameComb θ φ 0 0 1 := by funext i; simp [frameComb]
  rw [hr,ht,hp]
  unfold dr dθ dφ
  rw [frameComb_dots,frameComb_dots,frameComb_dots]
  ring

theorem sphericalDirectionalDerivative (θ φ a b c atime bt ct aθ bθ cθ : ℝ) :
    (fun i => a*dr θ φ atime bt ct i + b*dθ θ φ a b c aθ bθ cθ i + c*dφ θ φ a b c i) =
      frameComb θ φ (-a*atime+b*aθ-b^2-c^2)
        (-a*bt+b*bθ+a*b-c^2*(Real.cos θ/Real.sin θ))
        (-a*ct+b*cθ+a*c+b*c*(Real.cos θ/Real.sin θ)) := by
  funext i
  unfold dr dθ dφ frameComb
  ring

#print axioms sphericalFrame
#print axioms polarCombinationDerivative
#print axioms azimuthCombinationDerivative
#print axioms sphericalDivergence
#print axioms sphericalDirectionalDerivative
end OseenRecovery
