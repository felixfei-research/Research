import OseenActualRadialBaseline
open Real MeasureTheory Set Filter
noncomputable section
namespace OseenRecovery

def frobSq (J:Fin 3→Fin 3→ℝ) := vdot (J 0) (J 0)+vdot (J 1) (J 1)+vdot (J 2) (J 2)

theorem frameSquare (θ φ:ℝ) (v:Vec3) : (vdot (eR θ φ) v)^2+(vdot (eθ θ φ) v)^2+(vdot (eφ φ) v)^2=vdot v v := by
  calc
    _ = v 0^2*frameEntry θ φ 0 0+v 1^2*frameEntry θ φ 1 1+v 2^2*frameEntry θ φ 2 2+
      2*v 0*v 1*frameEntry θ φ 0 1+2*v 0*v 2*frameEntry θ φ 0 2+2*v 1*v 2*frameEntry θ φ 1 2 := by unfold frameEntry vdot; ring
    _ = _ := by simp [frameEntry_complete,vdot]; ring

theorem scaleFrameFrob (θ φ R:ℝ) (L:Vec3→L[ℝ]Vec3) :
    vdot (L (R • eR θ φ)) (L (R • eR θ φ))+vdot (L (R • eθ θ φ)) (L (R • eθ θ φ))+
      vdot (L (R • eφ φ)) (L (R • eφ φ))=R^2*frobSq (linearMatrix L) := by
  have h (v:Vec3) : L (R • v) = fun i=>R*vdot (linearMatrix L i) v := by
    rw [map_smul,←linearMatrix_apply]
    rfl
  rw [h,h,h]
  have h0:=frameSquare θ φ (linearMatrix L 0)
  have h1:=frameSquare θ φ (linearMatrix L 1)
  have h2:=frameSquare θ φ (linearMatrix L 2)
  unfold frobSq
  calc
    _ = R^2*((vdot (eR θ φ) (linearMatrix L 0))^2+(vdot (eθ θ φ) (linearMatrix L 0))^2+(vdot (eφ φ) (linearMatrix L 0))^2+
      ((vdot (eR θ φ) (linearMatrix L 1))^2+(vdot (eθ θ φ) (linearMatrix L 1))^2+(vdot (eφ φ) (linearMatrix L 1))^2)+
      ((vdot (eR θ φ) (linearMatrix L 2))^2+(vdot (eθ θ φ) (linearMatrix L 2))^2+(vdot (eφ φ) (linearMatrix L 2))^2)) := by unfold vdot; ring
    _ = _ := by rw [←h0,←h1,←h2]

def gradFactor (p:Params) (N:ℝ) :ℝ :=
    (At p N⁻¹)^2+(Bt p N⁻¹)^2+(Ct p N⁻¹)^2+
    (AθRaw p N-B p N⁻¹)^2+(Bθ p N⁻¹+A p N⁻¹)^2+(CθRaw p N)^2+
    (C p N⁻¹)^2+(C p N⁻¹*p.cotθ)^2+(A p N⁻¹+B p N⁻¹*p.cotθ)^2

theorem cartGradientFactor (T γ l0 l r r0 N:ℝ) (x:Vec3)
    (hT:32<T) (hγ:0<γ) (h1:l0<l) (h2:l<r) (h3:r<r0) (hN:2≤N)
    (hx:x∈regularChart T γ l0 l r r0) :
    (Real.exp (-(x 0)))^2*frobSq (Jcart T γ l0 l r r0 N (chartMap x))=gradFactor (physicalParams T γ l0 l r r0 N (x 0) (x 1)) N := by
  obtain ⟨hr,ht,hp⟩:=chartDirectionalRelations T γ l0 l r r0 N x hT hγ h1 h2 h3 hN hx
  have h:=scaleFrameFrob (x 1) (x 2) (Real.exp (-(x 0))) (fderiv ℝ (cartField T γ l0 l r r0 N) (chartMap x))
  rw [hr,ht,hp] at h
  unfold Jcart
  rw [←h]
  unfold dr dθ dφ gradFactor
  simp only [frameComb_dots]
  simp only [physicalParams, polarParams] <;> ring

#print axioms cartGradientFactor
end OseenRecovery
