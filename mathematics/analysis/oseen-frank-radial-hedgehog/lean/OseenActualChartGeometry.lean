import OseenActualSphericalGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real
noncomputable section
namespace OseenRecovery

def chart (t θ φ : ℝ) : Vec3 := fun i=>Real.exp (-t)*eR θ φ i

theorem chartTimeDerivative (t θ φ : ℝ) (i:Fin 3) :
    HasDerivAt (fun x=>chart x θ φ i) (-Real.exp (-t)*eR θ φ i) t := by
  convert (((hasDerivAt_id t).neg.exp).mul_const (eR θ φ i)) using 1
  simp <;> ring

theorem chartPolarDerivative (t θ φ : ℝ) (i:Fin 3) :
    HasDerivAt (fun x=>chart t x φ i) (Real.exp (-t)*eθ θ φ i) θ :=
  ((polarFrameDerivative θ φ i).1).const_mul _

theorem chartAzimuthDerivative (t θ φ : ℝ) (i:Fin 3) :
    HasDerivAt (fun x=>chart t θ x i) (Real.exp (-t)*Real.sin θ*eφ φ i) φ := by
  convert ((azimuthFrameDerivative θ φ i).1).const_mul (Real.exp (-t)) using 1
  ring

def triple (u v w : Vec3) :=
  u 0*(v 1*w 2-v 2*w 1)-u 1*(v 0*w 2-v 2*w 0)+u 2*(v 0*w 1-v 1*w 0)

theorem sphericalTriple (θ φ:ℝ) : triple (eR θ φ) (eθ θ φ) (eφ φ)=1 := by
  simp [triple,eR,eθ,eφ]
  calc
    _ = (Real.sin θ^2+Real.cos θ^2)*(Real.sin φ^2+Real.cos φ^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,Real.sin_sq_add_cos_sq]; norm_num

theorem chartJacobian (t θ φ:ℝ) :
    triple (fun i=>-Real.exp (-t)*eR θ φ i) (fun i=>Real.exp (-t)*eθ θ φ i)
      (fun i=>Real.exp (-t)*Real.sin θ*eφ φ i)=-(Real.exp (-t))^3*Real.sin θ := by
  calc
    _ = -(Real.exp (-t))^3*Real.sin θ*triple (eR θ φ) (eθ θ φ) (eφ φ) := by unfold triple; ring
    _ = _ := by rw [sphericalTriple]; ring

theorem chartJacobianAbsolute (t θ φ:ℝ) (hθ:0≤Real.sin θ) :
    |triple (fun i=>-Real.exp (-t)*eR θ φ i) (fun i=>Real.exp (-t)*eθ θ φ i)
      (fun i=>Real.exp (-t)*Real.sin θ*eφ φ i)|=(Real.exp (-t))^3*Real.sin θ := by
  rw [chartJacobian,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg (by positivity) hθ)]

def matVec (J : Fin 3→Fin 3→ℝ) (u : Vec3) : Vec3 := fun i=>vdot (J i) u
def curl3 (J : Fin 3→Fin 3→ℝ) : Vec3 := ![J 2 1-J 1 2,J 0 2-J 2 0,J 1 0-J 0 1]
def cross3 (u v : Vec3) : Vec3 := ![u 1*v 2-u 2*v 1,u 2*v 0-u 0*v 2,u 0*v 1-u 1*v 0]

theorem unitCurlContraction (u : Vec3) (J : Fin 3→Fin 3→ℝ)
    (hunit : ∀ j : Fin 3, vdot u (fun i=>J i j)=0) :
    cross3 u (curl3 J) = fun i=>-matVec J u i := by
  funext i
  have h0 := hunit 0
  have h1 := hunit 1
  have h2 := hunit 2
  unfold vdot at h0 h1 h2
  fin_cases i <;> simp [cross3,curl3,matVec,vdot] <;> linarith only [h0,h1,h2]

theorem unitCurlBendNorm (u : Vec3) (J : Fin 3→Fin 3→ℝ)
    (hunit : ∀ j : Fin 3, vdot u (fun i=>J i j)=0) :
    vdot (cross3 u (curl3 J)) (cross3 u (curl3 J))=vdot (matVec J u) (matVec J u) := by
  rw [unitCurlContraction u J hunit]
  unfold vdot; ring

theorem unitPathDerivative {u : ℝ→Vec3} {t:ℝ} {v:Vec3}
    (h : ∀ i:Fin 3,HasDerivAt (fun x=>u x i) (v i) t)
    (hunit : ∀ x:ℝ,vdot (u x) (u x)=1) : vdot (u t) v=0 := by
  have hd := (((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2))
  have he : (fun x => u x 0*u x 0+u x 1*u x 1+u x 2*u x 2) = fun _ => (1:ℝ) := by
    funext x; exact hunit x
  change HasDerivAt (fun x=>u x 0*u x 0+u x 1*u x 1+u x 2*u x 2) _ t at hd
  rw [he] at hd
  have hz := hd.unique (hasDerivAt_const t (1:ℝ))
  unfold vdot
  linarith only [hz]

#print axioms chartJacobianAbsolute
#print axioms unitCurlBendNorm
#print axioms unitPathDerivative
end OseenRecovery
