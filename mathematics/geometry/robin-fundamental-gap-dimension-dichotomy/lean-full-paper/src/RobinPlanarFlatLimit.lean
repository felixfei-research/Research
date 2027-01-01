import RobinPlanarScaleNormalize
import RobinHausdorffConvexLimit
import RobinCompactBodyExtraction
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
theorem planar_noncollinear_solid {K : Set (Point 2)} (hK : Convex ℝ K)
    (h0 : planeCart 0 0∈K) (h1 : planeCart 1 0∈K) {x y : ℝ} (hp : planeCart x y∈K) (hy : y≠0) :
    (interior K).Nonempty := by
  let O : Set (Point 2):={z | 0<euclideanY z/y ∧ 0<euclideanX z-x*(euclideanY z/y) ∧
      (euclideanY z/y)+(euclideanX z-x*(euclideanY z/y))<1}
  have hT : Continuous (fun z : Point 2=>euclideanY z/y):=euclideanY_lipschitz.continuous.div_const _
  have hS : Continuous (fun z : Point 2=>euclideanX z-x*(euclideanY z/y)):=
    euclideanX_lipschitz.continuous.sub (continuous_const.mul hT)
  have hO : IsOpen O:= (isOpen_lt continuous_const hT).inter ((isOpen_lt continuous_const hS).inter (isOpen_lt (hT.add hS) continuous_const))
  have hSub : O⊆K := by
    intro z hz
    let t:=euclideanY z/y
    let s:=euclideanX z-x*t
    change 0<t ∧ 0<s ∧ t+s<1 at hz
    have hTS : 0<t+s := add_pos hz.1 hz.2.1
    have hs : 0≤s/(s+t):=div_nonneg hz.2.1.le (by linarith)
    have ht : 0≤t/(s+t):=div_nonneg hz.1.le (by linarith)
    have hSum : s/(s+t)+t/(s+t)=1:=by rw [←add_div,div_self (by linarith)]
    have H:=hK h1 hp hs ht hSum
    have H':=hK h0 H (show 0≤1-(s+t) by linarith [hz.2.2]) (show 0≤s+t by linarith) (by ring : 1-(s+t)+(s+t)=1)
    have he : (1-(s+t))•(planeCart 0 0)+(s+t)•((s/(s+t))•planeCart 1 0+(t/(s+t))•planeCart x y)=z := by
      rw [show planeCart 0 0=(0:Point 2) from planeCart_reconstruct 0,smul_zero,zero_add,smul_add,smul_smul,smul_smul]
      have Hs : (s+t)*(s/(s+t))=s:=by field_simp [show s+t≠0 by linarith]
      have Ht : (s+t)*(t/(s+t))=t:=by field_simp [show s+t≠0 by linarith]
      rw [Hs,Ht]
      rw [←planeCart_reconstruct z]
      ext i
      fin_cases i
      · simp [s,t,planeCart,PiLp.smul_apply,euclideanX]
        ring
      · simp [s,t,planeCart,PiLp.smul_apply,euclideanY]
        field_simp [hy]
    rwa [he] at H'
  have hP : planeCart ((1+x)/3) (y/3)∈O := by
    change 0<(y/3)/y ∧ 0<(1+x)/3-x*((y/3)/y) ∧ (y/3)/y+((1+x)/3-x*((y/3)/y))<1
    have he : (y/3)/y=1/3 := by field_simp [hy]
    rw [he]
    exact ⟨by norm_num,by linarith,by linarith⟩
  exact ⟨_,interior_maximal hSub hO hP⟩
theorem planar_flat_limit_on_axis {K : Set (Point 2)} (hK : Convex ℝ K)
    (h0 : planeCart 0 0∈K) (h1 : planeCart 1 0∈K) (hI : interior K=∅) :
    ∀ z∈K,euclideanY z=0 := by
  intro z hz
  by_contra hn
  have hp : planeCart (euclideanX z) (euclideanY z)∈K:=by simpa only [planeCart_reconstruct] using hz
  have H:=planar_noncollinear_solid hK h0 h1 hp hn
  rw [hI] at H
  exact H.ne_empty rfl
#print axioms planar_noncollinear_solid
#print axioms planar_flat_limit_on_axis
end RobinFull
