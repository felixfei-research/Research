import CDBipMomentCross
import CDBipObstruction

open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
namespace CDBipartite

def Seven : Fin 7 → (ℝ×ℝ×ℝ) :=
  ![(-1,1,1),(1,-1,1),(1,1,-1),(-1,-1,1),(-1,1,-1),(1,-1,-1),(-1,-1,-1)]

def momentL : V25 := ∑ j : Fin 7, (1/7:ℝ) • featXYZ (Seven j)
def momentD (t s : ℝ) : V25 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,t,t^2,-t+s]
def certificateF (t : ℝ) : V25 :=
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,t^2,1-2*t,1,1]

theorem momentL_mem : momentL∈moments := by
  have hv (j : Fin 7) : Seven j∈omega := by
    fin_cases j <;> norm_num [Seven,omega,SphereQuartic]
  have hSum : ∑ _ : Fin 7, (1/7:ℝ)=1 := by norm_num
  exact (convex_convexHull ℝ _).sum_mem (fun _ _=>by norm_num) hSum
    (fun j _=>subset_convexHull ℝ _ ⟨Seven j,hv j,rfl⟩)

theorem momentL_pair (a : V25) :
    pair25 a momentL = (coeffOfVector a).meanSeven := by
  change (pairLinear a) momentL = _
  unfold momentL
  simp only [map_sum,map_smul,smul_eq_mul]
  change (∑ j : Fin 7, (1/7:ℝ)*pair25 a (featXYZ (Seven j)))=_
  simp [featXYZ,paired_is_actual,Fin.sum_univ_succ,Seven,Coeff.meanSeven]
  ring

theorem momentD_pair (a : V25) (t s : ℝ) :
    pair25 a (momentD t s)=(coeffOfVector a).aa+(coeffOfVector a).ab*t+
      (coeffOfVector a).bb*t^2+(coeffOfVector a).d*(-t+s) := by
  norm_num [pair25,momentD,coeffOfVector,Fin.sum_univ_succ]
  change a 21+(a 22*t+(a 23*t^2+a 24*(-t+s)))=_
  ring

theorem certificateF_actual (t x y z : ℝ) :
    (coeffOfVector (certificateF t)).val x y z=H x y z+q x*q y+(q y-t*q x)^2 := by
  have hv : coeffOfVector (certificateF t) =
     (⟨⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,0⟩,t^2,1-2*t,1,1⟩ : Coeff) := rfl
  rw [hv]
  simp only [Coeff.val,Base.val,zero_mul,mul_zero,zero_add,add_zero]
  ring

theorem certificateF_nonneg (t : ℝ) (ht : 1≤t) : nonnegCert (certificateF t) := by
  intro p hp
  rw [featXYZ,paired_is_actual,certificateF_actual]
  exact separator_nonnegative ht hp

theorem certificateF_mean (t : ℝ) : pair25 (certificateF t) momentL=0 := by
  rw [momentL_pair]
  simp only [Coeff.meanSeven,certificateF_actual]
  norm_num [q,H]

theorem certificateF_D (t s : ℝ) : pair25 (certificateF t) (momentD t s)=s := by
  rw [momentD_pair]
  change t^2+(1-2*t)*t+1*t^2+1*(-t+s)=s
  ring

def ell (J : V25) (t s ε η : ℝ) : V25 :=
  momentL + η • (momentD t s + ε • (J-momentL))

theorem mass_ell {J : V25} (hJ : J∈moments) (t s ε η : ℝ) : ell J t s ε η 0=1 := by
  have hL := mass_moment momentL_mem
  change momentL 0+η*(0+ε*(J 0-momentL 0))=1
  simp [hL,mass_moment hJ]

theorem approach_inside {J : V25} (hJ : J∈moments) (hj : ∀ a∈unitCert,0<pair25 a J)
    (t s ε : ℝ) (hs : 0≤s ∨ t*(1+t)≤-t+s) (hε : 0<ε) :
    ∀ᶠ η in 𝓝 (0:ℝ), 0<η → ell J t s ε η∈moments := by
  have hd (a : V25) (ha : a∈unitCert) (hz : pair25 a momentL=0) : 0≤pair25 a (momentD t s) := by
    rw [momentL_pair] at hz
    rw [momentD_pair]
    apply Coeff.face_direction_nonnegative _ _ hz t s hs
    intro x y z hS
    simpa [featXYZ,paired_is_actual] using ha.2 (x,y,z) hS
  have hd0 : momentD t s 0=0 := rfl
  obtain ⟨e,he,hIn⟩ := moment_move_inward momentL_mem hd0 hJ hj hd ε hε
  filter_upwards [gt_mem_nhds he] with η hη hη0
  exact hIn η hη0 hη

theorem approach_outside {J : V25} (hJ : J∈moments) (t s : ℝ) (ht : 1≤t) (hs : s<0) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ η>0, ell J t s ε η ∉ moments := by
  let a := certificateF t
  have hN : nonnegCert a := certificateF_nonneg t ht
  have hval (ε η : ℝ) : pair25 a (ell J t s ε η)=η*(s+ε*pair25 a J) := by
    change (pairLinear a) (ell J t s ε η)=_
    simp only [ell,map_add,map_smul,map_sub,smul_eq_mul]
    change pair25 a momentL + η*(pair25 a (momentD t s)+
      ε*(pair25 a J-pair25 a momentL))=_
    simp [a,certificateF_mean,certificateF_D]
  have hE : ∀ᶠ ε in 𝓝 (0:ℝ), s+ε*pair25 a J<0 := by
    have hc : Continuous (fun ε : ℝ => s+ε*pair25 a J) := by fun_prop
    have HH : ∀ᶠ q in 𝓝 (s+0*pair25 a J), q<0 := gt_mem_nhds (by simpa using hs)
    exact (hc.continuousAt (x := 0)).eventually HH
  filter_upwards [hE] with ε he η hy hm
  have hh := (moment_iff_positive (mass_ell hJ t s ε η)).mp hm a hN
  rw [hval] at hh
  exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg hy he)

#print axioms approach_inside
#print axioms approach_outside
end CDBipartite
