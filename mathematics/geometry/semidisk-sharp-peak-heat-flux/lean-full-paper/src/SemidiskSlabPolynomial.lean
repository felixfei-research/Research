import SemidiskInteriorEquation
import SemidiskCircleComparison
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
noncomputable section
open Set Filter MeasureTheory Metric EndoJordan EndoConnected
open scoped Topology InnerProductSpace ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000

def affineCoord (L:Point→L[ℝ]ℝ) (p z:Point):ℝ:=L (z-p)
def affineSquare (L:Point→L[ℝ]ℝ) (p z:Point):ℝ:=(affineCoord L p z)^2
def affineEnergy (L:Point→L[ℝ]ℝ):ℝ:=(L (1,0))^2+(L (0,1))^2
def slabBarrier (L:Point→L[ℝ]ℝ) (p:Point) (D ε A:ℝ) (z:Point):ℝ:=
  A*(affineCoord L p z+ε)*(D+ε-affineCoord L p z)

theorem affineCoord_smooth (L:Point→L[ℝ]ℝ) (p:Point):ContDiff ℝ ∞ (affineCoord L p) :=
  L.contDiff.comp (by fun_prop)

theorem affineCoord_fderiv (L:Point→L[ℝ]ℝ) (p z:Point) : fderiv ℝ (affineCoord L p) z=L := by
  have H:HasFDerivAt (affineCoord L p) L z := by
    convert L.hasFDerivAt.comp z ((hasFDerivAt_id z).sub (hasFDerivAt_const p z)) using 1
    simp
  exact H.fderiv

theorem slabBarrier_smooth (L:Point→L[ℝ]ℝ) (p:Point) (D ε A:ℝ) :
    ContDiff ℝ ∞ (slabBarrier L p D ε A) := by
  unfold slabBarrier
  exact (contDiff_const.mul ((affineCoord_smooth L p).add contDiff_const)).mul (contDiff_const.sub (affineCoord_smooth L p))

theorem slabBarrier_partial (L:Point→L[ℝ]ℝ) (p:Point) (D ε A:ℝ) (z v:Point):
    fderiv ℝ (slabBarrier L p D ε A) z v=A*(D-2*affineCoord L p z)*L v := by
  let q:=affineCoord L p
  have hd:HasFDerivAt q L z := by rw [←affineCoord_fderiv L p z];exact ((affineCoord_smooth L p).differentiable (by simp) z).hasFDerivAt
  have H:=(((hd.add_const ε).const_mul A).mul (hd.const_sub (D+ε))).fderiv
  change fderiv ℝ ((fun y=>A*(q y+ε)) * (fun y=>D+ε-q y)) z v=_
  rw [H]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul]
  change _=A*(D-2*q z)*L v
  ring

theorem slabBarrier_lap (L:Point→L[ℝ]ℝ) (p:Point) (D ε A:ℝ) (z:Point) :
    planarLaplacian (slabBarrier L p D ε A) z= -2*A*affineEnergy L := by
  let q:=affineCoord L p
  have hd:HasFDerivAt q L z := by rw [←affineCoord_fderiv L p z];exact ((affineCoord_smooth L p).differentiable (by simp) z).hasFDerivAt
  have he(i:Fin 2):(fun w=>fderiv ℝ (slabBarrier L p D ε A) w (axis i))=
      fun w=>A*(D-2*q w)*L (axis i) := funext (fun w=>slabBarrier_partial L p D ε A w (axis i))
  have h1(i:Fin 2):fderiv ℝ (fun w=>A*(D-2*q w)*L (axis i)) z (axis i)= -2*A*(L (axis i))^2 := by
    have H:=(((hd.const_mul (2:ℝ)).const_sub D).const_mul A).mul_const (L (axis i))
    rw [H.fderiv]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul]
    ring
  unfold planarLaplacian
  simp_rw [he,h1]
  rw [Fin.sum_univ_two]
  unfold affineEnergy axis
  norm_num
  ring

theorem affineEnergy_nonzero {L:Point→L[ℝ]ℝ} (hL:‖L‖=1) : (1:ℝ)/2≤affineEnergy L := by
  have hE:∀ z:Point,L z=z.1*L (1,0)+z.2*L (0,1):=by
    intro z
    have H:z=z.1 • ((1,0):Point)+z.2 • ((0,1):Point):=by ext <;> simp
    calc L z=L (z.1 • ((1,0):Point)+z.2 • ((0,1):Point)):=congrArg L H
      _=_:=by rw [map_add,map_smul,map_smul];rfl
  have hb:‖L‖≤|L (1,0)|+|L (0,1)| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    rw [Real.norm_eq_abs,hE]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have h1:|z.1|≤‖z‖:=by rw [Prod.norm_def];exact le_max_left _ _
    have h2:|z.2|≤‖z‖:=by rw [Prod.norm_def];exact le_max_right _ _
    calc |z.1| * |L (1,0)|+|z.2| * |L (0,1)|≤‖z‖*|L (1,0)|+‖z‖*|L (0,1)| :=
           add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
       _=_:=by ring
  rw [hL] at hb
  have H:(1:ℝ)^2≤(|L (1,0)|+|L (0,1)|)^2:=pow_le_pow_left₀ (by norm_num) hb 2
  unfold affineEnergy
  nlinarith [sq_nonneg (|L (1,0)|-|L (0,1)|),sq_abs (L (1,0)),sq_abs (L (0,1))]

theorem supporting_affine {Ω:Set Point} (ho:IsOpen Ω) (hconv:Convex ℝ Ω) (hn:Ω.Nonempty) {p:Point}
    (hp:p∉Ω) : ∃ L:Point→L[ℝ]ℝ,‖L‖=1 ∧ ∀ z∈Ω,0<affineCoord L p z := by
  obtain ⟨L,hL⟩:=geometric_hahn_banach_point_open hconv ho hp
  obtain ⟨z,hz⟩:=hn
  have hN : L≠0:=by intro H;have hh:=hL z hz;rw [H] at hh;simp at hh
  have hpN:0<‖L‖:=norm_pos_iff.mpr hN
  refine ⟨‖L‖⁻¹ • L,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hpN.le),inv_mul_cancel₀ hpN.ne']
  · intro y hy
    unfold affineCoord
    rw [ContinuousLinearMap.smul_apply,map_sub,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hpN) (sub_pos.mpr (hL y hy))

#print axioms slabBarrier_lap
#print axioms affineEnergy_nonzero
#print axioms supporting_affine
end SemidiskPhysical
