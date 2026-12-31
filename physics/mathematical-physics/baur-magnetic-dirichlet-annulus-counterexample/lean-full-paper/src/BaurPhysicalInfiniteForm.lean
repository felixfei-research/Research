import BaurMagneticRellich
import BaurAnnularClosedTrial
noncomputable section
open Real Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurBumpSpacing (r:ℝ) (n:ℕ):ℝ:=r/(2*((n:ℝ)+1))
def baurBumpCenter (z:ℂ) (r:ℝ) {n:ℕ} (i:Fin n):ℂ:=z+((i.val:ℝ)*baurBumpSpacing r n:ℝ)
def baurBump (z:ℂ) (r:ℝ) (hr:0<r) {n:ℕ} (i:Fin n):ContDiffBump (baurBumpCenter z r i) where
  rIn:=baurBumpSpacing r n/4
  rOut:=baurBumpSpacing r n/2
  rIn_pos:=by unfold baurBumpSpacing;positivity
  rIn_lt_rOut:=by
    have H:0<baurBumpSpacing r n:=by unfold baurBumpSpacing;positivity
    linarith

def baurBumpFunction (z:ℂ) (r:ℝ) (hr:0<r) {n:ℕ} (i:Fin n) (w:ℂ):ℂ:=
  (baurBump z r hr i w:ℂ)

theorem baur_bump_center_dist (z:ℂ) (r:ℝ) (hr:0<r) {n:ℕ} (i j:Fin n):
    dist (baurBumpCenter z r i) (baurBumpCenter z r j)=|(i.val:ℝ)-(j.val:ℝ)| *baurBumpSpacing r n := by
  rw [dist_eq_norm]
  unfold baurBumpCenter
  rw [show z+((i.val:ℝ)*baurBumpSpacing r n:ℝ)-(z+((j.val:ℝ)*baurBumpSpacing r n:ℝ))=
    (((i.val:ℝ)-(j.val:ℝ))*baurBumpSpacing r n:ℝ) by push_cast;ring]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (show 0<baurBumpSpacing r n by unfold baurBumpSpacing;positivity)]

theorem baur_bump_center_inside (z:ℂ) (r:ℝ) (hr:0<r) {n:ℕ} (i:Fin n):
    dist (baurBumpCenter z r i) z+baurBumpSpacing r n/2<r := by
  rw [dist_eq_norm]
  unfold baurBumpCenter
  rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold baurBumpSpacing;positivity)]
  unfold baurBumpSpacing
  have hi:(i.val:ℝ)<n:=by exact_mod_cast i.isLt
  have H:0<2*((n:ℝ)+1):=by positivity
  apply (mul_lt_mul_iff_right₀ H).mp
  field_simp
  nlinarith

theorem baur_bump_function_dirichlet {Ω:Set ℂ} {z:ℂ} {r:ℝ} (hr:0<r) (hBall:ball z r⊆Ω)
    {n:ℕ} (i:Fin n):BaurSmoothDirichlet Ω (baurBumpFunction z r hr i) := by
  let g:=baurBump z r hr i
  have hS:tsupport (baurBumpFunction z r hr i)⊆tsupport g := by
    apply closure_mono
    intro w hw
    by_contra H
    exact hw (by simp [baurBumpFunction,g,Function.notMem_support.mp H])
  refine ⟨Complex.ofRealCLM.contDiff.comp g.contDiff,g.hasCompactSupport.isCompact.of_isClosed_subset isClosed_closure hS,?_⟩
  intro w hw
  apply hBall
  have H:=hS hw
  rw [g.tsupport_eq] at H
  have hD:dist w (baurBumpCenter z r i)≤baurBumpSpacing r n/2:=H
  exact (dist_triangle _ _ _).trans_lt (by linarith [baur_bump_center_inside z r hr i])

theorem baur_bump_kronecker (z:ℂ) (r:ℝ) (hr:0<r) {n:ℕ} (i j:Fin n):
    baurBumpFunction z r hr i (baurBumpCenter z r j)=if i=j then 1 else 0 := by
  by_cases h:i=j
  · subst j
    rw [if_pos rfl]
    unfold baurBumpFunction
    rw [(baurBump z r hr i).one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_self];exact (baurBump z r hr i).rIn_pos.le)]
    norm_num
  · rw [if_neg h]
    unfold baurBumpFunction
    have hD:baurBumpSpacing r n/2≤dist (baurBumpCenter z r j) (baurBumpCenter z r i):=by
      rw [baur_bump_center_dist z r hr j i]
      have hdiff:1≤|(j.val:ℝ)-(i.val:ℝ)|:=by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt|hgt
        · have H:i.val + 1 ≤ j.val:=by omega
          have H':(i.val:ℝ) + 1 ≤ (j.val:ℝ):=by exact_mod_cast H
          rw [abs_of_nonneg (show 0≤(j.val:ℝ)-(i.val:ℝ) by linarith)]
          linarith
        · have H:j.val + 1 ≤ i.val:=by omega
          have H':(j.val:ℝ) + 1 ≤ (i.val:ℝ):=by exact_mod_cast H
          rw [abs_of_nonpos (show (j.val:ℝ)-(i.val:ℝ)≤0 by linarith)]
          linarith
      have hp:0<baurBumpSpacing r n:=by unfold baurBumpSpacing;positivity
      nlinarith [mul_le_mul_of_nonneg_right hdiff hp.le]
    rw [(baurBump z r hr i).zero_of_le_dist hD]
    norm_num

theorem baur_bump_Lp_independent {Ω:Set ℂ} {z:ℂ} {r:ℝ} (hr:0<r) (hBall:ball z r⊆Ω) (n:ℕ):
    LinearIndependent ℂ (fun i:Fin n=>baurPlaneToLp (baurBumpFunction z r hr i)) := by
  have hF(i:Fin n):MemLp (baurBumpFunction z r hr i) 2 volume:=
    (baur_bump_function_dirichlet hr hBall i).1.continuous.memLp_of_hasCompactSupport (baur_bump_function_dirichlet hr hBall i).2.1
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  rw [←baur_ToLp_linear_combo _ hF c] at h
  have hm:MemLp (fun w:ℂ=>∑ j,c j*baurBumpFunction z r hr j w) 2 volume:=memLp_finset_sum _ (fun j _=>(hF j).const_mul _)
  have ha:=baur_plane_ToLp_ae hm
  rw [h] at ha
  have hZero:(fun w:ℂ=>∑ j,c j*baurBumpFunction z r hr j w)=ᵐ[volume] (0:ℂ→ℂ):=
    ha.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  have hC:Continuous (fun w:ℂ=>∑ j,c j*baurBumpFunction z r hr j w):=
    continuous_finset_sum _ (fun j _=>continuous_const.mul (baur_bump_function_dirichlet hr hBall j).1.continuous)
  have hEq:=Measure.eq_of_ae_eq hZero hC continuous_const
  have H:=congrFun hEq (baurBumpCenter z r i)
  simp only [Pi.zero_apply,baur_bump_kronecker,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at H
  exact H

#print axioms baur_bump_function_dirichlet
#print axioms baur_bump_kronecker
#print axioms baur_bump_Lp_independent
end BaurAnnulus
