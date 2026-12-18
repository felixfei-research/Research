import CircumradiusDirichletGeometryDraft
import CircumradiusDirichletOperatorDraft
import CircumradiusDirichletPowerJetDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

def capTangentOffset (n c : E) (θ : ℝ) (x : E) :=
  tangentialProjection n (x-c)+θ • n

def capWeight (n c : E) (θ k : ℝ) (x : E) := Real.cos (k*‖capTangentOffset n c θ x‖)

def capBarrier (n x₀ c : E) (θ k α β δ : ℝ) (x : E) :=
  (inwardCoordinate n x₀ x+δ)^(α*β)*(capWeight n c θ k x)^(1-α)

theorem capTangentOffset_ne (n c x : E) (hn : ‖n‖=1) (θ : ℝ) (hθ : θ≠0) :
    capTangentOffset n c θ x≠0 := by
  have hh : inner ℝ n (capTangentOffset n c θ x)=θ := by
    simp [capTangentOffset,inner_add_right,tangentialProjection_orthogonal n _ hn,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
  intro hz
  rw [hz,inner_zero_right] at hh
  exact hθ hh.symm

theorem capTangentOffset_contDiff (n c : E) (θ : ℝ) : ContDiff ℝ 2 (capTangentOffset n c θ) := by
  unfold capTangentOffset tangentialProjection
  change ContDiff ℝ 2 (fun x=>x-c-(innerSL ℝ n (x-c)) • n+θ • n)
  fun_prop

theorem capWeight_contDiffAt (n c x : E) (θ k : ℝ) (hn : ‖n‖=1) (hθ : θ≠0) :
    ContDiffAt ℝ 2 (capWeight n c θ k) x := by
  exact (((contDiffAt_norm ℝ (capTangentOffset_ne n c x hn θ hθ)).comp x
    (capTangentOffset_contDiff n c θ).contDiffAt).const_smul k).cos

theorem radial_cosine_axis_arbitrary (k : ℝ) (hk : 0<k) (v e : E) (hv : v≠0)
    (hr : k*‖v‖≤Real.pi/2) :
    deriv (deriv (fun t : ℝ=>Real.cos (k*‖v+t • e‖))) 0 +
      k^2*‖e‖^2*Real.cos (k*‖v‖)≤0 := by
  let f := fun z : E=>Real.cos (k*‖z‖)
  have hf : ContDiffAt ℝ 2 f v := ((contDiffAt_norm ℝ hv).const_smul k).cos
  change deriv (deriv (fun t : ℝ=>f (v+t • e))) 0 + k^2*‖e‖^2*f v≤0
  rw [actual_rayleigh_matches_directional_derivative f v e hf]
  by_cases hz : e=0
  · simp [hz,actualSecondFrechetRayleigh]
  · let en := ‖e‖⁻¹ • e
    have hn : ‖en‖=1 := by simp [en,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),norm_ne_zero_iff.mpr hz]
    have h := (radial_cosine_axis_upper_second k hk v en hn hr).2
    simp only [zero_smul,add_zero] at h
    change deriv (deriv (fun t : ℝ=>f (v+t • en))) 0+k^2*f v≤0 at h
    rw [actual_rayleigh_matches_directional_derivative f v en hf] at h
    have he : e=‖e‖ • en := by
      unfold en
      rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
    have hh : actualSecondFrechetRayleigh f v e=‖e‖^2*actualSecondFrechetRayleigh f v en := by
      unfold actualSecondFrechetRayleigh
      conv_lhs => rw [he]
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    rw [hh]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖e‖) h]

theorem capWeight_axis_curvature (n c x e : E) (θ k : ℝ) (hn : ‖n‖=1)
    (hθ : θ≠0) (hk : 0<k) (hRange : k*‖capTangentOffset n c θ x‖≤Real.pi/2) :
    deriv (deriv (fun t : ℝ=>capWeight n c θ k (x+t • e))) 0 +
      k^2*‖tangentialProjection n e‖^2*capWeight n c θ k x≤0 := by
  have h : (fun t : ℝ=>capWeight n c θ k (x+t • e)) =
      (fun t : ℝ=>Real.cos (k*‖capTangentOffset n c θ x+t • tangentialProjection n e‖)) := by
    funext t
    unfold capWeight capTangentOffset
    rw [show x+t • e-c=(x-c)+t • e by abel,tangentialProjection_axis]
    congr 2
    abel
  rw [h]
  exact radial_cosine_axis_arbitrary k hk _ _ (capTangentOffset_ne n c x hn θ hθ) hRange

set_option maxHeartbeats 1600000 in
theorem capBarrier_strict_curvature
    (n x₀ c x e : E) (θ k α β δ lam : ℝ)
    (hn : ‖n‖=1) (he : ‖e‖=1) (hθ : θ≠0) (hk : 0<k) (hα : α∈Ioo (0:ℝ) 1)
    (hs : 0 < inwardCoordinate n x₀ x+δ)
    (hRange : k*‖capTangentOffset n c θ x‖<Real.pi/2)
    (hNormal : lam<α*β*(1-β)/(inwardCoordinate n x₀ x+δ)^2)
    (hTangent : lam<(1-α)*k^2) :
    ContDiffAt ℝ 2 (capBarrier n x₀ c θ k α β δ) x ∧
      deriv (deriv (fun t : ℝ=>capBarrier n x₀ c θ k α β δ (x+t • e))) 0+
        lam*capBarrier n x₀ c θ k α β δ x<0 := by
  let s := inwardCoordinate n x₀ x+δ
  let p := inner ℝ n e
  let w := capWeight n c θ k
  let G := fun t : ℝ=>w (x+t • e)
  let H := fun t : ℝ=>s+t*p
  let F := fun t : ℝ=>H t^β
  have hposw : 0<w x := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have hh := mul_nonneg hk.le (norm_nonneg (capTangentOffset n c θ x))
      linarith [Real.pi_pos]
    · exact hRange
  have hGC : ContDiffAt ℝ 2 G 0 := by
    have hγ : ContDiffAt ℝ 2 (fun t : ℝ=>x+t • e) 0 := by fun_prop
    have hwC : ContDiffAt ℝ 2 w ((fun t : ℝ=>x+t • e) 0) := by
      simpa using capWeight_contDiffAt n c x θ k hn hθ
    exact ContDiffAt.comp (g:=w) (f:=fun t : ℝ=>x+t • e) (0:ℝ) hwC hγ
  have hFC : ContDiffAt ℝ 2 F 0 := ((by dsimp [H]; fun_prop : ContDiffAt ℝ 2 H 0)).rpow_const_of_ne
    (by simpa [H,s] using hs.ne')
  have hG0 : G 0=w x := by simp [G]
  have hH0 : H 0=s := by simp [H]
  have hF0 : F 0=s^β := by simp [F,hH0]
  have hCD : ContDiffAt ℝ 2 (fun y=>inwardCoordinate n x₀ y+δ) x := by
    unfold inwardCoordinate
    change ContDiffAt ℝ 2 (fun y=>innerSL ℝ n (y-x₀)+δ) x
    fun_prop
  refine ⟨(hCD.rpow_const_of_ne hs.ne').mul ((capWeight_contDiffAt n c x θ k hn hθ).rpow_const_of_ne hposw.ne'),?_⟩
  have hHdiff (t : ℝ) : HasDerivAt H p t := by
    simpa [H] using (((hasDerivAt_id t).mul_const p).const_add s)
  have hH' : deriv H=(fun _=>p) := funext fun t=>(hHdiff t).deriv
  have hF'' := (rpow_positive_second_jet
    (show ContDiffAt ℝ 2 H 0 by unfold H; fun_prop) (show 0<H 0 by rw [hH0]; exact hs) β).2
  change deriv (deriv F) 0=_ at hF''
  rw [hH',hH0,deriv_const] at hF''
  have hnF : -(deriv (deriv F) 0/F 0)=β*(1-β)*p^2/s^2 := by
    rw [hF'',hF0]
    simp only [mul_zero,zero_add]
    rw [Real.rpow_sub (x:=s) hs,Real.rpow_two]
    have hβ : s^β≠0 := (Real.rpow_pos_of_pos hs β).ne'
    calc
      _ = -(β*(β-1)*p^2/s^2*(s^β)/(s^β)) := by ring
      _ = _ := by rw [mul_div_assoc,div_self hβ,mul_one]; ring
  have htG := capWeight_axis_curvature n c x e θ k hn hθ hk hRange.le
  change deriv (deriv G) 0+k^2*‖tangentialProjection n e‖^2*w x≤0 at htG
  have hdG : k^2*‖tangentialProjection n e‖^2≤ -(deriv (deriv G) 0/G 0) := by
    rw [hG0,←neg_div]
    exact (le_div_iff₀ hposw).mpr (by linarith only [htG])
  have hCurv := geometric_mean_second_ratio hFC hGC
    (by rw [hF0]; exact Real.rpow_pos_of_pos hs _) (by rw [hG0]; exact hposw) α
  let B := fun t : ℝ=>F t^α*G t^(1-α)
  have hHC : Continuous H := by unfold H; fun_prop
  have hNear : ∀ᶠ t in 𝓝 (0:ℝ), 0<H t :=
    hHC.continuousAt.eventually (Ioi_mem_nhds (show 0<H 0 by rwa [hH0]))
  have hB : (fun t : ℝ=>capBarrier n x₀ c θ k α β δ (x+t • e)) =ᶠ[𝓝 0] B := by
    filter_upwards [hNear] with t ht
    have hs' : inwardCoordinate n x₀ (x+t • e)+δ=H t := by
      unfold inwardCoordinate H s p
      rw [show x+t • e-x₀=(x-x₀)+t • e by abel,inner_add_right,real_inner_smul_right]
      dsimp [inwardCoordinate]
      ring
    have hPow : ((H t)^β)^α=(H t)^(α*β) := by
      rw [←Real.rpow_mul ht.le,mul_comm β α]
    unfold capBarrier B F G w
    rw [hs']
    exact congrArg (fun z=>z*capWeight n c θ k (x+t • e)^(1-α)) hPow.symm
  have hBC0 : 0<B 0 := by dsimp [B]; rw [hF0,hG0]; positivity
  let N := α*β*(1-β)/s^2
  let T := (1-α)*k^2
  let m := min N T
  have hm : lam<m := lt_min hNormal hTangent
  let q := ‖tangentialProjection n e‖
  have hsum : p^2+q^2=1 := projection_direction_sum_sq n e hn he
  have hh1 : m*p^2≤N*p^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hh2 : m*q^2≤T*q^2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have hh3 := mul_le_mul_of_nonneg_left hdG (sub_nonneg.mpr hα.2.le)
  have hCS : 0≤α*(1-α)*(deriv F 0/F 0-deriv G 0/G 0)^2 :=
    mul_nonneg (mul_nonneg hα.1.le (sub_nonneg.mpr hα.2.le)) (sq_nonneg _)
  have hh : m≤ -(deriv (deriv B) 0)/B 0 := by
    change -(deriv (deriv B) 0)/B 0=_ at hCurv
    rw [hCurv]
    have hFval : -(α*(deriv (deriv F) 0/F 0))=N*p^2 := by
      rw [←mul_neg,hnF]
      dsimp [N]
      ring
    rw [hFval]
    have hGval : -((1-α)*(deriv (deriv G) 0/G 0))= (1-α)*(-(deriv (deriv G) 0/G 0)) := by ring
    rw [show N*p^2-(1-α)*(deriv (deriv G) 0/G 0) =
      N*p^2+ -((1-α)*(deriv (deriv G) 0/G 0)) by ring,hGval]
    have hM : m*p^2+m*q^2=m := by rw [←mul_add,hsum,mul_one]
    have hTq : T*q^2≤(1-α)*(-(deriv (deriv G) 0/G 0)) := by
      dsimp [T,q]
      rw [mul_assoc]
      exact hh3
    linarith only [hh1,hh2,hTq,hCS,hM]
  have hh' := (lt_div_iff₀ hBC0).mp (hm.trans_le hh)
  have hv0 : capBarrier n x₀ c θ k α β δ x=B 0 := by
    have hh := hB.eq_of_nhds
    simpa using hh
  rw [hB.deriv.deriv_eq,hv0]
  linarith only [hh']

#print axioms capBarrier_strict_curvature
end
end Circumradius
