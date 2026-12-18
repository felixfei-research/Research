import CircumradiusDirichletStrictBarrierDraft

namespace Circumradius
open Set Filter Metric
open scoped Topology InnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

structure CapParameters (n x₀ c : E) (R k0 : ℝ) where
  θ : ℝ
  k : ℝ
  α : ℝ
  s0 : ℝ
  lam : ℝ
  w0 : ℝ
  hθ : 0<θ
  hk : 0<k
  hα : α∈Ioo (0:ℝ) 1
  hs0 : 0<s0
  hlam : k0^2<lam
  hTangent : lam<(1-α)*k^2
  hw0 : 0<w0
  hNormal : ∀ s δ : ℝ, 0≤s → s≤s0 → 0<δ → δ<s0 →
    lam<α*(1/2)*(1-1/2)/(s+δ)^2
  hRange : ∀ x : E, ‖x-c‖≤R → inwardCoordinate n x₀ x≤s0 →
     k*‖capTangentOffset n c θ x‖<Real.pi/2 ∧ w0≤capWeight n c θ k x ∧ capWeight n c θ k x≤1

set_option maxHeartbeats 2000000 in
theorem select_cap_parameters (n x₀ c : E) (hn : ‖n‖=1) (R : ℝ) (hR : 0<R)
    (hd : 0 < inwardCoordinate n x₀ c) (hx₀ : ‖x₀-c‖≤R) :
    Nonempty (CapParameters n x₀ c R (Real.pi/(2*R))) := by
  let d := inwardCoordinate n x₀ c
  have hdR : d≤R := by
    have hh := real_inner_le_norm n (c-x₀)
    rw [hn,one_mul,norm_sub_rev c x₀] at hh
    exact hh.trans hx₀
  let θ := d/4
  let sbar := d/2
  let r := Real.sqrt (R^2-d^2/8)
  have hrad : 0<R^2-d^2/8 := by
    have hh := pow_le_pow_left₀ hd.le hdR 2
    nlinarith only [hh,sq_pos_of_pos hR]
  have hr : 0<r := Real.sqrt_pos.mpr hrad
  have hr2 : r^2=R^2-d^2/8 := Real.sq_sqrt hrad.le
  have hrR : r<R := by nlinarith only [hr2,hr,hR,sq_pos_of_pos hd]
  let k0 := Real.pi/(2*R)
  have hk0 : 0<k0 := by dsimp [k0]; positivity
  have hkB : k0<Real.pi/(2*r) := by
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  obtain ⟨k,hkL,hkU⟩ := exists_between hkB
  have hk : 0<k := hk0.trans hkL
  have hkr : k*r<Real.pi/2 := by
    have hh := (lt_div_iff₀ (show 0<2*r by positivity)).mp hkU
    nlinarith only [hh]
  let α := (1-(k0/k)^2)/2
  have hh0 : 0<k0/k := div_pos hk0 hk
  have hh1 : k0/k<1 := (div_lt_one hk).mpr hkL
  have hα : α∈Ioo (0:ℝ) 1 := by
    have hh := pow_lt_pow_left₀ hh1 hh0.le (by norm_num : 2≠0)
    change 0<(1-(k0/k)^2)/2 ∧ (1-(k0/k)^2)/2<1
    rw [one_pow] at hh
    exact ⟨half_pos (sub_pos.mpr hh),by nlinarith only [sq_nonneg (k0/k)]⟩
  have hTan : k0^2<(1-α)*k^2 := by
    have he : (1-α)*k^2=(k^2+k0^2)/2 := by
      unfold α
      field_simp [hk.ne']
      ring
    rw [he]
    have h := pow_lt_pow_left₀ hkL hk0.le (by norm_num : 2≠0)
    linarith
  let lam := (k0^2+(1-α)*k^2)/2
  have hlam0 : k0^2<lam := by dsimp [lam]; linarith
  have hlam1 : lam<(1-α)*k^2 := by dsimp [lam]; linarith
  have hlamP : 0<lam := (sq_pos_of_pos hk0).trans hlam0
  let s0 := min sbar (Real.sqrt (α/(16*(lam+1))))
  have hs0 : 0<s0 := lt_min (half_pos hd) (Real.sqrt_pos.mpr (div_pos hα.1 (by positivity)))
  have hsbar : s0≤sbar := min_le_left _ _
  have hα0 : 0<α := hα.1
  have hs02 : s0^2≤α/(16*(lam+1)) := by
    have h := pow_le_pow_left₀ hs0.le (min_le_right sbar (Real.sqrt (α/(16*(lam+1))))) 2
    rwa [Real.sq_sqrt (by positivity : 0≤α/(16*(lam+1)))] at h
  let w0 := Real.cos (k*r)
  have hw0 : 0<w0 := Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hk.le hr.le,Real.pi_pos],hkr⟩
  refine ⟨⟨θ,k,α,s0,lam,w0,show 0<θ from div_pos hd (by norm_num),hk,hα,hs0,hlam0,hlam1,hw0,?_,?_⟩⟩
  · intro s δ hs hs' hδ hδ'
    apply (lt_div_iff₀ (sq_pos_of_pos (by linarith : 0<s+δ))).mpr
    have hA : (s+δ)^2≤4*s0^2 := by
      have h := pow_le_pow_left₀ (by linarith : 0≤s+δ) (by linarith : s+δ≤2*s0) 2
      nlinarith only [h]
    have hb := (le_div_iff₀ (by positivity : 0<16*(lam+1))).mp hs02
    have hc := mul_le_mul_of_nonneg_left hA hlamP.le
    nlinarith only [hb,hc,sq_pos_of_pos hs0]
  · intro x hx hs
    have hs' : inwardCoordinate n x₀ x≤sbar := hs.trans hsbar
    have hP := cap_tangential_radius_bound hn hx (by dsimp [sbar]; linarith : sbar≤d) hs'
    have hsq : ‖capTangentOffset n c θ x‖^2≤r^2 := by
      rw [capTangentOffset,plus_normal_shift_norm_square n _ hn,hr2]
      dsimp [θ,sbar] at *
      nlinarith only [hP,sq_nonneg d]
    have hrad : ‖capTangentOffset n c θ x‖≤r := by
      nlinarith only [hsq,norm_nonneg (capTangentOffset n c θ x),hr]
    have hkR := mul_le_mul_of_nonneg_left hrad hk.le
    exact ⟨hkR.trans_lt hkr,Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (hkr.le.trans (by linarith [Real.pi_pos])) hkR, Real.cos_le_one _⟩

#print axioms select_cap_parameters
end
end Circumradius
