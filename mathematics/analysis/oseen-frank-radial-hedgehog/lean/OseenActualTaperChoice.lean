import OseenActualTimeRecovery
open Real Set Filter MeasureTheory intervalIntegral
noncomputable section
namespace OseenRecovery

theorem equatorialCoreChoice (J M : ℝ) (hJ:J<0) (hM:0≤M) :
    ∃ l0 l r r0 : ℝ,
      0<l0 ∧ l0<l ∧ l<r ∧ r<r0 ∧ r0<Real.pi ∧ 0<coreWeight l r ∧
      (∀ θ∈Icc l0 r0, |Real.cos θ/Real.sin θ|≤1) ∧
      (∀ θ∈Icc l r, 8*(Real.cos θ/Real.sin θ)^2≤ -J/8) ∧
      (M+9)*((l-l0)+(r0-r))≤(-J)*coreWeight l r/8 := by
  let θ0 := Real.pi/2
  have hc : ContinuousAt (fun θ => Real.cos θ/Real.sin θ) θ0 :=
    Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt (by simp [θ0,Real.sin_pi_div_two])
  have hc0 : Real.cos θ0/Real.sin θ0 = 0 := by simp [θ0,Real.sin_pi_div_two,Real.cos_pi_div_two]
  have hm : ContinuousAt (fun θ => 8*(Real.cos θ/Real.sin θ)^2) θ0 :=
    continuousAt_const.mul (hc.pow 2)
  obtain ⟨δ1,hδ1,h1⟩ := Metric.continuousAt_iff.mp hc 1 (by norm_num)
  obtain ⟨δ2,hδ2,h2⟩ := Metric.continuousAt_iff.mp hm (-J/8) (by linarith)
  let w := min (Real.pi/4) (min δ1 δ2)/4
  have hw : 0<w := by dsimp [w]; positivity
  have hwπ : w≤Real.pi/16 := by dsimp [w]; linarith only [min_le_left (Real.pi/4) (min δ1 δ2)]
  have hw1 : w≤δ1/4 := by
    dsimp [w]
    linarith only [min_le_right (Real.pi/4) (min δ1 δ2),min_le_left δ1 δ2]
  have hw2 : w≤δ2/4 := by
    dsimp [w]
    linarith only [min_le_right (Real.pi/4) (min δ1 δ2),min_le_right δ1 δ2]
  let l := θ0-w
  let r := θ0+w
  have hlr : l<r := by dsimp [l,r]; linarith
  have hpl : 0<l := by dsimp [l,θ0]; linarith only [hwπ,Real.pi_pos]
  have hpr : r<Real.pi := by dsimp [r,θ0]; linarith only [hwπ,Real.pi_pos]
  have hW : 0<coreWeight l r := by
    unfold coreWeight
    apply intervalIntegral.integral_pos hlr Real.continuous_sin.continuousOn
    · intro x hx; exact (Real.sin_pos_of_pos_of_lt_pi (hpl.trans hx.1) (hx.2.trans_lt hpr)).le
    · refine ⟨θ0,⟨?_,?_⟩,?_⟩
      · dsimp [l]; linarith only [hw]
      · dsimp [r]; linarith only [hw]
      · simp [θ0,Real.sin_pi_div_two]
  let τ := min w ((-J)*coreWeight l r/(16*(M+9)))/2
  have hMp : 0<M+9 := by linarith
  have hJp : 0 < -J := neg_pos.mpr hJ
  have hτ : 0<τ := by
    dsimp [τ]
    apply div_pos (lt_min hw (div_pos (mul_pos hJp hW) (mul_pos (by norm_num) hMp))) (by norm_num)
  have hτw : τ≤w/2 := by dsimp [τ]; linarith only [min_le_left w ((-J)*coreWeight l r/(16*(M+9)))]
  have hτJ : τ ≤ (-J)*coreWeight l r/(32*(M+9)) := by
    dsimp [τ]
    have h := min_le_right w ((-J)*coreWeight l r/(16*(M+9)))
    linarith only [h,show (-J)*coreWeight l r/(16*(M+9))/2 = (-J)*coreWeight l r/(32*(M+9)) by field_simp [hMp.ne']; ring]
  let l0 := l-τ
  let r0 := r+τ
  refine ⟨l0,l,r,r0,?_,?_,hlr,?_,?_,hW,?_,?_,?_⟩
  · dsimp [l0,l,θ0]; linarith only [hτw,hwπ,Real.pi_pos]
  · dsimp [l0]; linarith
  · dsimp [r0]; linarith
  · dsimp [r0,r,θ0]; linarith only [hτw,hwπ,Real.pi_pos]
  · intro θ hθ
    have hd : dist θ θ0<δ1 := by
      rw [Real.dist_eq,abs_lt]
      dsimp [l0,r0,l,r] at hθ
      exact ⟨by linarith only [hθ.1,hτw,hw1,hδ1],by linarith only [hθ.2,hτw,hw1,hδ1]⟩
    have hh := h1 hd
    rw [Real.dist_eq,hc0,sub_zero] at hh
    exact hh.le
  · intro θ hθ
    have hd : dist θ θ0<δ2 := by
      rw [Real.dist_eq,abs_lt]
      dsimp [l,r] at hθ
      exact ⟨by linarith only [hθ.1,hw2,hδ2],by linarith only [hθ.2,hw2,hδ2]⟩
    have hh := h2 hd
    rw [Real.dist_eq,hc0] at hh
    simp at hh
    exact hh.le
  · have hden : 0<32*(M+9) := by linarith
    have hm := (le_div_iff₀ hden).mp hτJ
    dsimp [l0,r0]
    nlinarith only [hm,show 0≤(-J)*coreWeight l r from mul_nonneg (by linarith) hW.le]

def taper (l0 l r r0 θ : ℝ) : ℝ :=
  if θ≤l0 then 0 else if θ<l then (θ-l0)/(l-l0) else
    if θ≤r then 1 else if θ<r0 then (r0-θ)/(r0-r) else 0

def taperSlope (l0 l r r0 θ : ℝ) : ℝ :=
  if l0<θ ∧ θ<l then 1/(l-l0) else if r<θ ∧ θ<r0 then -1/(r0-r) else 0

theorem taperBounds (l0 l r r0 : ℝ) (h1:l0<l) (h2:l<r) (h3:r<r0) (θ : ℝ) :
    0≤taper l0 l r r0 θ ∧ taper l0 l r r0 θ≤1 := by
  unfold taper
  split
  · norm_num
  · rename_i h0
    split
    · rename_i hl
      have hp : 0<l-l0 := sub_pos.mpr h1
      exact ⟨div_nonneg (by linarith) hp.le,(div_le_iff₀ hp).2 (by linarith)⟩
    · split
      · norm_num
      · rename_i hr
        split
        · rename_i hθ
          have hp : 0<r0-r := sub_pos.mpr h3
          exact ⟨div_nonneg (by linarith) hp.le,(div_le_iff₀ hp).2 (by linarith)⟩
        · norm_num

theorem taperCore (l0 l r r0 : ℝ) (h1:l0<l) (θ : ℝ) (hθ:θ∈Icc l r) :
    taper l0 l r r0 θ=1 := by
  simp [taper,not_le.mpr (h1.trans_le hθ.1),not_lt.mpr hθ.1,hθ.2]

theorem taperSlopeBound (l0 l r r0 θ : ℝ) :
    |taperSlope l0 l r r0 θ| ≤ |1/(l-l0)|+|1/(r0-r)| := by
  unfold taperSlope
  split
  · linarith only [abs_nonneg (1/(r0-r))]
  · split
    · rw [neg_div,abs_neg]; linarith only [abs_nonneg (1/(l-l0))]
    · simp; positivity

#print axioms equatorialCoreChoice
#print axioms taperBounds
#print axioms taperCore
#print axioms taperSlopeBound
end OseenRecovery
