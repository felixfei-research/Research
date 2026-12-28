import OseenActualPointwiseEnergy
open Real Set
noncomputable section
namespace OseenRecovery

theorem boundedAllPhase (K:ℝ) (hK:2*Real.pi≤K) :
    ∃ M≥0,∀ (p:Params) (ε:ℝ), |ε|≤1/2→|p.h|≤1→|p.b|≤5/8→|p.hp|≤K→|p.a|≤K→|p.ap|≤K→
      |p.bp|≤K→|p.cotθ|≤K→|excess p ε|≤M := by
  have hc : ContinuousOn (fun x=>|vecExcess x|) (box K) := (vecExcess_continuousOn K).abs
  obtain ⟨M,hM⟩ := (boxCompact K).bddAbove_image hc
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro p ε he hh hb hhp ha hd hbp hcot
  obtain ⟨n,hlo,hhi⟩:=phaseRepresentative p
  let q:=shiftPhase p n
  have hqξ:|q.ξ|≤K := by rw [abs_of_nonneg hlo]; exact hhi.le.trans hK
  have hbox := toVec_mem_box q ε K he hh hb hhp ha hd hbp hqξ hcot
  have hm : |vecExcess (toVec q ε)|≤M := hM ⟨_,hbox,rfl⟩
  have heq : vecExcess (toVec q ε)=excess p ε := by
    unfold vecExcess
    rw [from_toVec]
    exact (shiftedExcess p ε n).1
  rw [heq] at hm
  exact hm.trans (le_max_right _ _)

theorem excess_outside_taper (p : Params) (ε:ℝ) (hh:p.h=0) : excess p ε=0 := by
  simp [excess,splay,bendR,bendθ,bendφ,At,Ct,BAθ,BCθ,Rt,BRθ,Bθ,Bαθ,B,Bt,R,A,C,
    radialAmp,radialComp,azimuthComp,α,αt,D,Dt,hh] <;> norm_num

theorem taperOutside (l0 l r r0 θ:ℝ) (h1:l0<l) (h2:l<r) (h3:r<r0) (h:θ≤l0 ∨ r0≤θ) :
    taper l0 l r r0 θ=0 := by
  rcases h with h|h
  · simp [taper,h]
  · simp [taper,not_le.mpr ((h1.trans (h2.trans h3)).trans_le h),
      not_lt.mpr ((h2.trans h3).le.trans h),not_le.mpr (h3.trans_le h),not_lt.mpr h]

theorem boundedActualDensity (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi)
    (hN:2≤N) :
    ∃ M≥0,∀ t>0,∀ θ,|angularDensity (taper l0 l r r0) (taperSlope l0 l r r0)
      (scheduleA T t) (scheduleD T t) (scheduleB T γ t) (scheduleBp T γ t) N (Real.pi/2) θ|≤M := by
  have hsin : ∀ θ∈Icc l0 r0, Real.sin θ≠0 := fun θ hx=>(Real.sin_pos_of_pos_of_lt_pi (hp0.trans_le hx.1) (hx.2.trans_lt hp1)).ne'
  have hc : ContinuousOn (fun θ=>|Real.cos θ/Real.sin θ|) (Icc l0 r0) :=
    (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hsin).abs
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc
  let K := max (2*Real.pi) (max (scheduleBound γ) (max M (|1/(l-l0)|+|1/(r0-r)|)))
  have hKπ : 2*Real.pi≤K := le_max_left _ _
  have hKs : scheduleBound γ≤K := (le_max_left _ _).trans (le_max_right _ _)
  have hKM : M≤K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKp : |1/(l-l0)|+|1/(r0-r)|≤K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨U,hU,hu⟩ := boundedAllPhase K hKπ
  refine ⟨U,hU,?_⟩
  intro t ht θ
  by_cases hθ:θ∈Icc l0 r0
  · obtain ⟨ha,hd,hb,hbp,hb1⟩ := schedule_uniform T γ hT.le hγ t ht
    obtain ⟨hh0,hh1⟩ := taperBounds l0 l r r0 h1 h2 h3 θ
    have hh : |taper l0 l r r0 θ|≤1 := by rwa [abs_of_nonneg hh0]
    have hhp := (taperSlopeBound l0 l r r0 θ).trans hKp
    have hcot : |Real.cos θ/Real.sin θ|≤K := (hM ⟨θ,hθ,rfl⟩).trans hKM
    have hN0:0<N := by linarith
    have he:|N⁻¹|≤1/2 := by rw [abs_of_pos (inv_pos.mpr hN0)]; simpa [one_div] using (inv_le_inv₀ hN0 (by norm_num : 0<(2:ℝ))).2 hN
    have h := hu (physicalParams T γ l0 l r r0 N t θ) N⁻¹ he hh hb1 hhp (ha.trans hKs) (hd.trans hKs) (hbp.trans hKs) hcot
    unfold angularDensity
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one θ) h (abs_nonneg _) (by norm_num)).trans_eq (one_mul U)
  · have hθ' : θ≤l0 ∨ r0≤θ := by
      by_contra h
      push_neg at h
      exact hθ ⟨h.1.le,h.2.le⟩
    have hz := taperOutside l0 l r r0 θ h1 h2 h3 hθ'
    unfold angularDensity
    rw [excess_outside_taper _ _ hz,mul_zero,abs_zero]
    exact hU

#print axioms boundedActualDensity
end OseenRecovery
