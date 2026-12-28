import OseenActualGradientDensity
open Real Set
noncomputable section
namespace OseenRecovery

def genericGradient (p:Params) (ε N:ℝ) :ℝ :=
    (At p ε)^2+(Bt p ε)^2+(Ct p ε)^2+
    (((-B p ε*Bθ p ε/R p ε)*Real.cos (α p)-R p ε*Real.sin (α p)*αθRaw p N)-B p ε)^2+(Bθ p ε+A p ε)^2+(((-B p ε*Bθ p ε/R p ε)*Real.sin (α p)+R p ε*Real.cos (α p)*αθRaw p N))^2+
    (C p ε)^2+(C p ε*p.cotθ)^2+(A p ε+B p ε*p.cotθ)^2

def vecGradient (N:ℝ) (x:ParamVec) := genericGradient (fromVec x) (x 0) N

theorem vecGradient_continuousOn (K N : ℝ) : ContinuousOn (vecGradient N) (box K) := by
  let s := box K
  have hB : ContinuousOn (fun x : ParamVec => B (fromVec x) (x 0)) s := by
    simp only [B,D,fromVec]; fun_prop
  have hBt : ContinuousOn (fun x : ParamVec => Bt (fromVec x) (x 0)) s := by
    simp only [Bt,Dt,fromVec]; fun_prop
  have hBθ : ContinuousOn (fun x : ParamVec => Bθ (fromVec x) (x 0)) s := by
    simp only [Bθ,fromVec]; fun_prop
  have hBαθ : ContinuousOn (fun x : ParamVec => Bαθ (fromVec x) (x 0)) s := by
    simp only [Bαθ,D,fromVec]; fun_prop
  have hα : ContinuousOn (fun x : ParamVec => α (fromVec x)) s := by
    simp only [α,fromVec]; fun_prop
  have hαt : ContinuousOn (fun x : ParamVec => αt (fromVec x)) s := by
    simp only [αt,fromVec]; fun_prop
  have hcα := Real.continuous_cos.comp_continuousOn hα
  have hsα := Real.continuous_sin.comp_continuousOn hα
  have hR : ContinuousOn (fun x : ParamVec => R (fromVec x) (x 0)) s := by
    exact (continuousOn_const.sub (hB.pow 2)).sqrt
  have hA : ContinuousOn (fun x : ParamVec => A (fromVec x) (x 0)) s := hR.mul hcα
  have hC : ContinuousOn (fun x : ParamVec => C (fromVec x) (x 0)) s := hR.mul hsα
  have hnz : ∀ x ∈ s, R (fromVec x) (x 0) ≠ 0 := fun x hx => (boxRadialPositive hx).ne'
  have hRt : ContinuousOn (fun x : ParamVec => Rt (fromVec x) (x 0)) s :=
    (hB.neg.mul hBt).div hR hnz
  have hBRθ : ContinuousOn (fun x : ParamVec => BRθ (fromVec x) (x 0)) s :=
    ((hB.pow 2).neg.mul hBθ).div hR hnz
  have hAt : ContinuousOn (fun x : ParamVec => At (fromVec x) (x 0)) s :=
    (hRt.mul hcα).sub ((hR.mul hsα).mul hαt)
  have hCt : ContinuousOn (fun x : ParamVec => Ct (fromVec x) (x 0)) s :=
    (hRt.mul hsα).add ((hR.mul hcα).mul hαt)
  have hBAθ : ContinuousOn (fun x : ParamVec => BAθ (fromVec x) (x 0)) s :=
    (hBRθ.mul hcα).sub ((hR.mul hsα).mul hBαθ)
  have hBCθ : ContinuousOn (fun x : ParamVec => BCθ (fromVec x) (x 0)) s :=
    (hBRθ.mul hsα).add ((hR.mul hcα).mul hBαθ)
  have hcot : ContinuousOn (fun x : ParamVec => (fromVec x).cotθ) s := (continuous_apply 8).continuousOn
  have hαθ : ContinuousOn (fun x:ParamVec=>αθRaw (fromVec x) N) s := by
    simp only [αθRaw,fromVec]; fun_prop
  have hRθ : ContinuousOn (fun x:ParamVec=> -B (fromVec x) (x 0)*Bθ (fromVec x) (x 0)/R (fromVec x) (x 0)) s :=
    (hB.neg.mul hBθ).div hR hnz
  have hAθ := (hRθ.mul hcα).sub ((hR.mul hsα).mul hαθ)
  have hCθ := (hRθ.mul hsα).add ((hR.mul hcα).mul hαθ)
  unfold vecGradient
  exact ((((((((hAt.pow 2).add (hBt.pow 2)).add (hCt.pow 2)).add ((hAθ.sub hB).pow 2)).add
    ((hBθ.add hA).pow 2)).add (hCθ.pow 2)).add (hC.pow 2)).add ((hC.mul hcot).pow 2)).add ((hA.add (hB.mul hcot)).pow 2)

theorem genericGradientEq (p:Params) (N:ℝ) : genericGradient p N⁻¹ N=gradFactor p N := rfl

theorem shiftedGradient (p:Params) (ε N:ℝ) (n:ℤ) :
    genericGradient (shiftPhase p n) ε N=genericGradient p ε N := by
  have hs2 : Real.sin (2*p.ξ-2*((n:ℝ)*(2*Real.pi)))=Real.sin (2*p.ξ) := by
    convert Real.sin_sub_int_mul_two_pi (2*p.ξ) (2*n) using 2
    push_cast; ring
  have hc2 : Real.cos (2*p.ξ-2*((n:ℝ)*(2*Real.pi)))=Real.cos (2*p.ξ) := by
    convert Real.cos_sub_int_mul_two_pi (2*p.ξ) (2*n) using 2
    push_cast; ring
  simp [genericGradient,At,Ct,Rt,Bθ,B,Bt,R,A,C,αθRaw,radialAmp,radialComp,azimuthComp,α,αt,D,Dt,hs2,hc2,shiftPhase,
    Real.sin_sub_int_mul_two_pi,Real.cos_sub_int_mul_two_pi,mul_sub]

theorem boundedGradientPhase (K N:ℝ) (hK:2*Real.pi≤K) :
    ∃ M≥0,∀ (p:Params) (ε:ℝ), |ε|≤1/2→|p.h|≤1→|p.b|≤5/8→|p.hp|≤K→|p.a|≤K→|p.ap|≤K→
      |p.bp|≤K→|p.cotθ|≤K→|genericGradient p ε N|≤M := by
  have hc : ContinuousOn (fun x=>|vecGradient N x|) (box K) := (vecGradient_continuousOn K N).abs
  obtain ⟨M,hM⟩ := (boxCompact K).bddAbove_image hc
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro p ε he hh hb hhp ha hd hbp hcot
  obtain ⟨n,hlo,hhi⟩:=phaseRepresentative p
  let q:=shiftPhase p n
  have hqξ:|q.ξ|≤K := by rw [abs_of_nonneg hlo]; exact hhi.le.trans hK
  have hbox := toVec_mem_box q ε K he hh hb hhp ha hd hbp hqξ hcot
  have hm : |vecGradient N (toVec q ε)|≤M := hM ⟨_,hbox,rfl⟩
  have heq : vecGradient N (toVec q ε)=genericGradient p ε N := by
    unfold vecGradient
    rw [from_toVec]
    exact shiftedGradient p ε N n
  rw [heq] at hm
  exact hm.trans (le_max_right _ _)


theorem gradientOutside (p:Params) (N:ℝ) (hh:p.h=0) (hhp:p.hp=0) : gradFactor p N=2 := by
  simp [gradFactor,At,Bt,Ct,AθRaw,CθRaw,RθRaw,αθRaw,A,B,C,Bθ,Rt,R,α,αt,D,Dt,radialAmp,radialComp,azimuthComp,hh,hhp] <;> norm_num

theorem boundedActualGradient (T γ l0 l r r0 N:ℝ)
    (hT:32<T) (hγ:0<γ) (hp0:0<l0) (h1:l0<l) (h2:l<r) (h3:r<r0) (hp1:r0<Real.pi)
    (hN:2≤N) :
    ∃ M≥0,∀ t>0,∀ θ,|gradFactor (physicalParams T γ l0 l r r0 N t θ) N|≤M := by
  have hsin : ∀ θ∈Icc l0 r0, Real.sin θ≠0 := fun θ hx=>(Real.sin_pos_of_pos_of_lt_pi (hp0.trans_le hx.1) (hx.2.trans_lt hp1)).ne'
  have hc : ContinuousOn (fun θ=>|Real.cos θ/Real.sin θ|) (Icc l0 r0) :=
    (Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hsin).abs
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc
  let K := max (2*Real.pi) (max (scheduleBound γ) (max M (|1/(l-l0)|+|1/(r0-r)|)))
  have hKπ : 2*Real.pi≤K := le_max_left _ _
  have hKs : scheduleBound γ≤K := (le_max_left _ _).trans (le_max_right _ _)
  have hKM : M≤K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKp : |1/(l-l0)|+|1/(r0-r)|≤K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨U,hU,hu⟩ := boundedGradientPhase K N hKπ
  refine ⟨max 2 U,le_trans (by norm_num) (le_max_left _ _),?_⟩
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
    rw [genericGradientEq] at h
    exact h.trans (le_max_right _ _)
  · have hθ' : θ≤l0 ∨ r0≤θ := by
      by_contra h
      push_neg at h
      exact hθ ⟨h.1.le,h.2.le⟩
    have hz := taperOutside l0 l r r0 θ h1 h2 h3 hθ'
    have hp:taperSlope l0 l r r0 θ=0 := by
      rcases hθ' with h|h
      · simp [taperSlope,not_lt.mpr h,not_lt.mpr (h.trans (h1.trans h2).le)]
      · simp [taperSlope,not_lt.mpr (h2.le.trans (h3.le.trans h)),not_lt.mpr h]
    rw [gradientOutside _ _ hz hp,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    exact le_max_left _ _

#print axioms boundedActualGradient
end OseenRecovery
