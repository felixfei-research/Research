import ASEP1DLabMovingFieldCompensated
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem labFieldCount_tail (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (T:NNReal) (R:ℝ) (hR:0<R):
    (pathLaw S ρ hρ hρ1 p hp) {a|R<labFieldCount S D a T}≤ENNReal.ofReal (labFieldRateBound S D p 1*(T:ℝ)/R):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let N:=fun a=>labFieldCount S D a T
  have hN:Integrable N μ:=labFieldCount_integrable S D hS ρ hρ hρ1 p hp hpos T
  have hNN:0≤ᶠ[ae μ] N:=by
    filter_upwards [labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp] with a hf
    change 0≤labFieldCount S D a T
    rw [labFieldCount_eqCard S D a T (hf D T)]
    positivity
  have H:=(mul_meas_ge_le_integral_of_nonneg hNN hN R).trans (labFieldCount_mean_bound S D hS ρ hρ hρ1 p hp hpos T)
  have H':μ.real {a|R≤N a}≤labFieldRateBound S D p 1*(T:ℝ)/R:=(le_div_iff₀ hR).mpr (by simpa only [mul_comm] using H)
  have hsub:{a|R<N a}⊆{a|R≤N a}:=by
    intro a h
    change R<N a at h
    change R≤N a
    exact le_of_lt h
  apply (measure_mono hsub).trans
  rw [←ENNReal.ofReal_toReal (measure_lt_top μ _).ne]
  exact ENNReal.ofReal_le_ofReal H'
theorem labMovingFieldMartingale_maximal (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (q:NNReal→ℤ→ℤ→ℝ) (hq:∀s u,u∉D→∀z,q s u z=0) (J:ℝ) (hJ:0≤J) (hB:∀s u z,|q s u z|≤J) (hQ:∀u z,Measurable (fun v:NNReal=>q v u z))
    (K:ℝ) (hK:0≤K) (hLip:∀s t u z,|q s u z-q t u z|≤K*|(s:ℝ)-(t:ℝ)|)
    (A:ℝ) (hA:∀t,labFieldSquareRateBound S D p (q t)≤A) (T:NNReal) (ε:ℝ) (hε:0<ε):
    (pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |labMovingFieldMartingale S D p q t a|}≤ENNReal.ofReal (4*(T:ℝ)*A/ε^2):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let U:={a|∃t:NNReal,t≤T∧ε < |labMovingFieldMartingale S D p q t a|}
  have hA0:0≤A:=(labFieldSquareRateBound_nonneg S D p hp _).trans (hA 0)
  let B:=labFieldRateBound S D p K
  have hB0:0≤B:=labFieldRateBound_nonneg S D p hp K hK
  have hRate:0≤labFieldRateBound S D p 1:=labFieldRateBound_nonneg S D p hp 1 (by norm_num)
  have HH(R:ℝ)(hR:0<R):μ U≤ENNReal.ofReal (4*(T:ℝ)*A/ε^2+labFieldRateBound S D p 1*(T:ℝ)/R):=by
    have hW:0<K*R+B*(T:ℝ)+1:=by positivity
    obtain ⟨n,hn⟩:=(rankMeshWidth_small 0 T (zero_le _) (ε/(2*(K*R+B*(T:ℝ)+1))) (div_pos hε (by positivity))).exists
    let d:=rankMeshWidth 0 T n
    have hd:(d:ℝ)*(K*R+B*(T:ℝ))≤ε/2:=by
      have H:((d:ℝ)*(2*(K*R+B*(T:ℝ)+1)))<ε:=(lt_div_iff₀ (by positivity)).mp hn
      nlinarith [NNReal.coe_nonneg d]
    let U₁:={a|∃t:NNReal,t≤T∧ε/2 < |labMovingFieldMesh S D p q T n t a|}
    let U₂:={a|R<labFieldCount S D a T}
    have hInc:∀ᵐa∂μ,a∈U→a∈U₁∪U₂:=by
      filter_upwards [labMovingFieldMartingale_meshErrorAE S D hS ρ hρ hρ1 p hp q hq J hJ hB hQ K hK hLip T] with a ha h
      by_cases hN:R<labFieldCount S D a T
      · exact Or.inr hN
      · left
        obtain ⟨t,ht,hu⟩:=h
        refine ⟨t,ht,?_⟩
        have hErr:|labMovingFieldMartingale S D p q t a-labMovingFieldMesh S D p q T n t a|≤ε/2:=by
          apply (ha n t ht).trans
          exact (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (le_of_not_gt hN) hK) _) (NNReal.coe_nonneg d)).trans hd
        have H:=abs_add_le (labMovingFieldMartingale S D p q t a-labMovingFieldMesh S D p q T n t a) (labMovingFieldMesh S D p q T n t a)
        rw [sub_add_cancel] at H
        linarith
    apply (measure_mono_ae hInc).trans
    apply (measure_union_le U₁ U₂).trans
    have h1:=labMovingFieldMesh_maximal S D hS ρ hρ hρ1 p hp hpos q hq J hJ hB A hA T n (ε/2) (by positivity)
    have h2:=labFieldCount_tail S D hS ρ hρ hρ1 p hp hpos T R hR
    have h1':μ U₁≤ENNReal.ofReal (4*(T:ℝ)*A/ε^2):=by
      apply h1.trans
      apply ENNReal.ofReal_le_ofReal
      ring_nf
      exact le_rfl
    exact (add_le_add h1' h2).trans_eq ((ENNReal.ofReal_add (by positivity) (by positivity)).symm)
  have hLim:Tendsto (fun R:ℝ=>ENNReal.ofReal (4*(T:ℝ)*A/ε^2+labFieldRateBound S D p 1*(T:ℝ)/R)) atTop (𝓝 (ENNReal.ofReal (4*(T:ℝ)*A/ε^2))):=by
    have h:Tendsto (fun R:ℝ=>labFieldRateBound S D p 1*(T:ℝ)/R) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
    have hR:Tendsto (fun R:ℝ=>4*(T:ℝ)*A/ε^2+labFieldRateBound S D p 1*(T:ℝ)/R) atTop (𝓝 (4*(T:ℝ)*A/ε^2)):=by
      simpa only [add_zero] using (tendsto_const_nhds (x:=4*(T:ℝ)*A/ε^2)).add h
    exact (ENNReal.continuous_ofReal.tendsto _).comp hR
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hLim (by filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR;exact HH R hR)
#print axioms labFieldCount_tail
#print axioms labMovingFieldMartingale_maximal
end
end ASEP1D
