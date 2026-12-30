import ASEP1DAmbientShortStationary
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualAmbientOrderEnv_stationary (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (t:NNReal):
    Measure.map (actualAmbientOrderEnvAdapted S t) (pathLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1:=by
  let L:ℤ:=(∑z∈S,|z|)+1
  have hL:1≤L:=by unfold L;have H:0≤∑z∈S,|z|:=Finset.sum_nonneg fun z hz=>abs_nonneg _;omega
  have hZ:∀z∈S,|z|≤L:=by
    intro z hz
    unfold L
    have H:|z|≤∑z∈S,|z|:=Finset.single_le_sum (f:=fun z:ℤ=>|z|) (fun z hz=>abs_nonneg _) hz
    exact H.trans (le_add_of_nonneg_right (by norm_num))
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  obtain ⟨n,hn⟩:=(rankMeshWidth_small 0 t (zero_le _) (1/(2*B)) (by positivity)).exists
  let d:=rankMeshWidth 0 t n
  let τ:=rankMeshTime 0 d
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end 0 t (zero_le _) n
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  have hsmall:B*(d:ℝ)≤1/2:=by
    have H:2*B*(d:ℝ)<1:=by
      have H: (d:ℝ)*(2*B)<1:=(lt_div_iff₀ (by positivity:0<2*B)).mp hn
      linarith
    linarith
  have H(k:ℕ):Measure.map (actualAmbientOrderEnvAdapted S (τ k)) (pathLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1:=by
    induction k with
    | zero=>rw [h0];exact actualAmbientOrderEnvAdapted_initialLaw S hS ρ hρ hρ1 p hp
    | succ k ih=>
      apply ambientShortStationaryLaw S hS ρ hρ hρ1 p hp hpos L hL hZ (τ k) (τ (k+1)) (hτ (Nat.le_succ k)) ih
      have H:(τ (k+1):ℝ)-(τ k:ℝ)=d:=by unfold τ;rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left]
      rw [H];exact hsmall
  rw [←he];exact H (n+1)
theorem actualAmbientGap_stationary (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (t:NNReal):
    Measure.map (actualAmbientGapAdapted S t) (pathLaw S ρ hρ hρ1 p hp)=gapIntegerMeasure ρ hρ hρ1:=by
  change Measure.map (gapSequence ∘ actualAmbientOrderEnvAdapted S t) (pathLaw S ρ hρ hρ1 p hp)=_
  have hm:Measurable (actualAmbientOrderEnvAdapted S t):=(actualAmbientOrderEnvAdapted_measurable S t).mono (asepFiniteRangeMarkedNaturalPastLE _ t) le_rfl
  rw [←Measure.map_map gapSequence_measurable hm,actualAmbientOrderEnv_stationary S hS ρ hρ hρ1 p hp hpos t,gapSequence_product]
#print axioms actualAmbientOrderEnv_stationary
#print axioms actualAmbientGap_stationary
end
end ASEP1D
