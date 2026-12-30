import ASEP1DLabReversePairAdd
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000

theorem labMixture_reversePairGlobal (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (t:NNReal):
    Measure.map (fun a:LabTrajectory=>(a 0,a t)) (labMixtureLaw S ρ hρ hρ1 p hp)=
       Measure.map (fun a:LabTrajectory=>(a t,a 0)) (labMixtureLaw S ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z))) :=by
  let B:=ambientTaylorRate S p L
  have hB:0<B:=ambientTaylorRate_pos S p hpos L hL
  obtain ⟨n,hn⟩:=(rankMeshWidth_small 0 t (zero_le t) (1/(2*B)) (by positivity)).exists
  let d:=rankMeshWidth 0 t n
  let τ:=rankMeshTime 0 d
  have he:τ (n+1)=t:=rankMeshTime_end 0 t (zero_le t) n
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  have hsmall:B*(d:ℝ)≤1/2:=by
    have H:(d:ℝ)*(2*B)<1:=(lt_div_iff₀ (by positivity:0<2*B)).mp hn
    linarith
  let μ:=labMixtureLaw S ρ hρ hρ1 p hp
  let ν:=labMixtureLaw S ρ hρ hρ1 (reversedLineRate p) (fun z=>hp (-z))
  have hd:Measure.map (fun a:LabTrajectory=>(a 0,a d)) μ=Measure.map (fun a:LabTrajectory=>(a d,a 0)) ν:=
    labMixture_shortPairLaw S hS hSym ρ hρ hρ1 p hp hpos L hL hZ d hsmall
  have H(k:ℕ):Measure.map (fun a:LabTrajectory=>(a 0,a (τ k))) μ=Measure.map (fun a:LabTrajectory=>(a (τ k),a 0)) ν:=by
    induction k with
    | zero=>
      rw [h0]
      exact labMixture_shortPairLaw S hS hSym ρ hρ hρ1 p hp hpos L hL hZ 0 (by norm_num)
    | succ k ih=>
      have hs:τ (k+1)=τ k+d:=by unfold τ;rw [rankMeshTime_succ]
      rw [hs]
      exact labMixture_reversePairAdd S hS hSym ρ hρ hρ1 p hp hpos L hL hZ (τ k) d ih hd
  rw [←he]
  exact H (n+1)

#print axioms labMixture_reversePairGlobal
end
end ASEP1D
