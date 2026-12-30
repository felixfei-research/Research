import ASEP1DHeightSpatialGeneralScale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem heightSpatialGeneralScale_limit (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (K:ℤ) (hK:1≤K) (hZ:∀z∈S,|z|≤K) (B:ℕ)
    (dExp aExp:ℕ) (hExp:aExp≤dExp) (hExp2:dExp+1≤2*aExp) (D ε:ℝ) (hD:1≤D) (he:0<ε) (he1:ε≤1):
    Tendsto (fun n:ℕ=>(pathLaw S ρ hρ hρ1 p hp)
      {ω|∃x y:ℤ,|x|≤heightScaleRadius n B∧|y|≤heightScaleRadius n B∧|(y:ℝ)-x|≤D*(n:ℝ)^dExp∧∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^aExp≤|actualCenteredHeight S ρ p ω y t-actualCenteredHeight S ρ p ω x t|}) atTop (𝓝 0):=by
  let F:=fun n:ℕ=>(pathLaw S ρ hρ hρ1 p hp)
      {ω|∃x y:ℤ,|x|≤heightScaleRadius n B∧|y|≤heightScaleRadius n B∧|(y:ℝ)-x|≤D*(n:ℝ)^dExp∧∃t:NNReal,t≤heightScaleHorizon n∧ε*(n:ℝ)^aExp≤|actualCenteredHeight S ρ p ω y t-actualCenteredHeight S ρ p ω x t|}
  let C:=2*(4*(B:ℝ)+5)^2*(1+2*(∑i:{z:ASEPTwoPin.Site//z∈embeddedSupport S},p i.val.1)*(4*(B:ℝ)+2*(K:ℝ)+5))
  let G:=fun n:ℕ=>ENNReal.ofReal (C*(n:ℝ)^96*Real.exp (-((ε/D)^2/200)*(n:ℝ)))
  have hD0:0<D:=by linarith
  have hG:Tendsto G atTop (𝓝 0):=by simpa [G] using ENNReal.tendsto_ofReal (heightScaleBound_tendsto 0 C (ε/D) (div_pos he hD0))
  have hρ0:ENNReal.ofReal ρ≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr hρ)
  have hρtop:ENNReal.ofReal ρ≠⊤:=ENNReal.ofReal_ne_top
  have hlim:Tendsto (fun n:ℕ=>ENNReal.ofReal ρ*F n) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    · exact Filter.Eventually.of_forall fun _=>bot_le
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
      have hn0:(0:ℝ)<n:=by linarith
      let d:=D*(n:ℝ)^dExp
      let a:=ε*(n:ℝ)^aExp
      let l:=a/(2*d)
      have hd:0<d:=by unfold d;positivity
      have ha:0<a:=by unfold a;positivity
      have hl:0<l:=by unfold l;positivity
      have hl1:l≤1:=by
        unfold l
        apply (div_le_iff₀ (show 0<2*d by positivity)).mpr
        rw [one_mul]
        have H:=pow_le_pow_right₀ hn1 hExp
        unfold a d
        calc
          ε*(n:ℝ)^aExp ≤ 1*(n:ℝ)^aExp:=mul_le_mul_of_nonneg_right he1 (by positivity)
          _ ≤ 1*(n:ℝ)^dExp:=mul_le_mul_of_nonneg_left H (by norm_num)
          _ ≤ 2*D*(n:ℝ)^dExp:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*D by linarith) (by positivity)
          _ = 2*(D*(n:ℝ)^dExp):=by ring
      have hR:0≤heightScaleRadius n B:=by unfold heightScaleRadius;positivity
      have H:=actualHeightSpatial_boxAllTimeTail S hS hSym ρ hρ hρ1 p hp hpos (heightScaleRadius n B) K hR (by omega) hZ (heightScaleHorizon n) d l a hl hl1
      apply H.trans
      apply ENNReal.ofReal_le_ofReal
      simpa [d,a,l,heightScaleHorizon,C] using heightSpatialGeneralScaleBound S p hp K (by omega) n B hn dExp aExp hExp hExp2 D ε hD he
  have hlim':=ENNReal.Tendsto.const_mul (a:=(ENNReal.ofReal ρ)⁻¹) hlim (Or.inr (by simpa using hρ0))
  simpa [F,←mul_assoc,ENNReal.inv_mul_cancel hρ0 hρtop] using hlim'
#print axioms heightSpatialGeneralScale_limit
end
end ASEP1D
