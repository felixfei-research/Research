import ASEPActualPalmTaggedCorrectorGridGraph
import ASEPActualPalmResidualProjectedMaximal
import ASEPActualPalmCloudRealObservableProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmTaggedResidualGridErrorNegligible (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (hx:0<p 0+p 1) (hy:0<p 2+p 3) (k:Fin 2)
    (hv:∃i,actualPalmTaggedVelocity p i≠0) (ε:ℝ) (hε:0<ε):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let b:=actualPalmTaggedResidualLimit ρ hρ hρ1 p hp hpos k hv
    let B:=fun n=>actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos (actualPalmCorrectorGridMass n) k
    Tendsto (fun n:ℕ=>μ {a|∃t:NNReal,t≤(((n+1)^10:ℕ):NNReal)∧ε*actualPalmCorrectorGridScale n <
      |actualPalmCloudEnvAdditive ρ hρ hρ1 (B n-b) t a|}) atTop (𝓝 0):=by
  intro μ b B
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  by_cases htop:ζ=⊤
  · exact Eventually.of_forall fun _=>htop ▸ le_top
  have hζr:0<ζ.toReal:=ENNReal.toReal_pos hζ.ne' htop
  let C:=Real.sqrt (ζ.toReal*ε^2/128)
  have hC:0<C:=Real.sqrt_pos.mpr (by positivity)
  have H:∀ᶠn:ℕ in atTop,∀T:NNReal,∀e:ℝ,0<e→
    μ {a|∃t:NNReal,t≤T∧e < |actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmRealLp (B n-b)) t a|}
      ≤ENNReal.ofReal (128*(T:ℝ)*C^2/e^2):=
    (actualPalmTaggedResidualProjectedErrorMaximal ρ hρ hρ1 p hp hpos hx hy k hv C hC).filter_mono actualPalmCorrectorGridMassLimit
  filter_upwards [H] with n hn
  let S:=actualPalmCorrectorGridScale n
  let T:NNReal:=((n+1)^10:ℕ)
  have hS:0<S:=by unfold S actualPalmCorrectorGridScale;positivity
  have hTS:(T:ℝ)=S^2:=by unfold T S actualPalmCorrectorGridScale;push_cast;rw [←pow_mul]
  have he:=hn T (ε*S) (mul_pos hε hS)
  simp_rw [actualPalmCloudEnvAdditiveRealProjection] at he
  apply he.trans
  rw [←ENNReal.ofReal_toReal htop]
  apply ENNReal.ofReal_le_ofReal
  rw [hTS,show C^2=ζ.toReal*ε^2/128 from Real.sq_sqrt (by positivity)]
  field_simp <;> norm_num

#print axioms actualPalmTaggedResidualGridErrorNegligible
end
end ASEPTwoPin
