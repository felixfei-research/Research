import ASEPActualPalmWeakClusterEnergyEquality
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmCanonicalCutoffProfile (x:ℝ):ℝ:=max 0 (1-|x|)

theorem actualPalmCanonicalCutoffProfileLip(x y:ℝ):
    |actualPalmCanonicalCutoffProfile x-actualPalmCanonicalCutoffProfile y|≤1*|x-y|:=by
  have H:=abs_abs_sub_abs_le_abs_sub x y
  rw [abs_le] at H ⊢
  unfold actualPalmCanonicalCutoffProfile
  rcases le_total 0 (1-|x|) with hx|hx <;> rcases le_total 0 (1-|y|) with hy|hy
  · rw [max_eq_right hx,max_eq_right hy];constructor <;> linarith [abs_nonneg (x-y)]
  · rw [max_eq_right hx,max_eq_left hy];constructor <;> linarith [abs_nonneg (x-y)]
  · rw [max_eq_left hx,max_eq_right hy];constructor <;> linarith [abs_nonneg (x-y)]
  · rw [max_eq_left hx,max_eq_left hy];constructor <;> linarith [abs_nonneg (x-y)]

theorem actualPalmCanonicalReferenceT (p:Fin 4→ℝ):
    ∃T:ℝ,1≤T∧∀k:ℕ,actualPalmReferenceUpperConstant p*((k+2:ℕ):ℝ≥0∞)≤ENNReal.ofReal (T*((k:ℝ)+2)/4):=by
  let C:=actualPalmReferenceUpperConstant p
  let T:=4*C.toReal+1
  have hC:C≠⊤:=actualPalmReferenceUpperConstantFinite p
  refine ⟨T,by unfold T;linarith [ENNReal.toReal_nonneg (a:=C)],fun k=>?_⟩
  change C*((k+2:ℕ):ℝ≥0∞)≤_
  rw [←ENNReal.ofReal_toReal hC,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  unfold T
  nlinarith [ENNReal.toReal_nonneg (a:=C),show 0≤(k:ℝ) by positivity]

theorem actualPalmCanonicalWeakClusterEnergyEquality (ρ:ℝ)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (lam:ℕ→ℝ) (hlam:∀i,0<lam i) (hl:Tendsto lam atTop (𝓝 0))
    (u:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos)
    (hu:∀v:ActualPalmArrowL2,Tendsto (fun i=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam i) (hlam i) source)
        (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam i) (hlam i) source).1)) atTop (𝓝 (inner ℂ v u.1)))
    (v:ActualPalmArrowL2)
    (hv:∀g:GlobalCloudL2×GlobalCloudL2,∀hg:g∈(actualPalmCylinderGraph ρ p).topologicalClosure,
      inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos g hg)=inner ℂ source g.1):
    (inner ℂ v u.1).re=‖u.1‖^2/2:=by
  obtain ⟨T,hT,hTC⟩:=actualPalmCanonicalReferenceT p
  let χ:=actualPalmCanonicalCutoffProfile
  have hχ:Continuous χ:=by unfold χ actualPalmCanonicalCutoffProfile;exact continuous_const.max (continuous_const.sub continuous_abs)
  have hz:χ 0=1:=by norm_num [χ,actualPalmCanonicalCutoffProfile]
  have hb:∀x,0≤χ x∧χ x≤1:=by intro x;unfold χ actualPalmCanonicalCutoffProfile;exact ⟨le_max_left _ _,max_le (by norm_num) (by linarith [abs_nonneg x])⟩
  have hs:∀t≥1,χ t=0:=by intro t ht;unfold χ actualPalmCanonicalCutoffProfile;rw [abs_of_nonneg (by linarith),max_eq_left (by linarith)]
  let r:=actualVacancyCutoffDelta 1 1
  exact actualPalmWeakClusterEnergyEquality T 4 (1/2) ρ 1 1 1 B hT (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB hρ hρ1 p hp hpos hx hy hTC χ χ hχ.continuousAt hχ.continuousAt hχ.measurable hχ.measurable hz hz hb hb 1 1 (by norm_num) (by norm_num) actualPalmCanonicalCutoffProfileLip actualPalmCanonicalCutoffProfileLip 1 (by norm_num) hs r (fun n=>(actualVacancyCutoffDelta_pos 1 1 n).le) ⟨0,fun n _=>by simp [r]⟩ (fun n=>by simp [r]) source hDual lam hlam hl u hu v hv

theorem actualPalmCanonicalWeakClusterStrong (ρ:ℝ)
    (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (B:ℝ) (hB:0≤B) (source:GlobalCloudL2)
    (hDual:∀g:GlobalCloudL2×GlobalCloudL2,g∈(actualPalmCylinderGraph ρ p).topologicalClosure→
      ‖inner ℂ g.1 source‖≤B*Real.sqrt (actualPalmGraphEnergy g))
    (lam:ℕ→ℝ) (hlam:∀i,0<lam i) (hl:Tendsto lam atTop (𝓝 0))
    (u:actualPalmTrueEnergyHilbertSubmodule ρ hρ hρ1 p hp hpos)
    (hu:∀v:ActualPalmArrowL2,Tendsto (fun i=>inner ℂ v (actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos
        (actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam i) (hlam i) source)
        (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam i) (hlam i) source).1)) atTop (𝓝 (inner ℂ v u.1))):
    let f:=fun n=>actualPalmPhysicalResolventPair ρ hρ hρ1 p hp hpos (lam n) (hlam n) source
    let G:=fun n=>actualPalmArrowGradientGraph ρ hρ hρ1 p hp hpos (f n)
      (actualPalmPhysicalResolventPairSpec ρ hρ hρ1 p hp hpos (lam n) (hlam n) source).1
    Tendsto (fun n=>lam n*‖(f n).1‖^2) atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 u.1):=by
  apply actualPalmFullResolventWeakEnergyCriterion ρ hρ hρ1 p hp hpos lam hlam B hB source hDual u.1 hu
  intro v hv h
  exact (actualPalmCanonicalWeakClusterEnergyEquality ρ hρ hρ1 p hp hpos hx hy B hB source hDual lam hlam hl u hu v h).le
#print axioms actualPalmCanonicalCutoffProfileLip
#print axioms actualPalmCanonicalReferenceT
#print axioms actualPalmCanonicalWeakClusterEnergyEquality
#print axioms actualPalmCanonicalWeakClusterStrong
end
end ASEPTwoPin
