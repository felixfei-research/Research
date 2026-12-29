import ASEPFiniteRangeMarkedEnvironmentRegularity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedVanishingRightMismatch (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (x:Site) (q:ℕ→ℚ)
    (hq:∀n,t<(q n:ℝ)∧(q n:ℝ)<t+1/((n:ℝ)+1)):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,¬∃N:ℕ,∀n≥N,asepFiniteRangeMarkedClampedEnv D a (t,x)≠asepFiniteRangeMarkedClampedEnv D a ((q n:ℝ),x):=by
  let C:=32*(∑i∈D,p i)
  have hC:0≤C:=mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>hp i)
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let A:=fun N:ℕ=>{a:ASEPFiniteRangeMarkedRealTimePath D|∀n≥N,asepFiniteRangeMarkedClampedEnv D a (t,x)≠asepFiniteRangeMarkedClampedEnv D a ((q n:ℝ),x)}
  have hA:∀N,μ (A N)=0:=by
    intro N
    have hlim:Tendsto (fun n:ℕ=>ENNReal.ofReal (C*(1/((n:ℝ)+1)))) atTop (𝓝 0):=by
      have h:=(tendsto_const_nhds (x:=C)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
      simpa using hh
    apply le_antisymm _ (zero_le _)
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop N] with n hn
    have H:=asepFiniteRangeMarkedClampedFlipBound D ρ hρ hρ1 p hp x t (q n:ℝ) (hq n).1.le
    rw [asepFiniteRangeMarkedRealTimeFlipIntegral] at H
    calc
      μ (A N)≤μ {a|(asepFiniteRangeMarkedPathState D a t.toNNReal).1 x≠(asepFiniteRangeMarkedPathState D a (q n:ℝ).toNNReal).1 x}:=measure_mono (fun a ha=>ha n hn)
      _≤ENNReal.ofReal (C*((q n:ℝ)-t)):=H
      _≤ENNReal.ofReal (C*(1/((n:ℝ)+1))):=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [(hq n).2]) hC)
  rw [ae_iff]
  have he:{a:ASEPFiniteRangeMarkedRealTimePath D|¬¬∃N:ℕ,∀n≥N,asepFiniteRangeMarkedClampedEnv D a (t,x)≠asepFiniteRangeMarkedClampedEnv D a ((q n:ℝ),x)}=⋃N,A N:=by
    ext a;simp [A]
  rw [he]
  exact measure_iUnion_null hA

theorem asepFiniteRangeMarkedEnvCoordinateModification (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:NNReal) (x:Site):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,asepFiniteRangeMarkedEnvRegularization D a t x=(asepFiniteRangeMarkedPathState D a t).1 x:=by
  obtain ⟨q,hq⟩:=actualPalmRationalRightSequence (t:ℝ)
  filter_upwards [asepFiniteRangeMarkedEnvRatVariationFiniteAE D ρ hρ hρ1 p hp,
    asepFiniteRangeMarkedVanishingRightMismatch D ρ hρ hρ1 p hp (t:ℝ) x q hq] with a ha hM
  let b:=asepFiniteRangeMarkedClampedEnv D a
  obtain ⟨u,htu,c,hb⟩:=actualPalmRationalRightEventuallyConst b x (t:ℝ) (fun N=>ha N x)
  have he:b ((t:ℝ),x)=(asepFiniteRangeMarkedPathState D a t).1 x:=by simp [b,asepFiniteRangeMarkedClampedEnv]
  change actualPalmRightValue b (t:ℝ) x=(asepFiniteRangeMarkedPathState D a t).1 x
  rw [←he,actualPalmRightValueExact b (t:ℝ) u x c htu hb]
  by_contra H
  apply hM
  have hE:∀ᶠn:ℕ in atTop,1/((n:ℝ)+1)<u-(t:ℝ):=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds (sub_pos.mpr htu))
  obtain ⟨N,hN⟩:=eventually_atTop.1 hE
  refine ⟨N,fun n hn=>?_⟩
  have hqu:(q n:ℝ)<u:=by linarith [(hq n).2,hN n hn]
  change b ((t:ℝ),x)≠b ((q n:ℝ),x)
  rw [hb (q n) (hq n).1 hqu]
  exact Ne.symm H

theorem asepFiniteRangeMarkedEnvModification (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i) (t:NNReal):
    ∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,asepFiniteRangeMarkedEnvRegularization D a t=(asepFiniteRangeMarkedPathState D a t).1:=by
  have H:∀ᵐa ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀x:Site,
      asepFiniteRangeMarkedEnvRegularization D a t x=(asepFiniteRangeMarkedPathState D a t).1 x:=by
    rw [ae_all_iff]
    exact asepFiniteRangeMarkedEnvCoordinateModification D ρ hρ hρ1 p hp t
  filter_upwards [H] with a ha
  funext x;exact ha x

#print axioms asepFiniteRangeMarkedVanishingRightMismatch
#print axioms asepFiniteRangeMarkedEnvCoordinateModification
#print axioms asepFiniteRangeMarkedEnvModification
end
end ASEPTwoPin
