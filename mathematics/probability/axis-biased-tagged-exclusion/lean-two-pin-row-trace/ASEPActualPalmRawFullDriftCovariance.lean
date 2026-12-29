import ASEPActualPalmTaggedDriftStrongKV
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmFullDriftGradientLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):ActualPalmArrowL2:=
  (actualPalmTaggedDriftFullKV ρ hρ hρ1 p hp hpos hx hy k hv).choose

theorem actualPalmFullDriftGradientStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Tendsto (fun lam=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
      (actualPalmPhysicalResolventGraphAllMass ρ hρ hρ1 p hp hpos (actualPalmTaggedDriftCloud ρ p k) lam))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (actualPalmFullDriftGradientLimit ρ hρ hρ1 p hp hpos hx hy k hv)):=
  (actualPalmTaggedDriftFullKV ρ hρ hρ1 p hp hpos hx hy k hv).choose_spec.2

def actualPalmRawFullDriftArrowField (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (k:Fin 2):ActualPalmArrowL2:=
  actualPalmRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmPhysicalResolventGraphAllMass ρ hρ hρ1 p hp hpos (actualPalmTaggedDriftCloud ρ p k) lam)

def actualPalmRawFullDriftArrowLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):ActualPalmArrowL2:=
  actualPalmRawTagArrowField ρ p k+actualPalmFullDriftGradientLimit ρ hρ hρ1 p hp hpos hx hy k hv

theorem actualPalmRawFullDriftArrowStrongLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Tendsto (fun lam:ℝ=>actualPalmRawFullDriftArrowField ρ hρ hρ1 p hp hpos lam k)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (actualPalmRawFullDriftArrowLimit ρ hρ hρ1 p hp hpos hx hy k hv)):=
  tendsto_const_nhds.add (actualPalmFullDriftGradientStrong ρ hρ hρ1 p hp hpos hx hy k hv)

def actualPalmRawFullDriftCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3) (hv:∃i,actualPalmTaggedVelocity p i≠0) (k l:Fin 2):ℝ:=
  (inner ℂ (actualPalmRawFullDriftArrowLimit ρ hρ hρ1 p hp hpos hx hy k hv) (actualPalmRawFullDriftArrowLimit ρ hρ hρ1 p hp hpos hx hy l hv)).re

theorem actualPalmRawFullDriftCovarianceLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3) (hv:∃i,actualPalmTaggedVelocity p i≠0) (k l:Fin 2):
    Tendsto (fun lam:ℝ=>(inner ℂ (actualPalmRawFullDriftArrowField ρ hρ hρ1 p hp hpos lam k)
      (actualPalmRawFullDriftArrowField ρ hρ hρ1 p hp hpos lam l)).re)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (actualPalmRawFullDriftCovariance ρ hρ hρ1 p hp hpos hx hy hv k l)):=
  Complex.continuous_re.continuousAt.tendsto.comp
    ((actualPalmRawFullDriftArrowStrongLimit ρ hρ hρ1 p hp hpos hx hy k hv).inner (actualPalmRawFullDriftArrowStrongLimit ρ hρ hρ1 p hp hpos hx hy l hv))

theorem actualPalmRawFullDriftCovariancePSD (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3) (hv:∃i,actualPalmTaggedVelocity p i≠0) (v:Fin 2→ℝ):
    0≤∑k:Fin 2,∑l:Fin 2,v k*v l*actualPalmRawFullDriftCovariance ρ hρ hρ1 p hp hpos hx hy hv k l:=by
  let G:=fun k=>actualPalmRawFullDriftArrowLimit ρ hρ hρ1 p hp hpos hx hy k hv
  let x:ActualPalmArrowL2:=∑k:Fin 2,(v k:ℂ) • G k
  have h:0≤(inner ℂ x x).re:=by
    change 0≤RCLike.re (inner ℂ x x)
    exact inner_self_nonneg
  unfold x at h
  simp only [sum_inner,inner_sum,Complex.re_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  unfold actualPalmRawFullDriftCovariance
  convert h using 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  change v k*v l*(inner ℂ (G k) (G l)).re=v k*(v l*(inner ℂ (G l) (G k)).re)
  have hsym:=congrArg Complex.re (inner_conj_symm (𝕜:=ℂ) (G l) (G k))
  change (star (inner ℂ (G k) (G l))).re=(inner ℂ (G l) (G k)).re at hsym
  simp only [Complex.star_def,Complex.conj_re] at hsym
  rw [hsym]
  ring

#print axioms actualPalmFullDriftGradientStrong
#print axioms actualPalmRawFullDriftArrowStrongLimit
#print axioms actualPalmRawFullDriftCovarianceLimit
#print axioms actualPalmRawFullDriftCovariancePSD
end
end ASEPTwoPin
