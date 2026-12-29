import ASEPActualPalmRawTagArrowField
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmRawCorrectorArrowField (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (lam:ℝ) (k:Fin 2):ActualPalmArrowL2:=
  actualPalmRawTagArrowField ρ p k+actualPalmCorrectorArrowGradient ρ hρ hρ1 p hp hpos lam k

def actualPalmRawCorrectorArrowLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):ActualPalmArrowL2:=
  actualPalmRawTagArrowField ρ p k+actualPalmCorrectorArrowGradientLimit ρ hρ hρ1 p hp hpos k hv

theorem actualPalmRawCorrectorArrowStrongLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    Tendsto (fun lam:ℝ=>actualPalmRawCorrectorArrowField ρ hρ hρ1 p hp hpos lam k)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (actualPalmRawCorrectorArrowLimit ρ hρ hρ1 p hp hpos k hv)):=
  tendsto_const_nhds.add (actualPalmCorrectorArrowGradientStrongLimit ρ hρ hρ1 p hp hpos k hv)

def actualPalmRawCorrectorCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hv:∃i,actualPalmTaggedVelocity p i≠0) (k l:Fin 2):ℝ:=
  (inner ℂ (actualPalmRawCorrectorArrowLimit ρ hρ hρ1 p hp hpos k hv) (actualPalmRawCorrectorArrowLimit ρ hρ hρ1 p hp hpos l hv)).re

theorem actualPalmRawCorrectorCovarianceLimit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hv:∃i,actualPalmTaggedVelocity p i≠0) (k l:Fin 2):
    Tendsto (fun lam:ℝ=>(inner ℂ (actualPalmRawCorrectorArrowField ρ hρ hρ1 p hp hpos lam k)
      (actualPalmRawCorrectorArrowField ρ hρ hρ1 p hp hpos lam l)).re)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (actualPalmRawCorrectorCovariance ρ hρ hρ1 p hp hpos hv k l)):=
  Complex.continuous_re.continuousAt.tendsto.comp
    ((actualPalmRawCorrectorArrowStrongLimit ρ hρ hρ1 p hp hpos k hv).inner (actualPalmRawCorrectorArrowStrongLimit ρ hρ hρ1 p hp hpos l hv))

theorem actualPalmRawCorrectorCovariancePSD (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hv:∃i,actualPalmTaggedVelocity p i≠0) (v:Fin 2→ℝ):
    0≤∑k:Fin 2,∑l:Fin 2,v k*v l*actualPalmRawCorrectorCovariance ρ hρ hρ1 p hp hpos hv k l:=by
  let G:=fun k=>actualPalmRawCorrectorArrowLimit ρ hρ hρ1 p hp hpos k hv
  let x:ActualPalmArrowL2:=∑k:Fin 2,(v k:ℂ) • G k
  have h:0≤(inner ℂ x x).re:=by
    change 0≤RCLike.re (inner ℂ x x)
    exact inner_self_nonneg
  unfold x at h
  simp only [sum_inner,inner_sum,Complex.re_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  unfold actualPalmRawCorrectorCovariance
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

#print axioms actualPalmRawCorrectorArrowStrongLimit
#print axioms actualPalmRawCorrectorCovarianceLimit
#print axioms actualPalmRawCorrectorCovariancePSD
end
end ASEPTwoPin
