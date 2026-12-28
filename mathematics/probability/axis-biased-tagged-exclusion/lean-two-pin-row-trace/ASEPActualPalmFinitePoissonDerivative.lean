import ASEPActualPalmCylinderFiniteFirstJump
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmQuadraticFirstJumpDerivative (F:ℝ→ℂ) (v:ℂ) (C:ℝ) (hC:0≤C)
    (h:∀t≥0,‖F t-F 0-(t:ℂ)*v‖≤C*t^2):
    HasDerivWithinAt F v (Ici 0) 0:=by
  rw [hasDerivWithinAt_iff_tendsto]
  simp only [sub_zero,Complex.real_smul]
  have hlim:Tendsto (fun t:ℝ=>C*|t|) (𝓝[Ici (0:ℝ)] 0) (𝓝 0):=by
    have H:ContinuousAt (fun t:ℝ=>C*|t|) 0:=continuousAt_const.mul continuousAt_id.abs
    have HH:=H.continuousWithinAt (s:=Ici 0)
    unfold ContinuousWithinAt at HH
    simpa using HH
  apply squeeze_zero' (Eventually.of_forall fun t=>mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) ?_ hlim
  filter_upwards [self_mem_nhdsWithin (s:=Ici (0:ℝ)) (a:=0)] with t ht
  have htn:0≤t:=ht
  rw [Real.norm_eq_abs,abs_of_nonneg htn]
  by_cases he:t=0
  · simp [he]
  have htp:0<t:=lt_of_le_of_ne htn (Ne.symm he)
  calc
    _≤t⁻¹*(C*t^2):=mul_le_mul_of_nonneg_left (h t htn) (inv_nonneg.mpr htn)
    _=C*t:=by field_simp

theorem actualPalmFiniteArrowPoissonAtZero (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:(Site→Bool)→ℂ) (η:Site→Bool):
    actualPalmFiniteArrowPoisson p S F 0 η=F η:=by
  unfold actualPalmFiniteArrowPoisson
  simp only [mul_zero,neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul]
  rw [tsum_eq_single 0]
  · simp [actualPalmFiniteArrowIterate]
  · intro n hn
    simp [zero_pow hn]

theorem actualPalmCylinderFinitePoissonDerivative (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (S:Fin 4→Finset Site) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀i,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))⊆S i) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    HasDerivWithinAt (fun t=>actualPalmFiniteArrowPoisson p S F t η)
      (actualPalmPhysicalCylinderGenerator ρ s p V g η) (Ici 0) 0:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let M:=actualPalmCylinderUniformBound ρ s V g
  let R:=actualPalmFiniteArrowRate p S
  have hM:0≤M:=(norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ s V g η)
  apply actualPalmQuadraticFirstJumpDerivative _ _ (3*M*R^2) (by positivity)
  intro t ht
  rw [actualPalmFiniteArrowPoissonAtZero]
  have H:=actualPalmCylinderFiniteFirstJumpUniform ρ hρ hρ1 p hp S V g hG hS t ht η
  exact H.trans_eq (by change 3*M*(R*t)^2=3*M*R^2*t^2;ring)

#print axioms actualPalmQuadraticFirstJumpDerivative
#print axioms actualPalmFiniteArrowPoissonAtZero
#print axioms actualPalmCylinderFinitePoissonDerivative
end
end ASEPTwoPin
