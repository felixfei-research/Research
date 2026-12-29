import ASEPFiniteRangeActualEnergyDualGraphExtension
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeActualPositiveMassDualBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (f:GlobalCloudL2) (b:ASEPFiniteRangeArrowL2 D)
    (hdual:∀g:asepFiniteRangeCommonCylinderCore,inner ℂ f g.1=
      inner ℂ b (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g))
    (lam:ℝ) (hlam:0<lam) (a:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (ha:(lam:ℂ) • a.1.1-a.1.2=f):
    lam*‖a.1.1‖^2+actualPalmGraphEnergy a.1≤2*‖b‖^2:=by
  let G:=asepFiniteRangeArrowGradientLinear ρ hρ hρ1 D hD p hp hpos
  let e:=actualPalmGraphEnergy a.1
  have hE:‖G a‖^2=2*e:=asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos a.1 a.2
  have he:0≤e:=by unfold e actualPalmGraphEnergy;exact neg_nonneg.mpr (asepFiniteRangeClosedGraphDissipative ρ hρ hρ1 D hD p hp hpos _ a.2)
  have hpair:=asepFiniteRangeActualEnergyDualGraphExtension ρ hρ hρ1 D hD p hp hpos f b hdual a
  change inner ℂ f a.1.1=inner ℂ b (G a) at hpair
  have henergy:lam*‖a.1.1‖^2+e=(inner ℂ a.1.1 f).re:=by
    rw [←ha,inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [e,actualPalmGraphEnergy,Complex.mul_re,←Complex.ofReal_pow,sub_eq_add_neg]
  have hreal:(inner ℂ a.1.1 f).re=(inner ℂ f a.1.1).re:=by
    rw [←inner_conj_symm];rfl
  rw [hreal,hpair] at henergy
  have hbound:lam*‖a.1.1‖^2+e≤‖b‖*‖G a‖:=
    henergy.le.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  have hmass:0≤lam*‖a.1.1‖^2:=mul_nonneg hlam.le (sq_nonneg _)
  have hGa:‖G a‖≤2*‖b‖:=by
    by_contra! H
    have hposG:0<‖G a‖:=(mul_nonneg (by norm_num) (norm_nonneg _)).trans_lt H
    nlinarith [mul_pos hposG (sub_pos.mpr H)]
  exact hbound.trans (by nlinarith [mul_le_mul_of_nonneg_left hGa (norm_nonneg b)])

#print axioms asepFiniteRangeActualPositiveMassDualBound
end
end ASEPTwoPin
