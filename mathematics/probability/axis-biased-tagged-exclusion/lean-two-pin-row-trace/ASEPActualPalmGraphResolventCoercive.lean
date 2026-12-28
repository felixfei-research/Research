import ASEPActualPalmCylinderResolventDenseContractionSemigroup
open Filter Topology Set
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmGraphResolventMap (lam:ℝ):(GlobalCloudL2×GlobalCloudL2)→L[ℂ] GlobalCloudL2:=
  (lam:ℂ) • ContinuousLinearMap.fst ℂ GlobalCloudL2 GlobalCloudL2-
    ContinuousLinearMap.snd ℂ GlobalCloudL2 GlobalCloudL2

theorem actualPalmGraphResolventMap_apply (lam:ℝ) (z:GlobalCloudL2×GlobalCloudL2):
    actualPalmGraphResolventMap lam z=(lam:ℂ) • z.1-z.2:=rfl

theorem actualPalmDissipativePairCoercivity (lam:ℝ) (hlam:0<lam) (u v:GlobalCloudL2)
    (hd:(inner ℂ u v).re≤0):lam*‖u‖≤‖(lam:ℂ) • u-v‖:=by
  by_cases hu:‖u‖=0
  · simp [hu]
  have hup:0<‖u‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
  have H:lam*‖u‖^2≤(inner ℂ u ((lam:ℂ) • u-v)).re:=by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re, ←Complex.ofReal_pow]
    linarith
  have HH:lam*‖u‖^2≤‖u‖*‖(lam:ℂ) • u-v‖:=H.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  apply le_of_mul_le_mul_left _ hup
  nlinarith

theorem actualPalmDissipativeGraphNormCoercivity (lam:ℝ) (hlam:0<lam) (z:GlobalCloudL2×GlobalCloudL2)
    (hd:(inner ℂ z.1 z.2).re≤0):‖z‖≤(max (1/lam) 2)*‖actualPalmGraphResolventMap lam z‖:=by
  let w:=actualPalmGraphResolventMap lam z
  have h1:lam*‖z.1‖≤‖w‖:=actualPalmDissipativePairCoercivity lam hlam z.1 z.2 hd
  have h2:‖z.2‖≤2*‖w‖:=by
    have he:z.2=(lam:ℂ) • z.1-w:=by unfold w;rw [actualPalmGraphResolventMap_apply];abel
    calc
      ‖z.2‖=‖(lam:ℂ) • z.1-w‖:=congrArg norm he
      _≤‖(lam:ℂ) • z.1‖+‖w‖:=norm_sub_le _ _
      _=lam*‖z.1‖+‖w‖:=by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hlam]
      _≤_:=by linarith
  rw [Prod.norm_def,max_le_iff]
  constructor
  · have hh:‖z.1‖≤(1/lam)*‖w‖:=by rw [one_div,mul_comm,←div_eq_mul_inv,le_div_iff₀ hlam];nlinarith
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

#print axioms actualPalmDissipativePairCoercivity
#print axioms actualPalmDissipativeGraphNormCoercivity
end
end ASEPTwoPin
