import ASEPActualPalmSymmetricResidualStrongEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmSymmetricGraphEnergySmulAdd (ρ:ℝ) (p:Fin 4→ℝ)
    (g a:GlobalCloudL2×GlobalCloudL2)
    (hg:g∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure)
    (ha:a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure)
    (c:ℂ):
    actualPalmGraphEnergy (g+c • a)=actualPalmGraphEnergy g+‖c‖^2*actualPalmGraphEnergy a-
      2*(c*inner ℂ g.1 a.2).re:=by
  have hAdj:=actualPalmSymmetricClosedGraphAdjoint ρ p a g ha hg
  unfold actualPalmGraphEnergy
  change -(inner ℂ (g.1+c • a.1) (g.2+c • a.2)).re=_
  rw [inner_add_left,inner_add_right,inner_add_right,inner_smul_right,inner_smul_left,inner_smul_left,inner_smul_right,hAdj]
  have hc:star c*c=((‖c‖^2:ℝ):ℂ):=by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.sq_norm]
  have hconj:inner ℂ a.2 g.1=star (inner ℂ g.1 a.2):=(inner_conj_symm (𝕜:=ℂ) a.2 g.1).symm
  have hcross:(star c*inner ℂ a.2 g.1).re=(c*inner ℂ g.1 a.2).re:=by
    calc
      _=(star (c*inner ℂ g.1 a.2)).re:=congrArg Complex.re (by rw [hconj,star_mul];ring)
      _=_:=Complex.conj_re _
  have hdiag:(star c*(c*inner ℂ a.1 a.2)).re=‖c‖^2*(inner ℂ a.1 a.2).re:=by
    rw [←mul_assoc,hc]
    change ((((‖c‖^2:ℝ):ℂ)*inner ℂ a.1 a.2)).re=_
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change -(inner ℂ g.1 g.2+c*inner ℂ g.1 a.2+(star c*inner ℂ a.2 g.1+star c*(c*inner ℂ a.1 a.2))).re=_
  simp only [Complex.add_re,hcross,hdiag]
  ring

theorem actualPalmSymmetricGraphSmallEnergyDual (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (g a:GlobalCloudL2×GlobalCloudL2)
    (hg:g∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure)
    (ha:a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure)
    (δ:ℝ) (hδ:0<δ) (hE:actualPalmGraphEnergy a≤δ^2) (hG:actualPalmGraphEnergy g≤1):
    ‖inner ℂ g.1 a.2‖≤2*δ:=by
  let s:=actualPalmSymmetricRate p
  have hs:=actualPalmSymmetricRateNonneg p hp
  have hspos:0<∑i:Fin 4,s i:=by unfold s;rw [actualPalmSymmetricRateSum];exact hpos
  let z:=inner ℂ g.1 a.2
  have hN (c:ℂ):0≤actualPalmGraphEnergy g+‖c‖^2*actualPalmGraphEnergy a-2*(c*z).re:=by
    rw [←actualPalmSymmetricGraphEnergySmulAdd ρ p g a hg ha c]
    exact actualPalmGraphEnergyNonneg ρ hρ hρ1 s hs hspos _ (Submodule.add_mem _ hg (Submodule.smul_mem _ _ ha))
  have hc:0<δ⁻¹:=inv_pos.mpr hδ
  have hD:(δ⁻¹)^2*actualPalmGraphEnergy a≤1:=by
    have hh:=mul_le_mul_of_nonneg_left hE (sq_nonneg δ⁻¹)
    rw [inv_pow,inv_mul_cancel₀ (ne_of_gt (sq_pos_of_pos hδ))] at hh
    simpa only [inv_pow] using hh
  have hreal (q:ℝ) (hq:q=δ⁻¹∨q= -δ⁻¹): (q^2)*actualPalmGraphEnergy a≤1:=by
    rcases hq with rfl|rfl <;> simpa using hD
  have hr1:=hN (δ⁻¹:ℝ)
  have hr2:=hN (-δ⁻¹:ℝ)
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr1 hr2
  have hI1:=hN ((δ⁻¹:ℝ)*Complex.I)
  have hI2:=hN ((-δ⁻¹:ℝ)*Complex.I)
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,sub_self,zero_sub] at hI1 hI2
  have hRe:|z.re|≤δ:=by
    rw [abs_le]
    have h1:δ⁻¹*z.re≤1:=by linarith
    have h2:δ⁻¹*(-z.re)≤1:=by linarith [hreal (-δ⁻¹) (Or.inr rfl)]
    constructor
    · have hh: -z.re≤δ:=by simpa using (inv_mul_le_iff₀ hδ).mp h2
      linarith
    · exact by simpa using (inv_mul_le_iff₀ hδ).mp h1
  have hIm:|z.im|≤δ:=by
    rw [abs_le]
    have h1:δ⁻¹*(-z.im)≤1:=by linarith
    have h2:δ⁻¹*z.im≤1:=by linarith [hreal (-δ⁻¹) (Or.inr rfl)]
    constructor
    · have hh: -z.im≤δ:=by simpa using (inv_mul_le_iff₀ hδ).mp h1
      linarith
    · exact by simpa using (inv_mul_le_iff₀ hδ).mp h2
  change ‖z‖≤2*δ
  calc
    _=‖(z.re:ℂ)+(z.im:ℂ)*Complex.I‖:=congrArg norm (Complex.re_add_im z).symm
    _≤‖(z.re:ℂ)‖+‖(z.im:ℂ)*Complex.I‖:=norm_add_le _ _
    _≤2*δ:=by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs];linarith

#print axioms actualPalmSymmetricGraphEnergySmulAdd
#print axioms actualPalmSymmetricGraphSmallEnergyDual
end
end ASEPTwoPin
