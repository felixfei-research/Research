import ASEPActualPalmBallisticFiniteTestGraphEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPalmGraphSymmetricPair (g a:GlobalCloudL2×GlobalCloudL2):ℂ:=
  (inner ℂ g.1 a.2+inner ℂ g.2 a.1)/2

theorem actualPalmGraphEnergyPolarization (g a:GlobalCloudL2×GlobalCloudL2) (c:ℂ):
    actualPalmGraphEnergy (g+c • a)=actualPalmGraphEnergy g+‖c‖^2*actualPalmGraphEnergy a-
      2*(c*actualPalmGraphSymmetricPair g a).re:=by
  unfold actualPalmGraphEnergy actualPalmGraphSymmetricPair
  change -(inner ℂ (g.1+c • a.1) (g.2+c • a.2)).re=_
  rw [inner_add_left,inner_add_right,inner_add_right,inner_smul_right,inner_smul_left,inner_smul_left,inner_smul_right]
  have hc:star c*c=((‖c‖^2:ℝ):ℂ):=by
    rw [Complex.star_def,mul_comm,Complex.mul_conj,Complex.sq_norm]
  have hconj:inner ℂ a.1 g.2=star (inner ℂ g.2 a.1):=(inner_conj_symm (𝕜:=ℂ) a.1 g.2).symm
  have hcross:(star c*inner ℂ a.1 g.2).re=(c*inner ℂ g.2 a.1).re:=by
    calc
      _=(star (c*inner ℂ g.2 a.1)).re:=congrArg Complex.re (by rw [hconj,star_mul];ring)
      _=_:=Complex.conj_re _
  have hdiag:(star c*(c*inner ℂ a.1 a.2)).re=‖c‖^2*(inner ℂ a.1 a.2).re:=by
    rw [←mul_assoc,hc]
    change ((((‖c‖^2:ℝ):ℂ)*inner ℂ a.1 a.2).re)=_
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change -(inner ℂ g.1 g.2+c*inner ℂ g.1 a.2+(star c*inner ℂ a.1 g.2+star c*(c*inner ℂ a.1 a.2))).re=_
  simp only [Complex.add_re,hcross,hdiag]
  rw [show c*((inner ℂ g.1 a.2+inner ℂ g.2 a.1)/2)=(c*inner ℂ g.1 a.2+c*inner ℂ g.2 a.1)/2 by ring]
  simp [Complex.mul_re,Complex.add_re]
  ring

theorem actualQuadraticDiscriminantNonpositive (A B X:ℝ) (hB:0≤B)
    (h:∀t:ℝ,0≤A+t^2*B-2*t*X):X^2≤A*B:=by
  by_cases hb:B=0
  · by_cases hx:X=0
    · simp [hb,hx]
    · have hh:=h ((A+1)/(2*X))
      rw [hb,mul_zero,add_zero] at hh
      have hcancel:2*((A+1)/(2*X))*X=A+1:=by field_simp
      rw [hcancel] at hh
      linarith
  · have hbpos:0<B:=lt_of_le_of_ne hB (Ne.symm hb)
    have hh:=mul_nonneg (h (X/B)) hB
    rw [sub_mul,add_mul] at hh
    have h1:(X/B)^2*B*B=X^2:=by field_simp
    have h2:2*(X/B)*X*B=2*X^2:=by field_simp
    rw [h1,h2] at hh
    linarith

theorem actualPalmGraphSymmetricPairSqBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (g a:GlobalCloudL2×GlobalCloudL2)
    (hg:g∈(actualPalmCylinderGraph ρ p).topologicalClosure)
    (ha:a∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ‖actualPalmGraphSymmetricPair g a‖^2≤actualPalmGraphEnergy g*actualPalmGraphEnergy a:=by
  let z:=actualPalmGraphSymmetricPair g a
  have ha0:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos a ha
  by_cases hz:z=0
  · change ‖z‖^2≤_
    rw [hz,norm_zero,zero_pow (by norm_num: (2:ℕ)≠0)]
    exact mul_nonneg (actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos g hg) ha0
  · let c:ℂ:=star z/(‖z‖:ℂ)
    have hzn:‖z‖≠0:=norm_ne_zero_iff.mpr hz
    have hc:‖c‖=1:=by
      unfold c
      rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self hzn]
    have hcz:c*z=(‖z‖:ℂ):=by
      unfold c
      rw [div_mul_eq_mul_div,Complex.star_def,mul_comm (starRingEnd ℂ z) z,Complex.mul_conj,←Complex.sq_norm]
      push_cast
      field_simp
    apply actualQuadraticDiscriminantNonpositive _ _ _ ha0
    intro t
    have hN:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos (g+((t:ℂ)*c) • a)
      (Submodule.add_mem _ hg (Submodule.smul_mem _ _ ha))
    rw [actualPalmGraphEnergyPolarization] at hN
    change 0≤actualPalmGraphEnergy g+‖(t:ℂ)*c‖^2*actualPalmGraphEnergy a-2*((t:ℂ)*c*z).re at hN
    rw [mul_assoc,hcz,norm_mul,hc,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_im,zero_mul,sub_zero] at hN
    simpa only [mul_assoc,z] using hN

#print axioms actualPalmGraphEnergyPolarization
#print axioms actualQuadraticDiscriminantNonpositive
#print axioms actualPalmGraphSymmetricPairSqBound
end
end ASEPTwoPin
