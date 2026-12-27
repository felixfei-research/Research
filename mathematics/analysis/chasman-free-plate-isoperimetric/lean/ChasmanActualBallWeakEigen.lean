import ChasmanActualPlateBilinear

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1400000

def PlateBallWeakFirstEigen {d:ℕ}(σ τ:ℝ)
    (F:(Fin d→ℝ)→ℝ)(G:Fin d→(Fin d→ℝ)→ℝ)(H:Fin d→Fin d→(Fin d→ℝ)→ℝ):Prop:=
  ∀ (f:(Fin d→ℝ)→ℝ)(g:Fin d→(Fin d→ℝ)→ℝ)(h:Fin d→Fin d→(Fin d→ℝ)→ℝ),
    PlateWeakH2 (actualOriginBall d) f g h→
    (∫x in actualOriginBall d,f x)=0→
    plateBallBilinear σ τ G g H h=plateFirstRayleigh (actualOriginBall d) σ τ*plateBallPair F f

lemma plate_ball_variation_mean {d:ℕ}
    {F f:(Fin d→ℝ)→ℝ}
    (hF:MemLp F 2 (volume.restrict (actualOriginBall d)))
    (hf:MemLp f 2 (volume.restrict (actualOriginBall d)))
    (hFm:(∫x in actualOriginBall d,F x)=0)(hfm:(∫x in actualOriginBall d,f x)=0)(t:ℝ):
    (∫x in actualOriginBall d,F x+t*f x)=0:=by
  let μ:=volume.restrict (actualOriginBall d)
  letI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply_univ];exact (actual_ball_measure_finite d).lt_top⟩
  have IF:Integrable F μ:=hF.integrable (by norm_num)
  have If:Integrable (fun x=>t*f x) μ:=(hf.integrable (by norm_num)).const_mul t
  rw [integral_add IF If,integral_const_mul,hFm,hfm,mul_zero,add_zero]

lemma plate_first_variation_quadratic_linear_zero {A B:ℝ}(hB:0≤B)
    (h:∀t:ℝ,0≤2*t*A+t^2*B):A=0:=by
  have hp:0<B+1:=by linarith
  have H:=h (-A/(B+1))
  have HH:=mul_nonneg H (sq_nonneg (B+1))
  have E:(2*(-A/(B+1))*A+(-A/(B+1))^2*B)*(B+1)^2=-(A^2)*(B+2):=by
    field_simp [hp.ne'];ring
  rw [E] at HH
  by_contra hA
  have hAsq:0<A^2:=sq_pos_of_ne_zero hA
  have hBp:0<B+2:=by linarith
  nlinarith only [HH,mul_pos hAsq hBp]

/-- The exact first Rayleigh minimizer is a weak eigenfunction of the
original physical form against every mean-zero weak-H² test. No
regularity or a priori spectral decomposition is imposed. -/
theorem plate_normalized_first_weak_eigen {d:ℕ}{σ τ:ℝ}
    (hτ:0≤τ)(hσ:σ<1)(hσ':0<1+((d:ℝ)-1)*σ)
    (T:PlateBallNormalizedTrial d)
    (hMin:T.energy σ τ=plateFirstRayleigh (actualOriginBall d) σ τ):
    PlateBallWeakFirstEigen σ τ T.F T.G T.H:=by
  intro f g h hw hmean
  let ω:=plateFirstRayleigh (actualOriginBall d) σ τ
  let A:=plateBallBilinear σ τ T.G g T.H h-ω*plateBallPair T.F f
  let B:=(∫x in actualOriginBall d,plateWeakEnergy σ τ g h x)-ω*(∫x in actualOriginBall d,(f x)^2)
  have hB:0≤B:=sub_nonneg.mpr (plate_first_rayleigh_lower _ hτ hσ hσ' f g h hw hmean)
  have hQuad(t:ℝ):0≤2*t*A+t^2*B:=by
    have V:=plate_ball_weakH2_add T.weak (plate_weakH2_const_mul t hw)
    have Vm:=plate_ball_variation_mean T.weak.1 hw.1 T.mean hmean t
    have hI:=plate_first_rayleigh_lower _ hτ hσ hσ' _ _ _ V Vm
    have VE:=plate_ball_bilinear_affine_self (σ:=σ) (τ:=τ) T.weak hw t
    rw [plate_ball_bilinear_self V,plate_ball_bilinear_self T.weak,plate_ball_bilinear_self hw] at VE
    change (∫x in actualOriginBall d,plateWeakEnergy σ τ T.G T.H x)=ω at hMin
    change ω*(∫x in actualOriginBall d,(T.F x+t*f x)^2)≤
      (∫x in actualOriginBall d,plateWeakEnergy σ τ
        (fun j x=>T.G j x+t*g j x) (fun j k x=>T.H j k x+t*h j k x) x) at hI
    rw [VE,plate_ball_mass_affine T.weak.1 hw.1 t,T.mass,hMin] at hI
    unfold A B
    nlinarith only [hI]
  have hA:=plate_first_variation_quadratic_linear_zero hB hQuad
  exact sub_eq_zero.mp hA

theorem plate_weak_first_eigen_energy {d:ℕ}{σ τ:ℝ}
    {F:(Fin d→ℝ)→ℝ}{G:Fin d→(Fin d→ℝ)→ℝ}{H:Fin d→Fin d→(Fin d→ℝ)→ℝ}
    (hW:PlateWeakH2 (actualOriginBall d) F G H)(hM:(∫x in actualOriginBall d,F x)=0)
    (hE:PlateBallWeakFirstEigen σ τ F G H):
    (∫x in actualOriginBall d,plateWeakEnergy σ τ G H x)=
      plateFirstRayleigh (actualOriginBall d) σ τ*(∫x in actualOriginBall d,(F x)^2):=by
  have E:=hE F G H hW hM
  rw [plate_ball_bilinear_self hW] at E
  unfold plateBallPair at E
  simpa only [pow_two] using E

#print axioms plate_normalized_first_weak_eigen
#print axioms plate_weak_first_eigen_energy
end
end ChasmanFreePlate
