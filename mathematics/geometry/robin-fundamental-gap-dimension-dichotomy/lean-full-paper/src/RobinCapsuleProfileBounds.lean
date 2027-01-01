import RobinCapsuleEndComparison
import RobinCapsuleIntervalForm
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2500000
def capMassErr (C a ε:ℝ):ℝ:=C*ε^2+2*ε+2*ε^2
def capSeamErr (C a ε:ℝ):ℝ:=(1/a+1/ε)*C*ε^2+ε
def capFormFactor (C a ε β δ:ℝ):ℝ:=1+δ+β*(1+1/δ)*(2*capSeamErr C a ε+2*ε)
theorem cap_profile_bounds (d:ℕ):
    ∃ C:ℝ,0<C ∧ ∀ {D ε β δ:ℝ},0<ε→ε<D/2→0≤β→0<δ→∀ {f:Ambient d→ℝ},ContDiff ℝ 1 f→
      let a:=D/2-ε
      let p:=capCrossMean d ε f
      let M:=capNormMass d D ε f
      let Q:=capNormForm d D ε β f
      (1-2*ε*(1/a+1))*M-capMassErr C a ε*Q≤omegaCross d*capScalarMass a p ∧
      omegaCross d*capScalarForm a (β*capBulk d/omegaCross d) p≤capFormFactor C a ε β δ*Q := by
  obtain ⟨C,hC,hP⟩:=cap_strip_remainder_bound d
  refine ⟨C,hC,?_⟩
  intro D ε β δ hε hD hβ hδ f hf
  dsimp only
  let a:=D/2-ε
  let p:=capCrossMean d ε f
  let M:=capNormMass d D ε f
  let E:=capNormGrad d D ε f
  let Q:=capNormForm d D ε β f
  have ha:0<a:=by dsimp [a];linarith
  have hE:0≤E:=cap_norm_grad_nonneg d hε f
  have hM:0≤M:=cap_norm_mass_nonneg d hε f
  have hB:0≤capEndMass d D ε f:=cap_end_mass_nonneg d D ε f
  have hQ:E≤Q:=le_add_of_nonneg_right (mul_nonneg hβ hB)
  have hR: (∫ z,(capStripRemainder d ε f z)^2 ∂capStripMeasure d a)≤C*ε^2*E:=
    (hP a ε f hf).trans (mul_le_mul_of_nonneg_left (cap_strip_transverse_le d hε hD hf) (by positivity))
  have hAx:=cap_strip_axial_remainder_bound d a ε hf |>.trans (cap_strip_axial_le d hε hD hf)
  have hS:=cap_strip_remainder_seam d ha hε ε hf
  have hS':(∫ y in ball (0:CrossSection d) 1,(capStripRemainder d ε f (-a,y))^2+(capStripRemainder d ε f (a,y))^2)≤capSeamErr C a ε*E:=by
    apply hS.trans
    unfold capSeamErr
    have H1:=mul_le_mul_of_nonneg_left hR (by positivity:0≤1/a+1/ε)
    have H2:=mul_le_mul_of_nonneg_left hAx hε.le
    nlinarith only [H1,H2]
  have hMass:=cap_full_mass_bound d hε hD hf
  have hStripMass:=cap_strip_profile_mass d a ε hf
  have hSeam:=cap_strip_seam_mass_bound d hε hD hf
  have hAxMass:=cap_strip_profile_axial d a ε hf
  have hAxLow:omegaCross d*(∫ x in Ioo (-a) a,(deriv p x)^2)≤E:=by
    have H:=cap_strip_axial_le d hε hD hf
    linarith [integral_nonneg (μ:=capStripMeasure d a) (f:=fun p=>(capAxialRemainderDeriv d ε f p)^2) (fun _=>sq_nonneg _)]
  have hMassErr:0≤capMassErr C a ε:=by unfold capMassErr;positivity
  refine ⟨?_,?_⟩
  · have H1:=mul_le_mul_of_nonneg_left hSeam (by positivity:0≤2*ε)
    have H2:=mul_le_mul_of_nonneg_left hQ hMassErr
    change (1-2*ε*(1/a+1))*M-capMassErr C a ε*Q≤omegaCross d*capScalarMass a p
    unfold capMassErr at H2 ⊢
    unfold capScalarMass
    dsimp only at hMass hSeam
    change M≤(∫ z,f (capCrossPull d ε z)^2 ∂capStripMeasure d a)+2*ε*(∫ y in ball (0:CrossSection d) 1,f (capCrossPull d ε (-a,y))^2+f (capCrossPull d ε (a,y))^2)+2*ε^2*E at hMass
    change 2*ε*(∫ y in ball (0:CrossSection d) 1,f (capCrossPull d ε (-a,y))^2+f (capCrossPull d ε (a,y))^2)≤2*ε*((1/a+1)*M+E) at H1
    change (∫ z,(capStripRemainder d ε f z)^2 ∂capStripMeasure d a)+omegaCross d*(∫ x in Ioo (-a) a,p x^2)=_ at hStripMass
    nlinarith only [hMass,hStripMass,hR,H1,H2]
  · have HE:=cap_end_comparison d hε hD hδ hf
    have HS:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS' (by norm_num:0≤(2:ℝ))) (by positivity:0≤1+1/δ)
    have HEnd:capBulk d*(p (-a)^2+p a^2)≤(1+δ)*capEndMass d D ε f+
      (1+1/δ)*(2*capSeamErr C a ε*E+2*ε*E):=by linarith
    have Hβ:=mul_le_mul_of_nonneg_left HEnd hβ
    have hFac:0≤β*(1+1/δ)*(2*capSeamErr C a ε+2*ε):=by unfold capSeamErr;positivity
    have Hq:=mul_le_mul_of_nonneg_left hQ hFac
    have Hq':0≤δ*E:=mul_nonneg hδ.le hE
    change omegaCross d*capScalarForm a (β*capBulk d/omegaCross d) p≤capFormFactor C a ε β δ*Q
    unfold capScalarForm capFormFactor
    have E1:omegaCross d*((∫ x in Ioo (-a) a,(deriv p x)^2)+β*capBulk d/omegaCross d*(p (-a)^2+p a^2))=
      omegaCross d*(∫ x in Ioo (-a) a,(deriv p x)^2)+β*(capBulk d*(p (-a)^2+p a^2)):=by field_simp [(cap_cross_volume_pos d).ne']
    rw [E1]
    have hEq:Q=E+β*capEndMass d D ε f:=rfl
    have Hq1:(1+δ)*Q=(1+δ)*(E+β*capEndMass d D ε f):=congrArg (fun t=> (1+δ)*t) hEq
    nlinarith only [hAxLow,Hβ,Hq,Hq',Hq1]
#print axioms cap_profile_bounds
end RobinFull
