import LondonActualSpinfulIMSIntegrated
import LondonActualGroundEscape
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 40000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {I:Type*}[Fintype I][DecidableEq I]

def londonIMSAngle (ℓ:ℝ)(x:E):ℝ:=(Real.pi/2)*londonUpperCutoff (‖x‖^2/(5*ℓ^2))
def londonIMSAtom (ℓ:ℝ)(x:E):ℝ:=Real.sin (londonIMSAngle ℓ x)
def londonIMSComplement (ℓ:ℝ)(x:E):ℝ:=Real.cos (londonIMSAngle ℓ x)
def londonIMSAngleSlope (ℓ:ℝ)(x v:E):ℝ:=
  (Real.pi*londonUpperCutoffDeriv (‖x‖^2/(5*ℓ^2))/(5*ℓ^2))*inner ℝ x v

def londonIMSLocalShell (ℓ:ℝ)(x:E):ℝ:=
  (1/2:ℝ)*(Real.pi*londonUpperCutoffDeriv (‖x‖^2/(5*ℓ^2))/(5*ℓ^2))^2*‖x‖^2

/-- True smooth sine/cosine complementary radial pair. The central
plateau is at least ℓ/2, and the atomic support is strictly inside
3ℓ/4, which supplies the strict local Dirichlet radius. -/
theorem actual_london_logcell_cutoff_core {ℓ:ℝ}(hℓ:0<ℓ):
    ContDiff ℝ 1 (londonIMSAngle ℓ:E→ℝ)∧ContDiff ℝ 1 (londonIMSAtom ℓ:E→ℝ)∧ContDiff ℝ 1 (londonIMSComplement ℓ:E→ℝ)∧
    (∀x:E,(londonIMSAtom ℓ x)^2+(londonIMSComplement ℓ x)^2=1)∧
    (∀x:E,‖x‖≤ℓ/2→londonIMSAtom ℓ x=1 ∧ londonIMSComplement ℓ x=0)∧
    (∀x:E,3*ℓ/4≤‖x‖→londonIMSAtom ℓ x=0 ∧ londonIMSComplement ℓ x=1):=by
  obtain ⟨hχ,hχ',hD,h0,h1,hin,hout,hdout,hdin,hb⟩:=actual_london_upper_cutoff_properties
  have hχcd:ContDiff ℝ 1 londonUpperCutoff:=by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun t=>(hD t).differentiableAt,by rw [funext (fun t=>(hD t).deriv)];exact hχ'⟩
  have hA:ContDiff ℝ 1 (londonIMSAngle ℓ:E→ℝ):=
    contDiff_const.mul (hχcd.comp ((contDiff_norm_sq ℝ).div_const _))
  refine ⟨hA,Real.contDiff_sin.comp hA,Real.contDiff_cos.comp hA,?_,?_,?_⟩
  · intro x;exact Real.sin_sq_add_cos_sq _
  · intro x hx
    have H:‖x‖^2/(5*ℓ^2)≤1/20:=(div_le_iff₀ (by positivity)).2 (by nlinarith only [pow_le_pow_left₀ (norm_nonneg x) hx 2])
    unfold londonIMSAtom londonIMSComplement londonIMSAngle
    rw [hin _ H,mul_one,Real.sin_pi_div_two,Real.cos_pi_div_two];exact ⟨rfl,rfl⟩
  · intro x hx
    have H:1/10≤‖x‖^2/(5*ℓ^2):=(le_div_iff₀ (by positivity)).2 (by nlinarith only [pow_le_pow_left₀ (show 0≤3*ℓ/4 by positivity) hx 2, sq_nonneg ℓ])
    unfold londonIMSAtom londonIMSComplement londonIMSAngle
    rw [hout _ H,mul_zero,Real.sin_zero,Real.cos_zero];exact ⟨rfl,rfl⟩

lemma london_ims_angle_slope {ℓ:ℝ}(hℓ:0<ℓ)(x v:E):
    HasDerivAt (fun t:ℝ=>londonIMSAngle ℓ (x+t•v)) (londonIMSAngleSlope ℓ x v) 0:=by
  obtain ⟨hχ,hχ',hD,h0,h1,hin,hout,hdout,hdin,hb⟩:=actual_london_upper_cutoff_properties
  have H:HasFDerivAt (fun x:E=>‖x‖^2/(5*ℓ^2)) (innerSL ℝ ((2/(5*ℓ^2)) • x)) x:=by
    have H:=((hasFDerivAt_id x).norm_sq).mul_const ((5*ℓ^2)⁻¹)
    convert H using 1
    ext v;simp [real_inner_smul_left,real_inner_comm]
    field_simp [hℓ.ne'] <;> ring
  let z:=‖x‖^2/(5*ℓ^2)
  have Hd:HasFDerivAt (londonIMSAngle ℓ:E→ℝ) (innerSL ℝ ((Real.pi*londonUpperCutoffDeriv z/(5*ℓ^2)) • x)) x:=by
    have H' := ((hD z).comp_hasFDerivAt x H).const_mul (Real.pi/2)
    convert H' using 1
    ext v;simp [real_inner_smul_left];ring
  have hL:HasDerivAt (fun t:ℝ=>x+t•v) v 0:=by simpa only [one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add x)
  have Hd':HasFDerivAt (londonIMSAngle ℓ:E→ℝ) (innerSL ℝ ((Real.pi*londonUpperCutoffDeriv z/(5*ℓ^2)) • x)) (x+(0:ℝ)•v):=by simpa using Hd
  convert Hd'.comp_hasDerivAt 0 hL using 1 <;>simp [londonIMSAngleSlope,real_inner_smul_left,z]

lemma london_ims_atom_slope {ℓ:ℝ}(hℓ:0<ℓ)(x v:E):
    HasDerivAt (fun t:ℝ=>londonIMSAtom ℓ (x+t•v)) (Real.cos (londonIMSAngle ℓ x)*londonIMSAngleSlope ℓ x v) 0:=by
  have H:=(london_ims_angle_slope hℓ x v).sin
  simpa [londonIMSAtom] using H
lemma london_ims_complement_slope {ℓ:ℝ}(hℓ:0<ℓ)(x v:E):
    HasDerivAt (fun t:ℝ=>londonIMSComplement ℓ (x+t•v)) (-Real.sin (londonIMSAngle ℓ x)*londonIMSAngleSlope ℓ x v) 0:=by
  have H:=(london_ims_angle_slope hℓ x v).cos
  simpa [londonIMSComplement] using H

/-- Exact angle-gradient shell (radial, independent of basis), with
uniform inverse squared radius bound and support outside ℓ/2. -/
theorem actual_london_local_shell_properties (b:OrthonormalBasis I ℝ E){ℓ:ℝ}(hℓ:0<ℓ):
    (∀x:E,londonIMSLocalShell ℓ x=(1/2:ℝ)*∑j:I,
      ((deriv (fun t:ℝ=>londonIMSAtom ℓ (x+t•b j)) 0)^2+
        (deriv (fun t:ℝ=>londonIMSComplement ℓ (x+t•b j)) 0)^2))∧
    Measurable (londonIMSLocalShell ℓ:E→ℝ)∧
    (∀x:E,0≤londonIMSLocalShell ℓ x ∧ londonIMSLocalShell ℓ x≤32*Real.pi^2/ℓ^2)∧
    (∀x:E,‖x‖≤ℓ/2→londonIMSLocalShell ℓ x=0)∧
    (∀(A:E≃ₗᵢ[ℝ] E) x,londonIMSLocalShell ℓ (A x)=londonIMSLocalShell ℓ x):=by
  obtain ⟨hχ,hχ',hD,h0,h1,hin,hout,hdout,hdin,hb⟩:=actual_london_upper_cutoff_properties
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x
    simp_rw [(london_ims_atom_slope hℓ x _).deriv,(london_ims_complement_slope hℓ x _).deriv]
    have H(j:I):(Real.cos (londonIMSAngle ℓ x)*londonIMSAngleSlope ℓ x (b j))^2+
        (-Real.sin (londonIMSAngle ℓ x)*londonIMSAngleSlope ℓ x (b j))^2=
        (Real.pi*londonUpperCutoffDeriv (‖x‖^2/(5*ℓ^2))/(5*ℓ^2))^2*(inner ℝ (b j) x)^2:=by
      unfold londonIMSAngleSlope
      rw [real_inner_comm x]
      nlinarith only [Real.sin_sq_add_cos_sq (londonIMSAngle ℓ x)]
    simp_rw [H,←Finset.mul_sum]
    have H':(∑j:I,(inner ℝ (b j) x)^2)=‖x‖^2:=by simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner_right x
    rw [H'];unfold londonIMSLocalShell;ring
  · unfold londonIMSLocalShell
    have hc:Continuous (fun x:E=>Real.pi*londonUpperCutoffDeriv (‖x‖^2/(5*ℓ^2))/(5*ℓ^2)):=(continuous_const.mul (hχ'.comp ((continuous_norm.pow 2).div_const _))).div_const _
    exact ((continuous_const.mul (hc.pow 2)).mul (continuous_norm.pow 2)).measurable
  · intro x
    refine ⟨by unfold londonIMSLocalShell;positivity,?_⟩
    by_cases hx:‖x‖≤ℓ
    · have H:(londonUpperCutoffDeriv (‖x‖^2/(5*ℓ^2)))^2≤40^2:=by
        rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 2
      unfold londonIMSLocalShell
      have Hx:‖x‖^2≤ℓ^2:=pow_le_pow_left₀ (norm_nonneg x) hx 2
      have Hprod:=mul_le_mul H Hx (sq_nonneg ‖x‖) (by norm_num:0≤(40:ℝ)^2)
      have H0:0≤Real.pi^2:=sq_nonneg _
      apply (le_div_iff₀ (show 0<ℓ^2 by positivity)).2
      have hℓ4:0<ℓ^4:=by positivity
      field_simp [hℓ.ne']
      nlinarith only [Hprod,mul_le_mul_of_nonneg_left Hprod H0]
    · have H:1/10≤‖x‖^2/(5*ℓ^2):=(le_div_iff₀ (by positivity)).2 (by nlinarith only [pow_le_pow_left₀ hℓ.le (le_of_not_ge hx) 2,sq_nonneg ℓ])
      unfold londonIMSLocalShell
      rw [hdout _ H];simp;positivity
  · intro x hx
    have H:‖x‖^2/(5*ℓ^2)≤1/20:=(div_le_iff₀ (by positivity)).2 (by nlinarith only [pow_le_pow_left₀ (norm_nonneg x) hx 2])
    unfold londonIMSLocalShell;rw [hdin _ H];simp
  · intro A x;unfold londonIMSLocalShell;rw [A.norm_map]

#print axioms actual_london_logcell_cutoff_core
#print axioms actual_london_local_shell_properties
end
end LondonLower
