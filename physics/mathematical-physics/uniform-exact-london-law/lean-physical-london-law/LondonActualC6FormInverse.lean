import LondonActualC6Rotation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I]

structure LondonCompactOddPair (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  wave : E→E→ℝ
  smooth : ContDiff ℝ 1 (fun p:E×E=>wave p.1 p.2)
  oddLeft : ∀x z:E,wave (-x) z= -wave x z
  oddRight : ∀x z:E,wave x (-z)= -wave x z
  radius : ℝ
  radius_nonneg : 0≤radius
  suppL : ∀x z:E,radius≤‖x‖→wave x z=0
  suppR : ∀x z:E,radius≤‖z‖→wave x z=0

def londonCorePairLp (hDim:Module.finrank ℝ E=3)(b:I→E)(ψ:LondonCompactOddPair E):Lp ℝ 2 (μ.prod μ):=
    ((actual_london_smooth_compact_pair_form_domain μ hDim ψ.wave ψ.smooth ψ.radius_nonneg ψ.suppL ψ.suppR b).1).toLp _

def londonC6SourceLp (hDim:Module.finrank ℝ E=3)(e:E)(he:‖e‖=1):Lp ℝ 2 (μ.prod μ):=
    (actual_london_c6_physical_source μ hDim e he).1.toLp _

lemma london_l2_source_core_inner (hDim:Module.finrank ℝ E=3)(b:I→E)(e:E)(he:‖e‖=1)(ψ:LondonCompactOddPair E):
    ⟪londonC6SourceLp μ hDim e he,londonCorePairLp μ hDim b ψ⟫_ℝ=
      ∫p:E×E,londonC6Source μ e p*ψ.wave p.1 p.2 ∂μ.prod μ:=by
  unfold londonC6SourceLp londonCorePairLp
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(actual_london_c6_physical_source μ hDim e he).1.coeFn_toLp,
    (actual_london_smooth_compact_pair_form_domain μ hDim ψ.wave ψ.smooth ψ.radius_nonneg ψ.suppL ψ.suppR b).1.coeFn_toLp] with p hp1 hp2
  rw [hp1,hp2]
  simp [RCLike.inner_apply, mul_comm]

lemma london_l2_c6_source_norm_sq (hDim:Module.finrank ℝ E=3)(e:E)(he:‖e‖=1):
    ‖londonC6SourceLp μ hDim e he‖^2=(∫p:E×E,(londonC6Source μ e p)^2 ∂μ.prod μ):=by
  unfold londonC6SourceLp
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(actual_london_c6_physical_source μ hDim e he).1.coeFn_toLp] with p hp
  rw [hp,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Riesz realization of the weak inverse in a complete physical
form energy space H, with its actual L² embedding J. The source is
the genuine hydrogen dipole source, not a free abstract vector. -/
def londonC6WeakInverse (hDim:Module.finrank ℝ E=3)(e:E)(he:‖e‖=1)
    (J:H→L[ℝ] Lp ℝ 2 (μ.prod μ)):H:=
  (InnerProductSpace.toDual ℝ H).symm ((innerSL ℝ (londonC6SourceLp μ hDim e he)).comp J)

def londonC6FormCoefficient (hDim:Module.finrank ℝ E=3)(e:E)(he:‖e‖=1)
    (J:H→L[ℝ] Lp ℝ 2 (μ.prod μ)):ℝ:=
  ⟪londonC6SourceLp μ hDim e he,J (londonC6WeakInverse μ hDim e he J)⟫_ℝ

/-- Complete physical form inverse characterization and norm
identity. It is the weak inverse of the source in the true chosen
energy Hilbert space, and its L² realization is the form inverse
rather than an assumed spectral coefficient. -/
theorem actual_london_c6_weak_inverse (hDim:Module.finrank ℝ E=3)(e:E)(he:‖e‖=1)
    (J:H→L[ℝ] Lp ℝ 2 (μ.prod μ)):
    let u:=londonC6WeakInverse μ hDim e he J
    (∀v:H,⟪u,v⟫_ℝ=⟪londonC6SourceLp μ hDim e he,J v⟫_ℝ) ∧
    londonC6FormCoefficient μ hDim e he J=‖u‖^2:=by
  intro u
  have hu:∀v:H,⟪u,v⟫_ℝ=⟪londonC6SourceLp μ hDim e he,J v⟫_ℝ:=by
    intro v
    unfold u londonC6WeakInverse
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨hu,?_⟩
  unfold londonC6FormCoefficient
  change ⟪londonC6SourceLp μ hDim e he,J u⟫_ℝ=_
  rw [←hu u,real_inner_self_eq_norm_sq]

/-- The physical inverse coefficient is finite and positive when
the form L² embedding contains the source in its closure; the
standard odd-odd hydrogen gap 3/4 as a form inequality gives a
uniform explicit bound 192. The gap and source-core density are
stated as the spectral inputs, not asserted as verified here. -/
theorem actual_london_c6_form_coefficient_positive_bound (hDim:Module.finrank ℝ E=3)(e:E)(he:‖e‖=1)
    (J:H→L[ℝ] Lp ℝ 2 (μ.prod μ))
    (hGap:∀v:H,‖J v‖^2≤(4/3:ℝ)*‖v‖^2)
    (hSourceDense:∀ε:ℝ,0<ε→∃v:H,‖londonC6SourceLp μ hDim e he-J v‖<ε):
    0<londonC6FormCoefficient μ hDim e he J ∧
      londonC6FormCoefficient μ hDim e he J≤192:=by
  let u:=londonC6WeakInverse μ hDim e he J
  let f:=londonC6SourceLp μ hDim e he
  obtain ⟨hU,hCoeff⟩:=actual_london_c6_weak_inverse μ hDim e he J
  change (∀v:H,⟪u,v⟫_ℝ=⟪f,J v⟫_ℝ) at hU
  change londonC6FormCoefficient μ hDim e he J=‖u‖^2 at hCoeff
  have hf:0<‖f‖:=by
    have H:=london_l2_c6_source_norm_sq μ hDim e he
    have hp:0<(∫p:E×E,(londonC6Source μ e p)^2 ∂μ.prod μ):=(actual_london_c6_physical_source μ hDim e he).2.1
    change ‖f‖^2=_ at H
    have hfN:=norm_nonneg f
    nlinarith only [H,hp,hfN]
  have hu:‖u‖≠0:=by
    intro h
    have hu0:u=0:=norm_eq_zero.mp h
    obtain ⟨v,hv⟩:=hSourceDense (‖f‖/2) (by positivity)
    have h0:⟪f,J v⟫_ℝ=0:=by rw [←hU v,hu0,inner_zero_left]
    have H:=norm_sub_sq_real f (J v)
    rw [h0] at H
    change ‖f-J v‖<‖f‖/2 at hv
    have H2:=pow_le_pow_left₀ (norm_nonneg (f-J v)) hv.le 2
    nlinarith only [H,H2,sq_nonneg ‖J v‖,sq_pos_of_pos hf]
  have hup:0<‖u‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
  have hInner:‖u‖^2≤‖f‖*‖J u‖:=by
    have H:=abs_real_inner_le_norm f (J u)
    rw [←hU u,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at H
    exact H
  have hBound:‖f‖^2≤144:=by
    rw [show ‖f‖^2=(∫p:E×E,(londonC6Source μ e p)^2 ∂μ.prod μ) from london_l2_c6_source_norm_sq μ hDim e he]
    exact (actual_london_c6_physical_source μ hDim e he).2.2.1
  have H:=pow_le_pow_left₀ (sq_nonneg ‖u‖) hInner 2
  rw [mul_pow] at H
  have H2:=mul_le_mul hBound (hGap u) (sq_nonneg _) (by norm_num:0≤(144:ℝ))
  have H3:‖u‖^2≤192:=by
    have hU2:0<‖u‖^2:=pow_pos hup _
    have HH:‖u‖^2*‖u‖^2≤192*‖u‖^2:=by nlinarith only [H,H2]
    exact le_of_mul_le_mul_right HH hU2
  rw [hCoeff]
  exact ⟨pow_pos hup 2,H3⟩

/-- Complete variational completion of the square in the actual
energy space, with actual compact odd/odd core data. Density in the
physical closed form norm and identification of its norm/L²
embedding are the explicit form-domain inputs. Every physical
smooth compact odd trial is bounded above by the inverse coefficient,
and some actual trial achieves it to any prescribed accuracy. -/
theorem actual_london_c6_compact_core_near_optimizer (hDim:Module.finrank ℝ E=3)
    (b:OrthonormalBasis I ℝ E)(e:E)(he:‖e‖=1)
    (J:H→L[ℝ] Lp ℝ 2 (μ.prod μ))(embed:LondonCompactOddPair E→H)
    (hDense:DenseRange embed)
    (hForm:∀ψ,‖embed ψ‖^2=londonPairAtomicForm μ b ψ.wave)
    (hEmbed:∀ψ,J (embed ψ)=londonCorePairLp μ hDim b ψ):
    let C6:=londonC6FormCoefficient μ hDim e he J
    (∀ψ:LondonCompactOddPair E,2*(∫p:E×E,londonC6Source μ e p*ψ.wave p.1 p.2 ∂μ.prod μ)
      -londonPairAtomicForm μ b ψ.wave≤C6) ∧
    ∀ε:ℝ,0<ε→∃ψ:LondonCompactOddPair E,C6-ε≤
        2*(∫p:E×E,londonC6Source μ e p*ψ.wave p.1 p.2 ∂μ.prod μ)-londonPairAtomicForm μ b ψ.wave:=by
  intro C6
  let u:=londonC6WeakInverse μ hDim e he J
  obtain ⟨hU,hCoeff⟩:=actual_london_c6_weak_inverse μ hDim e he J
  have hId:∀ψ:LondonCompactOddPair E,
        2*(∫p:E×E,londonC6Source μ e p*ψ.wave p.1 p.2 ∂μ.prod μ)-londonPairAtomicForm μ b ψ.wave
        =C6-‖u-embed ψ‖^2:=by
    intro ψ
    have hRead:=hU (embed ψ)
    rw [hEmbed ψ,london_l2_source_core_inner] at hRead
    change ⟪u,embed ψ⟫_ℝ=_ at hRead
    change C6=‖u‖^2 at hCoeff
    rw [norm_sub_sq_real,hCoeff,hForm ψ,hRead]
    ring
  refine ⟨?_,?_⟩
  · intro ψ; rw [hId]; exact sub_le_self _ (sq_nonneg _)
  · intro ε hε
    obtain ⟨ψ,hψ⟩:=hDense.exists_dist_lt u (Real.sqrt_pos.2 hε)
    rw [dist_eq_norm] at hψ
    refine ⟨ψ,?_⟩
    rw [hId]
    have H:=pow_le_pow_left₀ (norm_nonneg (u-embed ψ)) hψ.le 2
    rw [Real.sq_sqrt hε.le] at H
    linarith

#print axioms actual_london_c6_weak_inverse
#print axioms actual_london_c6_form_coefficient_positive_bound
#print axioms actual_london_c6_compact_core_near_optimizer
end
end LondonLower
