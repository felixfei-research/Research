import LondonActualGroundLocalApprox
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 16000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

def londonSmoothGroundRaw (δ:ℝ)(x:E):ℝ:=Real.exp (-Real.sqrt (δ^2+‖x‖^2))
def londonCompactGroundApprox (n:ℕ)(x:E):ℝ:=
  (1-londonExteriorCutoff ((n:ℝ)+1) x)*londonSmoothGroundRaw (1/((n:ℝ)+1)) x
def londonGroundCovGradient (f:E→ℝ)(x:E):E:=
  londonAtomicGradient f x+f x•londonGroundRadial x

lemma london_smooth_ground_raw_cd {δ:ℝ}(hδ:0<δ):
    ContDiff ℝ 1 (londonSmoothGroundRaw δ:E→ℝ):=by
  unfold londonSmoothGroundRaw
  have H:ContDiff ℝ 1 (fun x:E=>δ^2+‖x‖^2):=contDiff_const.add (contDiff_norm_sq ℝ)
  exact Real.contDiff_exp.comp (H.sqrt (fun x=>by positivity)).neg

lemma london_smooth_ground_raw_gradient {δ:ℝ}(hδ:0<δ)(x:E):
    londonAtomicGradient (londonSmoothGroundRaw δ) x=
      -(londonSmoothGroundRaw δ x) • londonGroundField δ x:=by
  let S:=Real.sqrt (δ^2+‖x‖^2)
  have hS:0<δ^2+‖x‖^2:=by positivity
  have H:=(((hasFDerivAt_id x).norm_sq).const_add (δ^2)).sqrt hS.ne'
  have hD:HasFDerivAt (fun x:E=>Real.sqrt (δ^2+‖x‖^2)) (innerSL ℝ (londonGroundField δ x)) x:=by
    convert H using 1
    ext v
    unfold londonGroundField londonRegK londonSoftCoulomb
    simp
    field_simp [Real.sqrt_ne_zero'.mpr hS]
  have he:=(Real.hasDerivAt_exp (-S)).comp_hasFDerivAt x hD.neg
  have hDer:HasFDerivAt (londonSmoothGroundRaw δ) (innerSL ℝ (-(londonSmoothGroundRaw δ x) • londonGroundField δ x)) x:=by
    convert he using 1
    ext v
    unfold londonSmoothGroundRaw S
    simp
  exact (InnerProductSpace.toDual ℝ E).injective (((london_atomic_gradient_actual (londonSmoothGroundRaw δ) (london_smooth_ground_raw_cd hδ)).2 x).unique hDer)

lemma london_one_sub_gradient (f:E→ℝ)(hf:ContDiff ℝ 1 f)(x:E):
    londonAtomicGradient (fun x:E=>1-f x) x= -londonAtomicGradient f x:=by
  have H:=((london_atomic_gradient_actual f hf).2 x).const_sub (1:ℝ)
  have HH:HasFDerivAt (fun x:E=>1-f x) (innerSL ℝ (-londonAtomicGradient f x)) x:=by
    convert H using 1
    simp
  exact (InnerProductSpace.toDual ℝ E).injective (((london_atomic_gradient_actual (fun x:E=>1-f x) (contDiff_const.sub hf)).2 x).unique HH)

lemma london_compact_ground_approx_cd (n:ℕ):ContDiff ℝ 1 (londonCompactGroundApprox n:E→ℝ):=by
  unfold londonCompactGroundApprox
  exact (contDiff_const.sub (actual_london_exterior_cutoff (E:=E) (show 0<(n:ℝ)+1 by positivity)).1).mul (london_smooth_ground_raw_cd (by positivity))

lemma london_compact_ground_approx_support (n:ℕ)(x:E)(hx:2*((n:ℝ)+1)≤‖x‖):
    londonCompactGroundApprox n x=0:=by
  obtain ⟨_,_,_,hOut,_⟩:=actual_london_exterior_cutoff (E:=E) (show 0<(n:ℝ)+1 by positivity)
  unfold londonCompactGroundApprox
  rw [hOut x hx, _root_.sub_self, zero_mul]

lemma london_compact_ground_approx_bound (n:ℕ)(x:E):
    0≤londonCompactGroundApprox n x ∧ londonCompactGroundApprox n x≤londonHydrogenRaw x:=by
  obtain ⟨_,hRange,_,_,_⟩:=actual_london_exterior_cutoff (E:=E) (show 0<(n:ℝ)+1 by positivity)
  have hrad:‖x‖≤Real.sqrt ((1/((n:ℝ)+1))^2+‖x‖^2):=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (le_add_of_nonneg_left (sq_nonneg _))
  have he: londonSmoothGroundRaw (1/((n:ℝ)+1)) x≤londonHydrogenRaw x:=
    Real.exp_le_exp.mpr (neg_le_neg hrad)
  unfold londonCompactGroundApprox
  have h0:=sub_nonneg.mpr (hRange x).2
  have h1:1-londonExteriorCutoff ((n:ℝ)+1) x≤1:=by linarith only [(hRange x).1]
  exact ⟨mul_nonneg h0 (Real.exp_pos _).le,(mul_le_of_le_one_left (Real.exp_pos _).le h1).trans he⟩

lemma london_compact_ground_approx_limit (x:E):
    Tendsto (fun n:ℕ=>londonCompactGroundApprox n x) atTop (𝓝 (londonHydrogenRaw x)):=by
  have hs:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hE:=Real.continuous_exp.continuousAt.tendsto.comp (((hs.pow 2).add_const (‖x‖^2)).sqrt.neg)
  have hL:Tendsto (fun n:ℕ=>londonSmoothGroundRaw (1/((n:ℝ)+1)) x) atTop (𝓝 (londonHydrogenRaw x)):=by
    convert hE using 1
    unfold londonHydrogenRaw
    norm_num [Real.sqrt_sq (norm_nonneg x)]
  apply (tendsto_congr' _).2 hL
  obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖
  have hEv:∀ᶠn:ℕ in atTop,‖x‖≤(n:ℝ)+1:=eventually_atTop.2 ⟨N,fun n hn=>by
    have H:(N:ℝ)≤n:=by exact_mod_cast hn
    linarith⟩
  filter_upwards [hEv] with n hn
  obtain ⟨_,_,hIn,_,_⟩:=actual_london_exterior_cutoff (E:=E) (show 0<(n:ℝ)+1 by positivity)
  simp [londonCompactGroundApprox,hIn x hn]

lemma london_compact_ground_cov_readout (n:ℕ)(x:E):
    londonGroundCovGradient (londonCompactGroundApprox n) x=
      londonCompactGroundApprox n x • (londonGroundRadial x-londonGroundField (1/((n:ℝ)+1)) x)-
      londonSmoothGroundRaw (1/((n:ℝ)+1)) x • londonAtomicGradient (londonExteriorCutoff ((n:ℝ)+1)) x:=by
  let η:E→ℝ:=londonExteriorCutoff ((n:ℝ)+1)
  let χ:=fun x:E=>1-η x
  let s:E→ℝ:=londonSmoothGroundRaw (1/((n:ℝ)+1))
  have hη:= (actual_london_exterior_cutoff (E:=E) (show 0<(n:ℝ)+1 by positivity)).1
  have hχ:ContDiff ℝ 1 χ:=contDiff_const.sub hη
  have hs:=london_smooth_ground_raw_cd (E:=E) (show 0<(1/((n:ℝ)+1)) by positivity)
  have hArm: londonCompactGroundApprox n=χ*s:=rfl
  unfold londonGroundCovGradient
  rw [hArm,london_ground_product_gradient χ s hχ hs x,london_smooth_ground_raw_gradient (show 0<(1/((n:ℝ)+1)) by positivity),london_one_sub_gradient η hη x]
  simp [Pi.mul_apply,smul_sub,smul_neg,smul_smul,neg_mul,η,s,sub_eq_add_neg]
  abel

lemma london_compact_ground_cov_bound (n:ℕ)(x:E):
    ‖londonGroundCovGradient (londonCompactGroundApprox n) x‖≤10*londonHydrogenRaw x:=by
  rw [london_compact_ground_cov_readout]
  have hK:=london_reg_k_basic (show 0<(1/((n:ℝ)+1)) by positivity) x
  have hField:‖londonGroundField (1/((n:ℝ)+1)) x‖≤1:=by unfold londonGroundField;rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hK.1];exact hK.2
  have hRad:=london_ground_radial_norm_le x
  have hDiff:‖londonGroundRadial x-londonGroundField (1/((n:ℝ)+1)) x‖≤2:=(norm_sub_le _ _).trans (by linarith)
  have hB:=london_compact_ground_approx_bound n x
  have hS:0≤londonSmoothGroundRaw (1/((n:ℝ)+1)) x:= (Real.exp_pos _).le
  have hrad:‖x‖≤Real.sqrt ((1/((n:ℝ)+1))^2+‖x‖^2):=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (le_add_of_nonneg_left (sq_nonneg _))
  have hSB: londonSmoothGroundRaw (1/((n:ℝ)+1)) x≤londonHydrogenRaw x:=
    Real.exp_le_exp.mpr (neg_le_neg hrad)
  have hGrad:‖londonAtomicGradient (londonExteriorCutoff ((n:ℝ)+1)) x‖≤8:=by
    exact ((actual_london_exterior_cutoff (E:=E) (show 0<(n:ℝ)+1 by positivity)).2.2.2.2 x).trans
      ((div_le_iff₀ (show 0<(n:ℝ)+1 by positivity)).2 (by nlinarith [show 0≤(n:ℝ) by positivity]))
  calc
    _≤_:=norm_sub_le _ _
    _≤londonHydrogenRaw x*2+londonHydrogenRaw x*8:=by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hB.1,abs_of_nonneg hS]
      exact add_le_add (mul_le_mul hB.2 hDiff (norm_nonneg _) (Real.exp_pos _).le)
        (mul_le_mul hSB hGrad (norm_nonneg _) (Real.exp_pos _).le)
    _=_:=by ring

lemma london_compact_ground_cov_limit (x:E)(hx:x≠0):
    Tendsto (fun n:ℕ=>londonGroundCovGradient (londonCompactGroundApprox n) x) atTop (𝓝 (0:E)):=by
  have hK:=london_ground_regular_field_limit x hx
  have hG:=london_compact_ground_approx_limit x
  have h1:Tendsto (fun n:ℕ=>londonCompactGroundApprox n x • (londonGroundRadial x-londonGroundField (1/((n:ℝ)+1)) x)) atTop (𝓝 (0:E)):=by
    have HD:Tendsto (fun n:ℕ=>londonGroundRadial x-londonGroundField (1/((n:ℝ)+1)) x) atTop (𝓝 (londonGroundRadial x-londonGroundRadial x)):=tendsto_const_nhds.sub hK
    have H:=hG.smul HD
    simpa using H
  have hGrad:Tendsto (fun n:ℕ=>londonAtomicGradient (londonExteriorCutoff ((n:ℝ)+1)) x) atTop (𝓝 (0:E)):=by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have HT:Tendsto (fun n:ℕ=>8/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)):=by
      have H:=tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 8
      simpa [div_eq_mul_inv] using H
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>(actual_london_exterior_cutoff (E:=E) (show 0<(n:ℝ)+1 by positivity)).2.2.2.2 x) HT
  have hs:Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 (0:ℝ)):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hE:=Real.continuous_exp.continuousAt.tendsto.comp (((hs.pow 2).add_const (‖x‖^2)).sqrt.neg)
  have hL:Tendsto (fun n:ℕ=>londonSmoothGroundRaw (1/((n:ℝ)+1)) x) atTop (𝓝 (londonHydrogenRaw x)):=by
    convert hE using 1
    unfold londonHydrogenRaw
    norm_num [Real.sqrt_sq (norm_nonneg x)]
  have h2:=hL.smul hGrad
  have H:=h1.sub h2
  simp_rw [london_compact_ground_cov_readout]
  simpa using H

#print axioms london_compact_ground_approx_limit
#print axioms london_compact_ground_cov_bound
#print axioms london_compact_ground_cov_limit
end
end LondonLower
