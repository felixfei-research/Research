import LondonActualCompactGroundApprox
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 18000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {I:Type*} [Fintype I] [DecidableEq I]

lemma london_cov_sub_scalar (f g:E→ℝ)(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(a:ℝ)(x:E):
    londonGroundCovGradient (fun x:E=>f x-a*g x) x=
      londonGroundCovGradient f x-a•londonGroundCovGradient g x:=by
  have H:=((london_atomic_gradient_actual f hf).2 x).sub (((london_atomic_gradient_actual g hg).2 x).const_mul a)
  have HH:HasFDerivAt (fun x:E=>f x-a*g x) (innerSL ℝ (londonAtomicGradient f x-a•londonAtomicGradient g x)) x:=by
    convert H using 1
    ext v
    simp
  have hgrad:londonAtomicGradient (fun x:E=>f x-a*g x) x=londonAtomicGradient f x-a•londonAtomicGradient g x:=
    (InnerProductSpace.toDual ℝ E).injective (((london_atomic_gradient_actual (fun x:E=>f x-a*g x) (hf.sub (contDiff_const.mul hg))).2 x).unique HH)
  unfold londonGroundCovGradient
  rw [hgrad,sub_smul,smul_add,smul_smul]
  abel

/-- The physical Coulomb tail bound persists after subtracting the
exact infinite-space ground orbital, without assuming that the
subtracted state is compact or smooth at the nuclear cusp. -/
theorem actual_london_ground_difference_tightness
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)(f:E→ℝ)(hf:ContDiff ℝ 1 f)
    {T R:ℝ}(hT:0<T)(hR:4≤R)(hSupp:∀x,T≤‖x‖→f x=0)(a:ℝ):
    (∫x in {x:E | 2*R≤‖x‖},(f x-a*londonHydrogenRaw x)^2 ∂μ)≤
      8*londonAtomicForm μ b f+256/R^2*(∫x:E,(f x-a*londonHydrogenRaw x)^2 ∂μ):=by
  haveI:Nontrivial E:=nontrivial_of_finrank_pos (show 0<Module.finrank ℝ E by omega)
  let C:={x:E | 2*R≤‖x‖}
  let g:=fun n:ℕ=>(londonCompactGroundApprox n:E→ℝ)
  let h:=fun n:ℕ=>fun x:E=>f x-a*g n x
  let hin:=fun x:E=>f x-a*londonHydrogenRaw x
  let A:=londonGroundCovGradient f
  let L:=fun n:ℕ=>fun x:E=>(h n x)^2
  let Lin:=fun x:E=>(hin x)^2
  let M:=fun n:ℕ=>fun x:E=>‖londonGroundCovGradient (h n) x‖^2
  let Min:=fun x:E=>‖A x‖^2
  have hGc(n:ℕ):ContDiff ℝ 1 (g n):=london_compact_ground_approx_cd n
  have hHc(n:ℕ):ContDiff ℝ 1 (h n):=hf.sub (contDiff_const.mul (hGc n))
  have hHsupp(n:ℕ):∀x:E,max T (2*((n:ℝ)+1))≤‖x‖→h n x=0:=by
    intro x hx
    unfold h g
    rw [hSupp x ((le_max_left _ _).trans hx),london_compact_ground_approx_support n x ((le_max_right _ _).trans hx)]
    ring
  have hF2:Integrable (fun x:E=>(f x)^2) μ:=(london_atomic_smooth_compact_integrable μ hDim b f hf hT hSupp).1
  have hRaw2:Integrable (fun x:E=>londonHydrogenRaw x^2) μ:=(actual_london_hydrogen_raw_mass μ hDim).1
  have hAi:Integrable Min μ:=london_ground_square_integrable μ f hf hT hSupp
  have hAmeas:Measurable (londonGroundRadial:E→E):=continuous_norm.measurable.inv.smul measurable_id
  have hAE:∀ᵐx:E ∂μ,x≠0:=by rw [ae_iff];simpa using (measure_singleton (μ:=μ) (0:E))
  have hC:MeasurableSet C:=measurableSet_le measurable_const continuous_norm.measurable
  have hLmeas(n:ℕ):AEStronglyMeasurable (L n) μ:=((hHc n).continuous.pow 2).aestronglyMeasurable
  have hLlim:∀x:E,Tendsto (fun n:ℕ=>L n x) atTop (𝓝 (Lin x)):=by
    intro x
    have H:=london_compact_ground_approx_limit x
    exact (tendsto_const_nhds.sub (H.const_mul a)).pow 2
  have hLbd:∀n:ℕ,∀x:E,‖L n x‖≤2*(f x)^2+2*a^2*(londonHydrogenRaw x)^2:=by
    intro n x
    have H:=london_compact_ground_approx_bound n x
    have H0:|a*g n x|≤|a| *londonHydrogenRaw x:=by rw [abs_mul,abs_of_nonneg H.1];exact mul_le_mul_of_nonneg_left H.2 (abs_nonneg _)
    have HT:|h n x|≤|f x|+|a| *londonHydrogenRaw x:=by
      unfold h
      have H:=abs_add_le (f x) (-(a*g n x))
      rw [←sub_eq_add_neg,abs_neg] at H
      exact H.trans (add_le_add_left H0 _)
    have H2:=pow_le_pow_left₀ (abs_nonneg _) HT 2
    rw [sq_abs] at H2
    unfold L
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith only [H2,sq_nonneg (|f x| - |a| *londonHydrogenRaw x),sq_abs (f x),sq_abs a]
  have hLdi:Integrable (fun x:E=>2*(f x)^2+2*a^2*(londonHydrogenRaw x)^2) μ:=(hF2.const_mul 2).add (hRaw2.const_mul _)
  have hTL:=tendsto_integral_of_dominated_convergence _ hLmeas hLdi (fun n=>Eventually.of_forall (hLbd n)) (Eventually.of_forall hLlim)
  have hTLc:=tendsto_integral_of_dominated_convergence _
    (fun n=>(hLmeas n).mono_measure (Measure.restrict_le_self (s:=C)))
    (hLdi.mono_measure (Measure.restrict_le_self (s:=C)))
    (fun n=>Eventually.of_forall (hLbd n)) (Eventually.of_forall hLlim)
  have hMmeas(n:ℕ):AEStronglyMeasurable (M n) μ:=by
    unfold M londonGroundCovGradient
    exact (((london_atomic_gradient_actual (h n) (hHc n)).1.measurable.add ((hHc n).continuous.measurable.smul hAmeas)).norm.pow_const 2).aestronglyMeasurable
  have hMlim:∀ᵐx:E ∂μ,Tendsto (fun n:ℕ=>M n x) atTop (𝓝 (Min x)):=by
    filter_upwards [hAE] with x hx
    have hT:=london_compact_ground_cov_limit x hx
    have hh:Tendsto (fun n:ℕ=>A x-a•londonGroundCovGradient (g n) x) atTop (𝓝 (A x-a•(0:E))):=
      tendsto_const_nhds.sub (hT.const_smul a)
    have H:=hh.norm.pow 2
    simpa [M,Min,A,h,london_cov_sub_scalar f _ hf (hGc _) a x] using H
  have hMbd:∀n:ℕ,∀x:E,‖M n x‖≤2*Min x+200*a^2*(londonHydrogenRaw x)^2:=by
    intro n x
    have H:=london_compact_ground_cov_bound n x
    unfold M
    rw [show h n=(fun x:E=>f x-a*g n x) from rfl,london_cov_sub_scalar f (g n) hf (hGc n) a x]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have HB:‖a•londonGroundCovGradient (g n) x‖≤|a| *(10*londonHydrogenRaw x):=by
      rw [norm_smul,Real.norm_eq_abs];exact mul_le_mul_of_nonneg_left H (abs_nonneg _)
    have HH:=pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le (A x) (a•londonGroundCovGradient (g n) x)).trans (add_le_add_left HB _)) 2
    change ‖A x-a•londonGroundCovGradient (g n) x‖^2≤2*‖A x‖^2+200*a^2*(londonHydrogenRaw x)^2
    nlinarith only [HH,sq_nonneg (‖A x‖ - |a| *(10*londonHydrogenRaw x)),sq_abs a]
  have hMdi:Integrable (fun x:E=>2*Min x+200*a^2*(londonHydrogenRaw x)^2) μ:=(hAi.const_mul 2).add (hRaw2.const_mul _)
  have hTM:=tendsto_integral_of_dominated_convergence _ hMmeas hMdi (fun n=>Eventually.of_forall (hMbd n)) hMlim
  have hE(n:ℕ):(∫x:E,M n x ∂μ)=2*londonAtomicForm μ b (h n):=
    actual_london_ground_exact_square μ hDim b (h n) (hHc n) (lt_of_lt_of_le hT (le_max_left _ _)) (hHsupp n)
  have hEin:(∫x:E,Min x ∂μ)=2*londonAtomicForm μ b f:=actual_london_ground_exact_square μ hDim b f hf hT hSupp
  have hTE:Tendsto (fun n:ℕ=>londonAtomicForm μ b (h n)) atTop (𝓝 (londonAtomicForm μ b f)):=by
    have H:=hTM.div_const 2
    simp_rw [hE,hEin] at H
    simpa using H
  have H(n:ℕ):(∫x:E,L n x ∂(μ.restrict C))≤8*londonAtomicForm μ b (h n)+256/R^2*(∫x:E,L n x ∂μ):=
    actual_london_ground_mass_tightness μ hDim b (h n) (hHc n) (lt_of_lt_of_le hT (le_max_left _ _)) hR (hHsupp n)
  exact le_of_tendsto_of_tendsto hTLc ((hTE.const_mul 8).add (hTL.const_mul (256/R^2))) (Eventually.of_forall H)

/-- A genuine positive Coulomb spectral-form gap above the physical
hydrogen ground orbital, on arbitrary compact C¹ orbitals. No exact
3/8 excited-level value, atomic spectral theorem, or prior gap input.
The constant is deliberately nonsharp, sufficient for ionic penalties
and uniform neutral localization. -/
theorem actual_london_hydrogen_full_positive_gap
    (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E):
    ∃γ:ℝ,0<γ ∧ ∀(f:E→ℝ),ContDiff ℝ 1 f→∀T:ℝ,0<T→
      (∀x:E,T≤‖x‖→f x=0)→
      γ*((∫x:E,(f x)^2 ∂μ)-
        (∫x:E,f x*londonHydrogenRaw x ∂μ)^2/londonHydrogenMass μ)≤londonAtomicForm μ b f:=by
  let R:ℝ:=64
  let L:ℝ:=32*(2*R)^2*Real.exp (2*(2*R))
  let γ:ℝ:=1/(2*(L+8))
  have hL:0<L:=by unfold L R;positivity
  have hγ:0<γ:=by unfold γ;positivity
  have hMassPos:=actual_london_hydrogen_mass_pos μ hDim
  refine ⟨γ,hγ,?_⟩
  intro f hf T hT hSupp
  have hQ:=actual_london_ground_nonnegative μ hDim b f hf hT hSupp
  obtain ⟨a,hLocal⟩:=actual_london_ground_local_approx μ hDim b f hf (show 0<2*R by unfold R;norm_num) hT hSupp
  let D:=fun x:E=>(f x-a*londonHydrogenRaw x)^2
  let B:=closedBall (0:E) (2*R)
  let C:={x:E | 2*R≤‖x‖}
  have hLocal':(∫x in B,D x ∂μ)≤L*londonAtomicForm μ b f:=hLocal
  have hTail:(∫x in C,D x ∂μ)≤8*londonAtomicForm μ b f+256/R^2*(∫x:E,D x ∂μ):=
    actual_london_ground_difference_tightness μ hDim b f hf hT (by unfold R;norm_num) hSupp a
  have hF2:Integrable (fun x:E=>(f x)^2) μ:=(london_atomic_smooth_compact_integrable μ hDim b f hf hT hSupp).1
  have hRaw2:Integrable (fun x:E=>londonHydrogenRaw x^2) μ:=(actual_london_hydrogen_raw_mass μ hDim).1
  have hFi:MemLp f 2 μ:=(memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).2 hF2
  have hRawC:Continuous (londonHydrogenRaw:E→ℝ):=Real.continuous_exp.comp continuous_norm.neg
  have hRawLp:MemLp (londonHydrogenRaw:E→ℝ) 2 μ:=(memLp_two_iff_integrable_sq hRawC.aestronglyMeasurable).2 hRaw2
  have hCrossI:Integrable (fun x:E=>f x*londonHydrogenRaw x) μ:=hFi.integrable_mul hRawLp
  have hDI:Integrable D μ:=((hFi.sub (hRawLp.const_smul a)).integrable_sq)
  have hSplit:(∫x:E,D x ∂μ)≤(∫x in B,D x ∂μ)+(∫x in C,D x ∂μ):=by
    have H: (∫x in B,D x ∂μ)+(∫x in Bᶜ,D x ∂μ)=∫x:E,D x ∂μ:=integral_add_compl measurableSet_closedBall hDI
    rw [←H]
    apply add_le_add_left
    apply setIntegral_mono_set hDI.integrableOn (Eventually.of_forall (fun x=>sq_nonneg _))
    filter_upwards [] with x
    intro hx
    change x ∉ B at hx
    have H:¬‖x‖≤2*R:=by simpa [B,mem_closedBall,dist_zero_right] using hx
    exact (lt_of_not_ge H).le
  have hDM:0≤∫x:E,D x ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have hW: (∫x:E,D x ∂μ)≤2*(L+8)*londonAtomicForm μ b f:=by
    have H:256/R^2=1/16:=by unfold R;norm_num
    rw [H] at hTail
    nlinarith only [hSplit,hLocal',hTail,hDM,hQ,hL]
  let F:=∫x:E,f x*londonHydrogenRaw x ∂μ
  let m:=londonHydrogenMass μ
  have hDread:(∫x:E,D x ∂μ)=(∫x:E,(f x)^2 ∂μ)-2*a*F+a^2*m:=by
    unfold D
    simp_rw [show ∀x:E,(f x-a*londonHydrogenRaw x)^2=(f x)^2-(2*a)*(f x*londonHydrogenRaw x)+a^2*londonHydrogenRaw x^2 by intro x;ring]
    change (∫x:E,((fun x:E=>(f x)^2)-(fun x:E=>(2*a)*(f x*londonHydrogenRaw x))) x+a^2*londonHydrogenRaw x^2 ∂μ)=_
    rw [integral_add (hF2.sub (hCrossI.const_mul _)) (hRaw2.const_mul _)]
    simp only [Pi.sub_apply]
    rw [integral_sub hF2 (hCrossI.const_mul _),integral_const_mul,integral_const_mul,(actual_london_hydrogen_raw_mass μ hDim).2]
  have hProj:(∫x:E,(f x)^2 ∂μ)-F^2/m≤∫x:E,D x ∂μ:=by
    rw [hDread]
    have H:0≤m*(a-F/m)^2:=mul_nonneg hMassPos.le (sq_nonneg _)
    have hm:0<m:=hMassPos
    have H2:m*(a-F/m)^2=a^2*m-2*a*F+F^2/m:=by field_simp [hm.ne'];ring
    rw [H2] at H
    linarith
  have H:=mul_le_mul_of_nonneg_left (hProj.trans hW) hγ.le
  have HE:γ*(2*(L+8))=1:=by unfold γ;field_simp [show L+8≠0 by positivity]
  change γ*((∫x:E,(f x)^2 ∂μ)-F^2/m)≤_
  calc
    _≤_:=H
    _=_:=by rw [←mul_assoc,HE,one_mul]

#print axioms actual_london_ground_difference_tightness
#print axioms actual_london_hydrogen_full_positive_gap
end
end LondonLower
