import FrohlichActualFiniteScaleEnergy

noncomputable section
set_option maxHeartbeats 500000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace Interval
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {κ E:Type*}[Fintype κ][DecidableEq κ]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]

theorem actual_second_difference_scale_bound (u:(κ→PhysSpace)→E)(hu:ContDiff ℝ 1 u)(hc:HasCompactSupport u)
    (A:κ→PhysSpace):
    (∫⁻ t in Ioi 0,ENNReal.ofReal ((t⁻¹)^3*actualSecondDiffMass u A t))≤
      ENNReal.ofReal (4*Real.log 2*actualDirectionEnergy u A):=by
  let f:=fun t:ℝ=>ENNReal.ofReal ((t⁻¹)^3*actualSecondDiffMass u A t)
  let s:=fun n:ℕ=>Ioc ((n+1:ℝ)⁻¹) (2*(n+1:ℝ))
  have hmono:Monotone s:=by
    intro n m h
    apply Ioc_subset_Ioc
    · apply inv_anti₀
      · positivity
      · exact add_le_add_right (by exact_mod_cast h) 1
    · gcongr
  have hU:(⋃ n,s n)=Ioi (0:ℝ):=by
    ext t
    constructor
    · intro ht
      obtain ⟨n,hn⟩:=mem_iUnion.mp ht
      exact (show 0<((n+1:ℝ)⁻¹) by positivity).trans hn.1
    · intro ht
      obtain ⟨n,hn⟩:=exists_nat_gt (max t t⁻¹)
      have Ht:t<(n:ℝ):=(le_max_left _ _).trans_lt hn
      have Hi:t⁻¹<(n:ℝ):=(le_max_right _ _).trans_lt hn
      refine mem_iUnion.mpr ⟨n,?_,?_⟩
      · change ((n+1:ℝ)⁻¹)<t
        have H:0<(n+1:ℝ):=by positivity
        apply (inv_lt_comm₀ H ht).2
        linarith
      · change t≤2*(n+1:ℝ)
        linarith
  change (∫⁻ t in Ioi 0,f t)≤_
  rw [←hU,setLIntegral_iUnion_of_directed f hmono.directed_le]
  apply iSup_le
  intro n
  let a:ℝ:=(n+1:ℝ)⁻¹
  let b:ℝ:=2*(n+1:ℝ)
  have ha:0<a:=by unfold a;positivity
  have h1:1≤(n+1:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hab:2*a≤b:=by
    unfold a b
    have H:((n+1:ℝ)⁻¹)≤1:=(inv_le_one₀ (by positivity:(0:ℝ)<n+1)).2 h1
    linarith
  have hab':a≤b:=by linarith
  have hmain:=actual_second_difference_scale_finite u hu hc A a b ha hab
  -- establish integrability on this finite interval via the first-difference bound.
  let g:=fun t:ℝ=>(t⁻¹)^3*actualSecondDiffMass u A t
  let C:=actualDirectionEnergy u A
  have hg:Measurable g:=(measurable_id.inv.pow_const 3).mul (actual_second_diff_mass_measurable u hu.continuous hc A)
  have hdom:IntegrableOn (fun t:ℝ=>4*C*t⁻¹) (Ioc a b) volume:=
    ((continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht=>ne_of_gt (ha.trans_le ht.1)))).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi:IntegrableOn g (Ioc a b) volume:=by
    apply hdom.mono' hg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpos:0<t:=ha.trans ht.1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hpos.le) _) (second_diff_mass_nonneg u A t))]
    have hd:=actual_second_diff_mass_telescoping u hu.continuous hc A t
    have hd1:=actual_first_diff_energy_bound u hu hc A t
    have hd2:=first_diff_mass_nonneg u A (2*t)
    have H:=mul_le_mul_of_nonneg_left
      (show actualSecondDiffMass u A t≤4*(t^2*C) by unfold C;linarith [hd,hd1,hd2])
      (pow_nonneg (inv_nonneg.mpr hpos.le) 3)
    refine H.trans_eq ?_
    field_simp [hpos.ne'] <;> ring
  change (∫⁻ t in Ioc a b,ENNReal.ofReal (g t))≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (ha.trans ht.1).le) _) (second_diff_mass_nonneg u A t)),
    ←intervalIntegral.integral_of_le hab']
  exact ENNReal.ofReal_le_ofReal hmain

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_second_difference_scale_bound
