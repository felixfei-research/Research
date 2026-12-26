import ChasmanActualMatchedJets
import Mathlib.MeasureTheory.Function.L2Space

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 2500000

/-- A measurable essentially bounded real coordinate field. -/
def PlateBounded {X:Type*} [MeasurableSpace X] (μ:Measure X) (f:X→ℝ) : Prop :=
  AEStronglyMeasurable f μ ∧ ∃ C:ℝ,0≤C ∧ ∀ᵐ x ∂μ, ‖f x‖≤C

namespace PlateBounded
variable {X:Type*} [MeasurableSpace X] {μ:Measure X} {f g:X→ℝ}
theorem const (a:ℝ) : PlateBounded μ (fun _ => a) :=
  ⟨aestronglyMeasurable_const,‖a‖,norm_nonneg _,Eventually.of_forall (fun _ => le_rfl)⟩
theorem congr (hf:PlateBounded μ f) (h:f =ᵐ[μ] g) : PlateBounded μ g := by
  obtain ⟨hm,C,hC,hb⟩:=hf
  refine ⟨hm.congr h,C,hC,?_⟩
  filter_upwards [hb,h] with x hbx hxe
  simpa only [←hxe] using hbx
theorem add (hf:PlateBounded μ f) (hg:PlateBounded μ g) : PlateBounded μ (fun x => f x+g x) := by
  obtain ⟨hm,C,hC,hb⟩:=hf
  obtain ⟨hn,D,hD,hb'⟩:=hg
  refine ⟨hm.add hn,C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hb,hb'] with x hxf hxg
  exact (norm_add_le _ _).trans (add_le_add hxf hxg)
theorem sub (hf:PlateBounded μ f) (hg:PlateBounded μ g) : PlateBounded μ (fun x => f x-g x) := by
  obtain ⟨hm,C,hC,hb⟩:=hf
  obtain ⟨hn,D,hD,hb'⟩:=hg
  refine ⟨hm.sub hn,C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hb,hb'] with x hxf hxg
  exact (norm_sub_le _ _).trans (add_le_add hxf hxg)
theorem mul (hf:PlateBounded μ f) (hg:PlateBounded μ g) : PlateBounded μ (fun x => f x*g x) := by
  obtain ⟨hm,C,hC,hb⟩:=hf
  obtain ⟨hn,D,hD,hb'⟩:=hg
  refine ⟨hm.mul hn,C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [hb,hb'] with x hxf hxg
  rw [norm_mul]
  exact mul_le_mul hxf hxg (norm_nonneg _) hC
theorem sq (hf:PlateBounded μ f) : PlateBounded μ (fun x => (f x)^2) := by
  simpa only [pow_two] using hf.mul hf
theorem sum {ι:Type*} (t:Finset ι) (F:ι→X→ℝ) (hF:∀ i∈t,PlateBounded μ (F i)) :
    PlateBounded μ (fun x => ∑ i∈t,F i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (PlateBounded.const (μ:=μ) 0)
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).add (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))
theorem integrable [IsFiniteMeasure μ] (hf:PlateBounded μ f) : Integrable f μ := by
  obtain ⟨hm,C,_,hC⟩:=hf
  exact (integrable_const C).mono' hm hC
/-- Actual a.e. strongly measurable bounded field is genuinely L²,
not merely its square integrable. -/
theorem memLp_two [IsFiniteMeasure μ] (hf:PlateBounded μ f) : MemLp f 2 μ := by
  obtain ⟨hm,C,_,hC⟩:=hf
  exact MemLp.of_bound hm C hC
end PlateBounded

/-- Actual profile evaluations on the physical positive-radius support are
bounded when the interior branch (or its continuous replacement at the
null origin) and exterior branch are continuous on their compact intervals. -/
theorem actual_bounded_profile_eval {d:ℕ} (μ:Measure (Fin d→ℝ)) (y:Fin d→ℝ)
    {R:ℝ} (hR:1≤R)
    (hsupp:∀ᵐ x ∂μ,0<actualRadius (x-y) ∧ actualRadius (x-y)≤R)
    (f L U:ℝ→ℝ) (hL:ContinuousOn L (Icc 0 1)) (hU:ContinuousOn U (Icc 1 R))
    (heL:∀ r∈Ioc (0:ℝ) 1,f r=L r) (heU:∀ r∈Ioc (1:ℝ) R,f r=U r) :
    PlateBounded μ (fun x => f (actualRadius (x-y))) := by
  let r : (Fin d→ℝ)→ℝ := fun x=>actualRadius (x-y)
  have hr : Continuous r:=actual_radius_continuous.comp (continuous_id.sub continuous_const)
  let l : (Fin d→ℝ)→ℝ := fun x=>L (max 0 (min 1 (r x)))
  let u : (Fin d→ℝ)→ℝ := fun x=>U (max 1 (min R (r x)))
  have hl : Continuous l := hL.comp_continuous (continuous_const.max (continuous_const.min hr))
    (fun x => ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩)
  have hu : Continuous u := hU.comp_continuous (continuous_const.max (continuous_const.min hr))
    (fun x => ⟨le_max_left _ _,max_le hR (min_le_left _ _)⟩)
  let g:= ({x|r x≤1}:Set (Fin d→ℝ)).piecewise l u
  have hg : Measurable g := hl.measurable.piecewise (measurableSet_le hr.measurable measurable_const) hu.measurable
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨D,hD⟩:=isCompact_Icc.exists_bound_of_continuousOn hU
  have hEq : g =ᵐ[μ] (fun x => f (r x)) := by
    filter_upwards [hsupp] with x hx
    change 0<r x ∧ r x≤R at hx
    by_cases hh:r x≤1
    · simp [g, l,hh,min_eq_right hh,max_eq_right hx.1.le,heL _ ⟨hx.1,hh⟩]
    · have H:1<r x:=lt_of_not_ge hh
      simp [g,u,hh,min_eq_right hx.2,max_eq_right H.le,heU _ ⟨H,hx.2⟩]
  refine ⟨hg.aestronglyMeasurable.congr hEq,max 0 (max C D),le_max_left _ _,?_⟩
  filter_upwards [hsupp] with x hx
  change ‖f (r x)‖≤_
  change 0<r x ∧ r x≤R at hx
  by_cases hh:r x≤1
  · rw [heL _ ⟨hx.1,hh⟩]
    exact (hC _ ⟨hx.1.le,hh⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have H:1<r x:=lt_of_not_ge hh
    rw [heU _ ⟨H,hx.2⟩]
    exact (hD _ ⟨H.le,hx.2⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

namespace ActualRegularBesselMode
variable {d:ℕ} {s τ c CJ CI:ℝ} (M:ActualRegularBesselMode d s τ c CJ CI)

/-- The full radial list is actually bounded all the way to radius zero.
The Bessel ODE supplies the second-derivative replacement at that null point. -/
theorem actual_bounded_radial_profiles (μ:Measure (Fin d→ℝ)) (y:Fin d→ℝ)
    {R:ℝ} (hR:1≤R)
    (hsupp:∀ᵐ x ∂μ,0<actualRadius (x-y) ∧ actualRadius (x-y)≤R):
    PlateBounded μ (fun x => M.extρ (actualRadius (x-y))) ∧
    PlateBounded μ (fun x => M.extA (actualRadius (x-y))) ∧
    PlateBounded μ (fun x => M.extQ (actualRadius (x-y))) ∧
    PlateBounded μ (fun x => M.extP (actualRadius (x-y))) := by
  have hρ:ContinuousOn M.ρ (Icc 0 1):=fun r hr=>(M.actual_profile_derivatives hr).1.continuousAt.continuousWithinAt
  have hA:ContinuousOn M.A (Icc 0 1):=fun r hr=>(M.actual_profile_derivatives hr).2.continuousAt.continuousWithinAt
  have hq:ContinuousOn M.q (Icc 0 1):=by
    have H:=M.Jqcont.add (continuousOn_const.mul M.Iqcont : ContinuousOn (fun r => M.γ*radialQ M.I M.Id r) (Icc 0 1))
    exact H.congr (fun r _ => M.actual_q_split r)
  have hh:ContinuousOn M.h (Icc 0 1):=by
    unfold h
    have hJ:ContinuousOn M.J (Icc 0 1):=fun r hr=>(M.Jder r hr).continuousAt.continuousWithinAt
    have hI:ContinuousOn M.I (Icc 0 1):=fun r hr=>(M.Ider r hr).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul hJ).sub (continuousOn_const.mul hI)
  have hP:ContinuousOn (fun r => ((d:ℝ)-1)*M.q r-M.h r) (Icc 0 1):=(continuousOn_const.mul hq).sub hh
  have hρo:ContinuousOn M.outsideρ (Icc 1 R):=fun r hr=>(M.actual_outside_derivatives (lt_of_lt_of_le zero_lt_one hr.1)).1.continuousAt.continuousWithinAt
  have hAo:ContinuousOn M.outsideA (Icc 1 R):=fun r hr=>(M.actual_outside_derivatives (lt_of_lt_of_le zero_lt_one hr.1)).2.continuousAt.continuousWithinAt
  have hqo:ContinuousOn (radialQ M.outsideρ M.outsideA) (Icc 1 R):=by
    unfold radialQ radialB
    exact ((hρo.div continuousOn_id (fun r hr => (lt_of_lt_of_le zero_lt_one hr.1).ne')).sub hAo).div continuousOn_id
       (fun r hr => (lt_of_lt_of_le zero_lt_one hr.1).ne')
  have hPo:ContinuousOn M.outsideP (Icc 1 R):=by
    unfold outsideP
    split_ifs with hc
    · unfold posQ positiveFactor
      intro r hr
      have hn:r≠0:=(lt_of_lt_of_le zero_lt_one hr.1).ne'
      have he : ContinuousAt (fun t:ℝ=>Real.exp ((-c-1)*Real.log t)) r :=
        Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (Real.continuousAt_log hn))
      have hh : ContinuousAt (fun t:ℝ=>c*(M.q 1*Real.exp ((-c-1)*Real.log t)/t)) r :=
        continuousAt_const.mul ((continuousAt_const.mul he).div continuousAt_id hn)
      exact hh.continuousWithinAt
    · unfold negPr negAr posPow
      intro r hr
      have hn:r≠0:=(lt_of_lt_of_le zero_lt_one hr.1).ne'
      have he : ContinuousAt (fun t:ℝ=>Real.exp (-M.negK*Real.log t)) r :=
        Real.continuous_exp.continuousAt.comp (continuousAt_const.mul (Real.continuousAt_log hn))
      have hh : ContinuousAt (fun t:ℝ=> -M.negK*(M.A 1*Real.exp (-M.negK*Real.log t))/t) r :=
        (continuousAt_const.mul (continuousAt_const.mul he)).div continuousAt_id hn
      exact hh.continuousWithinAt
  refine ⟨actual_bounded_profile_eval μ y hR hsupp M.extρ M.ρ M.outsideρ hρ hρo ?_ ?_,
    actual_bounded_profile_eval μ y hR hsupp M.extA M.A M.outsideA hA hAo ?_ ?_,
    actual_bounded_profile_eval μ y hR hsupp M.extQ M.q (radialQ M.outsideρ M.outsideA) hq hqo ?_ ?_,
    actual_bounded_profile_eval μ y hR hsupp M.extP (fun r => ((d:ℝ)-1)*M.q r-M.h r) M.outsideP hP hPo ?_ ?_⟩
  · intro r hr;exact (M.actual_extended_inside hr.2).1
  · intro r hr;simp [extρ,outsideρ,not_le.mpr hr.1]
  · intro r hr;exact (M.actual_extended_inside hr.2).2.1
  · intro r hr;simp [extA,outsideA,not_le.mpr hr.1]
  · intro r hr;simp [extQ,q,radialQ,radialB,extρ,extA,hr.2]
  · intro r hr;simp [extQ,radialQ,radialB,extρ,extA,outsideρ,outsideA,not_le.mpr hr.1]
  · intro r hr;rw [(M.actual_extended_inside hr.2).2.2.1];exact M.actual_profile_ODE hr
  · intro r hr;simp [extP,outsideP,not_le.mpr hr.1]

end ActualRegularBesselMode
#print axioms ActualRegularBesselMode.actual_bounded_radial_profiles
end
end ChasmanFreePlate
