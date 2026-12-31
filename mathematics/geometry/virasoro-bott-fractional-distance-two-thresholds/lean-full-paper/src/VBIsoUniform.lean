import VBIsoVelocity
open Set Function Filter MeasureTheory
open scoped BigOperators ENNReal Topology ContDiff
noncomputable section
namespace VirasoroFull
open VirasoroDistance

theorem vb_iso_uniform (f : SmoothLift) (hpos : ∀ x,0<vbDisp f x) :
    ∃ m C : ℝ,0<m ∧ 1≤C ∧
      ∀ t (ht : t∈Icc (0:ℝ) 1) x,
        m≤vbIsoVelocity f t ht x ∧ |vbIsoVelocity f t ht x|≤C ∧
        |deriv (vbIsoVelocity f t ht) x|≤C ∧ |deriv (deriv (vbIsoVelocity f t ht)) x|≤C := by
  let D := vbDisp f
  have hs : ContDiff ℝ ∞ D := vb_disp_smooth f
  have hj : ContDiff ℝ ∞ (deriv D) := (contDiff_infty_iff_deriv.mp hs).2
  have hp : Periodic D turn := vb_disp_periodic f
  have hjp := vb_real_deriv_periodic (hs.differentiable (by simp)) hp
  have hjjp := vb_real_deriv_periodic (hj.differentiable (by simp)) hjp
  obtain ⟨a,ha,hA⟩ := vb_periodic_pos_lower hs.continuous hp hpos
  obtain ⟨b,hb,hB⟩ := vb_periodic_pos_lower f.jac_cont f.jac_periodic f.jacPos
  obtain ⟨C0,hC0,h0⟩ := vb_periodic_bound hs.continuous hp
  obtain ⟨C1,hC1,h1⟩ := vb_periodic_bound hj.continuous hjp
  obtain ⟨C2,hC2,h2⟩ := vb_periodic_bound (hj.continuous_deriv (by simp)) hjjp
  let m := min a (min 1 b)
  have hm : 0<m := by dsimp [m]; positivity
  have hm1 : m≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hmb : m≤b := (min_le_right _ _).trans (min_le_right _ _)
  let C := max 1 (max C0 (max (C1/m) (C2/m^3)))
  have hC : 1≤C := le_max_left _ _
  refine ⟨m,C,hm,hC,?_⟩
  intro t ht x
  let g := vbIsoLift f t ht
  let y := g.inv x
  have hJ : m≤deriv g.f y := by
    change m≤deriv (vbMixFun SmoothLift.idLift f t) y
    rw [(vb_mix_deriv SmoothLift.idLift f t y).deriv]
    change _≤(1-t)*deriv id y+t*deriv f.f y
    rw [deriv_id]
    have H0 := mul_le_mul_of_nonneg_left hm1 (sub_nonneg.mpr ht.2)
    have H1 := mul_le_mul_of_nonneg_left (hmb.trans (hB y)) ht.1
    linarith
  have hJp : 0<deriv g.f y := g.jacPos y
  refine ⟨(min_le_left _ _).trans (hA _),(h0 _).trans ((le_max_left _ _).trans (le_max_right _ _)),?_,?_⟩
  · rw [vb_iso_velocity_deriv,abs_div,abs_of_pos hJp]
    change |deriv D y|/deriv g.f y≤C
    apply (div_le_div_of_nonneg_right (h1 y) hJp.le).trans
    exact (div_le_div_of_nonneg_left (by linarith : 0≤C1) hm hJ).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · rw [vb_iso_velocity_second,abs_div,abs_of_pos (pow_pos hJp _)]
    change |deriv (deriv D) y|/(deriv g.f y)^3≤C
    apply (div_le_div_of_nonneg_right (h2 y) (pow_nonneg hJp.le _)).trans
    exact (div_le_div_of_nonneg_left (by linarith : 0≤C2) (pow_pos hm _) (pow_le_pow_left₀ hm.le hJ _)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

#print axioms vb_iso_uniform
end VirasoroFull
