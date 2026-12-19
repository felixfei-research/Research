import SemidiskAngularStart
import SemidiskPeak
noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory
open scoped Topology

theorem actual_inner_product_lower_from_angular {U : Point→ℝ} (hU : Continuous U)
    {k j g : ℝ} (hk : 0<k) (hj : 0<j) (hRoot : j1 j=0)
    (hFirst : ∀ t∈Ioo 0 j,0<j1 t)
    (hA : ∀ r∈Ioo (0:ℝ) (j/k),(Real.pi*g/k)*j1 (k*r)≤angularMoment U r) :
    2*normFactor k j*g/k ≤ ∫ z,U z*semidiskExtended k j z := by
  let S := Ioo (0:ℝ) (j/k)
  let M := normFactor k j
  have hM : 0<M := normFactor_pos hk hj (j0_nonzero_at_firstRoot hj hRoot hFirst)
  rw [sharp_overlap_polar hU hk hj hM.ne',le_div_iff₀ hM]
  change 2*M*g/k*M ≤ ∫ r in S,r*j1 (k*r)*angularMoment U r
  have hm : (∫ r in S,r*(j1 (k*r))^2) = j^2*(j0 j)^2/(2*k^2) := by
    unfold S
    rw [restrict_Ioo_eq_restrict_Ioc,← intervalIntegral.integral_of_le (div_nonneg hj.le hk.le),
      radial_norm_scaled hk hRoot]
  have hl (r) (hr : r∈S) : (Real.pi*g/k)*(r*(j1 (k*r))^2) ≤
      r*j1 (k*r)*angularMoment U r := by
    have hpos := hFirst (k*r) ⟨mul_pos hk hr.1,by
      have h := (lt_div_iff₀ hk).1 hr.2
      linarith only [h,mul_comm k r]⟩
    calc
      _ = r*j1 (k*r)*((Real.pi*g/k)*j1 (k*r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA _ hr) (mul_nonneg hr.1.le hpos.le)
  have hLeft : IntegrableOn (fun r=>(Real.pi*g/k)*(r*(j1 (k*r))^2)) S volume := by
    have hJ : Continuous (fun r : ℝ=>j1 (k*r)) :=
      j1_smooth.continuous.comp (continuous_const.mul continuous_id)
    have hh : Continuous (fun r=>(Real.pi*g/k)*(r*(j1 (k*r))^2)) :=
      continuous_const.mul (continuous_id.mul (hJ.pow 2))
    exact (hh.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hRight : IntegrableOn (fun r=>r*j1 (k*r)*angularMoment U r) S volume := by
    let G (p : Point) := p.1*j1 (k*p.1)*(U (p.1*Real.cos p.2,p.1*Real.sin p.2)*Real.sin p.2)
    have hJ : Continuous (fun p : Point=>j1 (k*p.1)) :=
      j1_smooth.continuous.comp (continuous_const.mul continuous_fst)
    have hX : Continuous (fun p : Point=>(p.1*Real.cos p.2,p.1*Real.sin p.2)) := by fun_prop
    have hc : Continuous G :=
      (continuous_fst.mul hJ).mul ((hU.comp hX).mul (Real.continuous_sin.comp continuous_snd))
    have hG : IntegrableOn G (S ×ˢ Ioo (0:ℝ) Real.pi) (volume.prod volume) :=
      (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hGp : Integrable G ((volume.restrict S).prod (volume.restrict (Ioo 0 Real.pi))) := by
      simpa only [Measure.prod_restrict,IntegrableOn] using hG
    refine hGp.integral_prod_left.congr ?_
    filter_upwards with r
    dsimp [G,angularMoment]
    rw [integral_const_mul]
  have hI := setIntegral_mono_on hLeft hRight measurableSet_Ioo hl
  rw [integral_const_mul,hm] at hI
  apply le_trans _ hI
  apply le_of_eq
  unfold M normFactor
  have hpi := Real.sq_sqrt Real.pi_pos.le
  rw [show 2*(Real.sqrt Real.pi*j*|j0 j|/(2*k))*g/k*(Real.sqrt Real.pi*j*|j0 j|/(2*k)) =
    (Real.sqrt Real.pi)^2 * g*j^2*|j0 j|^2/(2*k^3) by field_simp <;> ring]
  rw [hpi,sq_abs]
  field_simp

#print axioms actual_inner_product_lower_from_angular
end SemidiskModel
