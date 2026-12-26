import NeutralFrohlichActualUnitRadialSplit

/-! The chosen radial short profile has literal zero integral, and
the complementary long field is genuinely square integrable.
No new unit-profile norm or mean premise is needed given a
differentiable fixed cutoff with bounded derivative. -/
noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace NeutralFrohlichGram

theorem actual_unit_radial_zero_mean (χ : ℝ→ℝ) (hχ:ContDiff ℝ 1 χ)
    (hcut:∀ t>(1/4:ℝ),χ t=0) :
    (∫ x,unitRadialShort χ x)=0 := by
  let f (r : ℝ) := coulombPrefactor*(χ (r^2)*(r^2)⁻¹+2*deriv χ (r^2))
  have hf (x : PhysSpace) : unitRadialShort χ x=f ‖x‖ := by
    unfold unitRadialShort f physicalCoulombField coulombPrefactor
    rw [sub_zero]
    ring
  simp_rw [hf]
  rw [integral_fun_norm_addHaar volume f]
  have hdim : Module.finrank ℝ PhysSpace=3 := by simp [PhysSpace]
  rw [hdim]
  let G (r : ℝ):=coulombPrefactor*r*χ (r^2)
  have hG : ContDiff ℝ 1 G := by unfold G;fun_prop
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1)) ?_
    intro x hx
    by_contra hn
    have hh : (1/4:ℝ)<x^2 := by
      by_cases hh: x< -1
      · nlinarith only [hh,sq_nonneg (x+1)]
      · have hx':1<x := by
          by_contra! hh'
          exact hn ⟨by linarith,hh'⟩
        nlinarith only [hx',sq_nonneg (x-1)]
    exact hx (by unfold G;rw [hcut _ hh,mul_zero])
  have hD (r : ℝ) (hr:0<r) :
      (r^(3-1:ℕ)) • f r=deriv G r := by
    have h := ((hχ.differentiable le_rfl (r^2)).hasDerivAt.comp r ((hasDerivAt_id r).pow 2))
    have hg := (((hasDerivAt_id r).const_mul coulombPrefactor).mul h)
    unfold G
    have hg' : HasDerivAt (fun r => coulombPrefactor*r*χ (r^2)) _ r := hg
    rw [hg'.deriv]
    unfold f
    simp only [smul_eq_mul,Function.comp_apply,id_eq,Nat.reduceSub, Nat.cast_ofNat,pow_one,Pi.pow_apply]
    field_simp [hr.ne']
  have he : (∫ y : ℝ in Ioi 0,y^(3-1:ℕ) • f y)=∫ y in Ioi (0:ℝ),deriv G y := by
    apply setIntegral_congr_fun measurableSet_Ioi
    exact hD
  rw [he,HasCompactSupport.integral_Ioi_deriv_eq hG hGc 0]
  simp [G]

theorem actual_unit_radial_long_sq_integrable (χ : ℝ→ℝ) (hχ:ContDiff ℝ 1 χ)
    (hcut0:∀ t<(1/16:ℝ),χ t=1) (hcut1:∀ t>(1/4:ℝ),χ t=0) (hχb:∀ t,|χ t|≤1)
    (D : ℝ) (hD:0≤D) (hDb:∀ t,|deriv χ t|≤D) :
    Integrable (fun x=>‖unitRadialLong χ x‖^2) volume := by
  let K:=Metric.closedBall (0:PhysSpace) 1
  let C:=coulombPrefactor*(128+2*D)
  have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hC : 0≤C := by unfold C coulombPrefactor;positivity
  have hm := (unit_radial_long_measurable χ hχ).norm.pow_const 2
  have h1 : IntegrableOn (fun x=>‖unitRadialLong χ x‖^2) K volume := by
    have hG : IntegrableOn (fun _ : PhysSpace=>C^2) K volume :=
      integrableOn_const ((IsCompact.measure_lt_top (μ:=volume) (isCompact_closedBall (0:PhysSpace) 1)).ne)
    apply hG.mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (unit_radial_long_bounded χ hcut0 hχb D hD hDb x) 2
  have h2 : IntegrableOn (fun x=>‖unitRadialLong χ x‖^2) Kᶜ volume := by
    have hT := (physical_radial_tail_square_integrable 1 (by norm_num)).const_mul (coulombPrefactor^2)
    rw [←integrable_indicator_iff hKm.compl]
    apply hT.congr
    exact Eventually.of_forall fun x=>by
      dsimp only
      by_cases hx:x∈Kᶜ
      · have hh:1<‖x‖ := lt_of_not_ge (fun hn=>hx (by simpa [K,Metric.mem_closedBall,dist_zero_right] using hn))
        rw [indicator_of_mem hx,indicator_of_mem (show ‖x‖∈Ioi (1:ℝ) from hh)]
        unfold unitRadialLong
        rw [unit_radial_short_exterior_zero χ hcut1 x hh.le,sub_zero]
        simp [physicalCoulombField,coulombPrefactor,Real.norm_eq_abs,mul_pow]
      · have hh:‖x‖≤1:=by
          have he:x∈K:=by simpa using hx
          simpa [K,Metric.mem_closedBall,dist_zero_right] using he
        rw [indicator_of_notMem hx,indicator_of_notMem (show ‖x‖∉Ioi (1:ℝ) from not_lt_of_ge hh),mul_zero]
  rw [←integrableOn_univ,←union_compl_self K,integrableOn_union]
  exact ⟨h1,h2⟩

end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.actual_unit_radial_zero_mean
#print axioms NeutralFrohlichGram.actual_unit_radial_long_sq_integrable
