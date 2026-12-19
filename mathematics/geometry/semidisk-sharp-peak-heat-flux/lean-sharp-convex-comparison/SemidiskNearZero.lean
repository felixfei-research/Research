import SemidiskChart
noncomputable section
namespace SemidiskModel
open Set Filter MeasureTheory Metric
open scoped Topology NNReal

theorem angularMoment_lipschitz {C : ℝ≥0} {U : Point→ℝ} (hU : LipschitzWith C U) :
    LipschitzWith (C*⟨Real.pi,Real.pi_pos.le⟩) (angularMoment U) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  let F (r θ : ℝ) := valuePolar U r θ*Real.sin θ
  let S := Ioo (0:ℝ) Real.pi
  have hUC := hU.continuous
  have hCont x : Continuous (F x) := by unfold F valuePolar; fun_prop
  have hInt x : IntegrableOn (F x) S volume :=
    ((hCont x).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hB θ : |F a θ-F b θ|≤(C:ℝ)*|a-b| := by
    unfold F
    rw [← sub_mul,abs_mul]
    calc
      _ ≤ |valuePolar U a θ-valuePolar U b θ| *1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _)
      _ = dist (valuePolar U a θ) (valuePolar U b θ) := by rw [mul_one,Real.dist_eq]
      _ ≤ C*dist (a*Real.cos θ,a*Real.sin θ) (b*Real.cos θ,b*Real.sin θ) := hU.dist_le_mul _ _
      _ ≤ C*|a-b| := by
        apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
        rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
        constructor
        · rw [← sub_mul,abs_mul]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)).trans_eq (mul_one _)
        · rw [← sub_mul,abs_mul]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg _)).trans_eq (mul_one _)
  rw [Real.dist_eq,Real.dist_eq]
  change |(∫ θ in S,F a θ) - ∫ θ in S,F b θ|≤_
  rw [← integral_sub (hInt a) (hInt b)]
  calc
    _ ≤ ∫ θ in S,|(F a-F b) θ| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in S,(C:ℝ)*|a-b| :=
      setIntegral_mono_on ((hInt a).sub (hInt b)).abs
        (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo (fun θ _=>hB θ)
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul]
      change (volume (Ioo (0:ℝ) Real.pi)).toReal * ((C:ℝ)*|a-b|) = _
      rw [Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal Real.pi_pos.le]
      simp only [NNReal.coe_mul,NNReal.coe_mk]
      ring

theorem actual_wronskian_small_origin
    (U : Point→ℝ) {C : ℝ≥0} (hU : LipschitzWith C U) (U0 : U (0,0)=0)
    (Dr : ℝ→ℝ→ℝ) {k j : ℝ} (hk : 0<k) (hj : 0<j)
    (hAr : ∀ᵐ r ∂(volume.restrict (Ioo (0:ℝ) (j/k))),
      HasDerivAt (angularMoment U) (radialDerivativeMoment Dr r) r) :
    ∀ ε>0,∃ δ>0,δ<j/k ∧ ∀ᵐ r ∂(volume.restrict (Ioo (0:ℝ) δ)),
      |angularW (angularMoment U) (scaledJ k) (radialDerivativeMoment Dr) (scaledJ₁ k) r|≤ε := by
  intro ε hε
  let B := (C:ℝ)*Real.pi
  have hB : 0≤B := by unfold B; positivity
  let D := k*B
  have hD : 0≤D := by unfold D; positivity
  let δ := min (j/k/2) (min 1 (ε/(1+D)))
  have hδ : 0<δ := by unfold δ; positivity
  have hdj : δ<j/k := by
    have h0 : 0<j/k := div_pos hj hk
    exact (show δ≤(j/k)/2 from min_le_left _ _).trans_lt (by linarith only [h0])
  refine ⟨δ,hδ,hdj,?_⟩
  have hsub : Ioo (0:ℝ) δ ⊆ Ioo 0 (j/k) := fun r hr=>⟨hr.1,hr.2.trans hdj⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hAr,ae_restrict_mem measurableSet_Ioo] with r hAr hr
  have hLip := angularMoment_lipschitz hU
  have h0 : angularMoment U 0=0 := by simp [angularMoment,U0]
  have ha : |angularMoment U r|≤B*r := by
    have h := hLip.dist_le_mul r 0
    simpa only [Real.dist_eq,h0,sub_zero,abs_of_pos hr.1,B,NNReal.coe_mul] using h
  have hap : |radialDerivativeMoment Dr r|≤B := by
    simpa only [Real.norm_eq_abs,B,NNReal.coe_mul] using hAr.le_of_lipschitz hLip
  have hjr := j1_abs_le_half_mul (mul_nonneg hk.le hr.1.le)
  have hjp : |scaledJ₁ k r|≤k/2 := by
    unfold scaledJ₁
    rw [abs_mul,abs_of_pos hk]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (j1p_abs_le_half _) hk.le
  have hfj : |angularW (angularMoment U) (scaledJ k) (radialDerivativeMoment Dr) (scaledJ₁ k) r|≤D*r^2 := by
    unfold angularW
    rw [abs_mul,abs_of_pos hr.1]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hr.1.le).trans
    rw [abs_mul,abs_mul]
    calc
      _ ≤ r*((k*r/2)*B+(k/2)*(B*r)) := by
        apply mul_le_mul_of_nonneg_left _ hr.1.le
        exact add_le_add (mul_le_mul hjr hap (abs_nonneg _) (div_nonneg (mul_nonneg hk.le hr.1.le) (by norm_num)))
          (mul_le_mul hjp ha (abs_nonneg _) (div_nonneg hk.le (by norm_num)))
      _ = D*r^2 := by unfold D; ring
  have hr1 : r≤1 := hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrε : r≤ε/(1+D) := hr.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine hfj.trans ?_
  have hCoeff := (le_div_iff₀ (show 0<1+D by positivity)).1 hrε
  nlinarith [mul_nonneg hD (show 0≤r-r^2 by nlinarith [mul_nonneg hr.1.le (sub_nonneg.2 hr1)])]

#print axioms actual_wronskian_small_origin
end SemidiskModel
