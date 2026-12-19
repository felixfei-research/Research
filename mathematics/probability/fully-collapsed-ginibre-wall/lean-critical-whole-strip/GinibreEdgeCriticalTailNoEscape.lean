import GinibreEdgeCriticalTailMeasures

open MeasureTheory Filter Set
open scoped ENNReal Topology Real
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 3300000

lemma edgeCritical_error_times_gaussian_small (s ε : ℝ) (hε : 0 < ε)
    (H : EdgeHermiteStripInput (s-1)) :
    ∀ᶠ n in (atTop : Filter ℕ),
      edgeCriticalGaussian n (Ici 0)*edgeCriticalErrorMeasure n (Ioi s) ≤ ENNReal.ofReal ε := by
  obtain ⟨B,hB,htrace⟩ := H.traceBound
  obtain ⟨C,hC,henergy⟩ := edgeCritical_integrated_eval_defect s
  let c := edgeCriticalTailC/(Real.sqrt 2)^2
  have hc := edgeCriticalTailC_pos
  let α := c*(Real.sqrt Real.pi/2)*C*B
  have hN : Tendsto bulkN atTop atTop := by
    unfold bulkN
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hconv : Tendsto (fun n : ℕ => α*(bulkN n)^(-(1/6:ℝ))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp hN).const_mul α)
  filter_upwards [htrace,hconv.eventually (Iio_mem_nhds hε)] with n hn hsmall
  have hE : Integrable (edgeCriticalErrorDiag n) := by
    unfold edgeCriticalErrorDiag
    simp_rw [edgeCritical_eval_defect_sq]
    exact integrable_finset_sum _ (fun j _ => edgeCritical_real_mode_defect_integrable n j)
  have hP : Integrable (fun v => (edgeProjectionKernel n v v).re) := by
    simp_rw [edgeCritical_eval_diag_mode_sum]
    exact integrable_finset_sum _ (fun j _ => edgeCritical_real_mode_sq_integrable n j)
  have hEn : ∀ v, 0 ≤ edgeCriticalErrorDiag n v := by intro; unfold edgeCriticalErrorDiag; positivity
  have hPn : ∀ v, 0 ≤ (edgeProjectionKernel n v v).re := by intro; rw [edgeRawEval_diag]; positivity
  have htrace' : (∫ v in Ioi (s-1), (edgeProjectionKernel n v v).re) ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).1
    rw [ofReal_integral_eq_lintegral_ofReal hP.integrableOn (Eventually.of_forall hPn)]
    exact ((withDensity_apply _ measurableSet_Ioi).symm.le).trans
      ((measure_mono (Ioi_subset_Ici_self)).trans hn)
  have hQ : (∫ v in Ioi s, edgeCriticalErrorDiag n v) ≤ C*(edgeDen n)⁻¹*B :=
    (henergy n).trans (mul_le_mul_of_nonneg_left htrace' (mul_nonneg hC (inv_nonneg.mpr (edgeDen_pos n).le)))
  rw [edgeCritical_gaussian_mass,edgeCriticalErrorMeasure,
    withDensity_apply _ measurableSet_Ioi,
    ←ofReal_integral_eq_lintegral_ofReal hE.integrableOn (Eventually.of_forall hEn),
    ←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hJ : (edgeDen n)⁻¹*(Real.sqrt (Real.pi/(1/bulkN n))/2) =
      (Real.sqrt Real.pi/2)*(bulkN n)^(-(1/6:ℝ)) := by
    unfold edgeDen
    rw [show Real.pi/(1/bulkN n) = Real.pi*bulkN n by field_simp [(bulkN_pos n).ne'],
      Real.sqrt_mul Real.pi_pos.le,Real.sqrt_eq_rpow (bulkN n)]
    have h := Real.rpow_sub (bulkN_pos n) (1/2:ℝ) (2/3:ℝ)
    rw [show (1/2:ℝ)-2/3 = -(1/6:ℝ) by norm_num] at h
    rw [h,div_eq_mul_inv]
    ring
  refine (mul_le_mul_of_nonneg_left hQ (by positivity)).trans ?_
  change (c*(Real.sqrt (Real.pi/(1/bulkN n))/2))*(C*(edgeDen n)⁻¹*B) ≤ ε
  calc
    _ = (c*C*B)*((edgeDen n)⁻¹*(Real.sqrt (Real.pi/(1/bulkN n))/2)) := by ring
    _ = α*(bulkN n)^(-(1/6:ℝ)) := by rw [hJ]; unfold α; ring
    _ ≤ _ := hsmall.le

lemma edgeCritical_error_Ici (n : ℕ) (s : ℝ) :
    edgeCriticalErrorMeasure n (Ici s) = edgeCriticalErrorMeasure n (Ioi s) := by
  unfold edgeCriticalErrorMeasure
  rw [withDensity_apply _ measurableSet_Ici,withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_congr_set (Ioi_ae_eq_Ici.symm : (Ici s : Set ℝ) =ᵐ[volume] Ioi s)]

theorem edgeCritical_diag_noescape (s ε : ℝ) (hε : 0 < ε)
    (H : EdgeHermiteStripInput (s-1)) :
    ∃ U ≥ 0, ∃ V ≥ s, ∀ᶠ n in (atTop : Filter ℕ),
      edgeDiagMeasure n (Real.sqrt 2) (edgeStrip s \ edgeStripWindow s U V) ≤ ENNReal.ofReal ε := by
  let a := Real.sqrt 2
  let c := edgeCriticalTailC*(2*a)⁻¹
  let b := -2*a
  have ha : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hCc := edgeCriticalTailC_pos
  have hc : 0 < c := by unfold c; positivity
  have hb : b < 0 := by unfold b; linarith
  obtain ⟨B,hB,htrace⟩ := H.traceBound
  have hnorm : Tendsto (fun U : ℝ => c*Real.exp (b*U)*B) atTop (𝓝 0) := by
    have hf : Tendsto (fun U : ℝ => b*U) atTop atBot := by
      have hi : Tendsto (fun U : ℝ => (-b)*U) atTop atTop :=
        tendsto_id.const_mul_atTop (neg_pos.2 hb)
      simpa [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp hi
    simpa using (((Real.tendsto_exp_atBot.comp hf).const_mul c).mul_const B)
  obtain ⟨U,hUc,hU⟩ := ((hnorm.eventually (Iio_mem_nhds (show 0 < ε/4 by positivity))).and
    (eventually_ge_atTop (0:ℝ))).exists
  obtain ⟨V',hV',hVt⟩ := H.traceTail (ε/(4*c)) (by positivity)
  let V := max s V'
  have hV : s ≤ V := le_max_left _ _
  refine ⟨U,hU,V,hV,?_⟩
  filter_upwards [htrace,hVt,edgeCritical_error_times_gaussian_small s (ε/4) (by positivity) H]
    with n hn hnv herror
  have hset : edgeStrip s \ edgeStripWindow s U V ⊆
      (Ioi U ×ˢ Ici s) ∪ (Ici 0 ×ˢ Ioi V) := by
    rintro x ⟨hx,hout⟩
    have h0 : 0 ≤ x.1 := hx.1
    have hs : s ≤ x.2 := hx.2
    by_cases hu : U < x.1
    · exact Or.inl ⟨hu,hs⟩
    · have hv : V < x.2 := by
        by_contra hv
        push_neg at hv
        exact hout ⟨⟨h0,le_of_not_gt hu⟩,⟨hs,hv⟩⟩
      exact Or.inr ⟨h0,hv⟩
  have hUsub : Ioi U ⊆ Ici (0:ℝ) := fun _ hx => hU.trans (le_of_lt hx)
  have hSsub : Ici s ⊆ Ici (s-1) := Ici_subset_Ici.2 (by linarith)
  have hVsub : Ioi V ⊆ Ioi s := Ioi_subset_Ioi hV
  have hVV' : Ioi V ⊆ Ioi V' := Ioi_subset_Ioi (le_max_right _ _)
  have hJ1 : edgeCriticalNormal (Ioi U) * edgeUnmarkedDiagMeasure n (Ici s) ≤
      ENNReal.ofReal (ε/4) := by
    refine (mul_le_mul_left' ((measure_mono hSsub).trans hn) _).trans ?_
    rw [edgeCritical_normal_tail]
    change ENNReal.ofReal (c*Real.exp (b*U))*ENNReal.ofReal B ≤ _
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hUc.le
  have hJ2 : edgeCriticalNormal (Ici 0) * edgeUnmarkedDiagMeasure n (Ioi V) ≤
      ENNReal.ofReal (ε/4) := by
    refine (mul_le_mul_left' ((measure_mono hVV').trans hnv) _).trans ?_
    rw [edgeCritical_normal_mass]
    change ENNReal.ofReal c*ENNReal.ofReal (ε/(4*c)) ≤ _
    rw [← ENNReal.ofReal_mul hc.le]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    exact le_rfl
  have hE1 : edgeCriticalGaussian n (Ioi U)*edgeCriticalErrorMeasure n (Ici s) ≤
      ENNReal.ofReal (ε/4) := by
    rw [edgeCritical_error_Ici]
    exact (mul_le_mul_right' (measure_mono hUsub) _).trans herror
  have hE2 : edgeCriticalGaussian n (Ici 0)*edgeCriticalErrorMeasure n (Ioi V) ≤
      ENNReal.ofReal (ε/4) := (mul_le_mul_left' (measure_mono hVsub) _).trans herror
  refine (measure_mono hset).trans ((measure_union_le _ _).trans ?_)
  have h₁ := edgeCritical_diag_rectangle n (Ioi U) (Ici s) measurableSet_Ioi measurableSet_Ici hUsub
  have h₂ := edgeCritical_diag_rectangle n (Ici 0) (Ioi V) measurableSet_Ici measurableSet_Ioi Subset.rfl
  refine (add_le_add (h₁.trans (add_le_add hJ1 hE1)) (h₂.trans (add_le_add hJ2 hE2))).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

#print axioms edgeCritical_diag_noescape
end
end GinibreWall
