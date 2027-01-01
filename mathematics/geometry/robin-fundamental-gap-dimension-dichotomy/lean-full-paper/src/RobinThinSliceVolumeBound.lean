import RobinThinExpansionFubini
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 900000
def thinSliceVolPolynomial (k : ℕ) (ε a t : ℝ) : ℝ :=
  (4*(ε+t)^2-2*(a+(2-Real.sqrt 2)*t)^2)*(2*(ε+t))^k
def thinSliceVolDerivative (k : ℕ) (ε a t : ℝ) : ℝ :=
  (8*(ε+t)-4*(a+(2-Real.sqrt 2)*t)*(2-Real.sqrt 2))*(2*(ε+t))^k+
    (4*(ε+t)^2-2*(a+(2-Real.sqrt 2)*t)^2)*(k:ℝ)*(2*(ε+t))^(k-1)*2
theorem thin_slice_vol_hasDeriv (k : ℕ) (ε a t : ℝ) :
    HasDerivAt (thinSliceVolPolynomial k ε a) (thinSliceVolDerivative k ε a t) t := by
  have h1 : HasDerivAt (fun t : ℝ=>ε+t) 1 t := by simpa using (hasDerivAt_id t).const_add ε
  have h2 : HasDerivAt (fun t : ℝ=>a+(2-Real.sqrt 2)*t) (2-Real.sqrt 2) t := by
    simpa only [mul_one] using ((hasDerivAt_id t).const_mul (2-Real.sqrt 2)).const_add a
  have H:=(((h1.pow 2).const_mul 4).sub ((h2.pow 2).const_mul 2)).mul ((h1.const_mul 2).pow k)
  convert H using 1 <;> simp [thinSliceVolPolynomial,thinSliceVolDerivative] <;> ring
theorem thin_slice_volume_uniform_diff (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ a∈Icc (0:ℝ) ε,∀ t∈Icc (0:ℝ) 1,
      ‖thinSliceVolPolynomial k ε a t-thinSliceVolPolynomial k ε a 0‖≤C*t := by
  have hc : Continuous (fun p : ℝ×ℝ=>thinSliceVolDerivative k ε p.1 p.2) := by unfold thinSliceVolDerivative; fun_prop
  obtain ⟨B,hB⟩:=((isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) ε×ˢIcc (0:ℝ) 1)).image hc).isBounded.exists_norm_le
  refine ⟨max B 0,le_max_right _ _,fun a ha t ht=>?_⟩
  have H := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f:=thinSliceVolPolynomial k ε a) (C:=max B 0)
    (fun r _=>(thin_slice_vol_hasDeriv k ε a r).differentiableAt)
    (fun r hr=>by rw [(thin_slice_vol_hasDeriv k ε a r).deriv]; exact (hB _ (mem_image_of_mem _ (show (a,r)∈Icc (0:ℝ) ε×ˢIcc (0:ℝ) 1 from ⟨ha,hr⟩))).trans (le_max_left _ _))
    (show (0:ℝ)∈Icc 0 1 by norm_num) ht
  simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using H
theorem thin_slice_volume_real (k : ℕ) {D ε x : ℝ} (hD : 0<D) (hε : 0<ε) (hx : |x|<D/2)
    {t : ℝ} (ht : 0≤t) :
    (volume : Measure (Point (k+2))).real (thinSliceRegion k D ε x hD hε hx t).carrier=
      thinSliceVolPolynomial k ε (thinSliceA D ε x) t := by
  obtain ⟨hs,ha0,ha⟩:=thin_slice_params hD hε hx t
  rw [Measure.real,thinSliceRegion,cross_cut_box_region_carrier,cross_cut_box_volume k hs ha0 ha,ENNReal.toReal_ofReal]
  · simp [thinSliceVolPolynomial,max_eq_left ht]
  · exact mul_nonneg (by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha)]) (by positivity)
#print axioms thin_slice_vol_hasDeriv
#print axioms thin_slice_volume_uniform_diff
#print axioms thin_slice_volume_real
end RobinFull
