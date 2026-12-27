import ChasmanRadialScalarTestTools
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 1000000

/-- Scalar compact-test annihilator, proved for arbitrary locally
integrable functions on the genuine open radial interval by exact
smooth compact indicator approximations. No distribution regularity
axiom is introduced. -/
theorem plate_scalar_test_annihilator_on_compact {f:ℝ→ℝ}
    (hI:∀a b:ℝ,0<a→b<1→IntegrableOn f (Icc a b) volume)
    (hT:∀h:ℝ→ℝ,ContDiff ℝ plateSmoothOrder h→HasCompactSupport h→tsupport h⊆Ioo (0:ℝ) 1→
      (∫r in Ioc (0:ℝ) 1,f r*h r)=0)
    {a b:ℝ}(ha:0<a)(hb:b<1):
    f=ᵐ[volume.restrict (Icc a b)] (fun _=>0):=by
  by_cases hab:a≤b
  swap
  · rw [Icc_eq_empty hab,Measure.restrict_empty]
    simp [Filter.EventuallyEq,ae_zero]
  let A:=a/2
  let B:=(b+1)/2
  have hA:0<A:=by dsimp [A];linarith
  have hAa:A<a:=by dsimp [A];linarith
  have hB:B<1:=by dsimp [B];linarith
  have hbB:b<B:=by dsimp [B];linarith
  let ν:=volume.restrict (Icc A B)
  have hF:Integrable f ν:=hI A B hA hB
  have hS:Icc A B⊆Ioo (0:ℝ) 1:=fun _ hx=>⟨hA.trans_le hx.1,hx.2.trans_lt hB⟩
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero (hI a b ha hb)
  intro K hK
  rw [Measure.restrict_restrict hK.measurableSet]
  let C:=K∩Icc a b
  change (∫r in C,f r)=0
  by_cases hNe:C.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hNe]
  have hC:IsCompact C:=hK.inter_right isClosed_Icc
  have hSub:C⊆Icc a b:=inter_subset_right
  have hSub':C⊆Icc A B:=fun _ hx=>⟨hAa.le.trans (hSub hx).1,(hSub hx).2.trans hbB.le⟩
  obtain ⟨g,hg,hgC,hgS,hgB,hgL⟩:=plate_actual_compact_test_approx hAa hbB hC hNe hSub
  have hG(n:ℕ):(∫r,f r*g n r ∂ν)=0:=by
    have E:=hT (g n) (hg n) (hgC n) ((hgS n).trans hS)
    change (∫r in Icc A B,f r*g n r)=0
    have hZ(x:ℝ)(hx:x∉Icc A B):f x*g n x=0:=by
      have H:g n x=0:=by by_contra H;exact hx (hgS n (subset_tsupport _ H))
      simp [H]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hZ]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at E
    · exact E
    · intro x hx
      exact hZ x (fun hx'=>hx ⟨(hS hx').1,(hS hx').2.le⟩)
  have hLim:∀ᵐr∂ν,Tendsto (fun n=>f r*g n r) atTop (𝓝 (C.indicator f r)):=by
    exact Eventually.of_forall (fun r=>by
      have H:Tendsto (fun n=>f r*g n r) atTop (𝓝 (f r*C.indicator (fun _:ℝ=>1) r)):=
        tendsto_const_nhds.mul (hgL r)
      convert H using 2
      by_cases hr:r∈C <;> simp [hr])
  have hDom(n:ℕ):∀ᵐr∂ν,‖f r*g n r‖≤2*‖f r‖:=by
    exact Eventually.of_forall (fun r=>by
      rw [norm_mul,Real.norm_eq_abs (g n r)]
      exact (mul_le_mul_of_nonneg_left (hgB n r) (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hConv:=tendsto_integral_of_dominated_convergence (μ:=ν) (fun r=>2*‖f r‖)
    (fun n=>hF.aestronglyMeasurable.mul (hg n).continuous.aestronglyMeasurable)
    (hF.norm.const_mul 2) hDom hLim
  have H:(∫r,C.indicator f r ∂ν)=0:=by
    apply tendsto_nhds_unique hConv
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n=>(hG n).symm))
  rw [integral_indicator hC.measurableSet] at H
  change (∫r in C,f r ∂volume.restrict (Icc A B))=0 at H
  rw [Measure.restrict_restrict hC.measurableSet,inter_eq_left.mpr hSub'] at H
  exact H

lemma plate_nonempty_radial_exhaustion:
    (⋃n:ℕ,Icc (1/((n:ℝ)+3)) (1-1/((n:ℝ)+3)))=Ioo (0:ℝ) 1:=by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,hn⟩
    have hδ:0<(1:ℝ)/((n:ℝ)+3):=by positivity
    exact ⟨hδ.trans_le hn.1,by linarith [hn.2]⟩
  · intro hx
    have hδ:0<min x (1-x):=lt_min hx.1 (sub_pos.mpr hx.2)
    obtain ⟨N,hN⟩:=exists_nat_gt (1/(min x (1-x)))
    refine ⟨N,?_⟩
    have hN':1/min x (1-x)≤(N:ℝ)+3:=by linarith
    have H:1≤((N:ℝ)+3)*min x (1-x):=(div_le_iff₀ hδ).mp hN'
    have H':1/((N:ℝ)+3)≤min x (1-x):=(div_le_iff₀ (by positivity)).mpr (by linarith [mul_comm ((N:ℝ)+3) (min x (1-x))])
    exact ⟨H'.trans (min_le_left _ _),by linarith [H'.trans (min_le_right _ _)]⟩

theorem plate_scalar_test_annihilator {f:ℝ→ℝ}
    (hI:∀a b:ℝ,0<a→b<1→IntegrableOn f (Icc a b) volume)
    (hT:∀h:ℝ→ℝ,ContDiff ℝ plateSmoothOrder h→HasCompactSupport h→tsupport h⊆Ioo (0:ℝ) 1→
      (∫r in Ioc (0:ℝ) 1,f r*h r)=0):
    f=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun _=>0):=by
  rw [←plate_nonempty_radial_exhaustion]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro n
  exact plate_scalar_test_annihilator_on_compact hI hT (by positivity) (by
    have H:0<(1:ℝ)/((n:ℝ)+3):=by positivity
    linarith)

#print axioms plate_scalar_test_annihilator_on_compact
#print axioms plate_scalar_test_annihilator
end
end ChasmanFreePlate
