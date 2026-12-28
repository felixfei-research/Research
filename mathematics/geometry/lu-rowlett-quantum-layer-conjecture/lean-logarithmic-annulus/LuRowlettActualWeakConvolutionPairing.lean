import LuRowlettActualWeakHarmonicSubsequence
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Convolution
namespace LuRowlettLogPotential
noncomputable section

theorem annularTranslatedKernelMemLp (g:ℂ→ℝ) (hg:Continuous g) (hgc:HasCompactSupport g) (x:ℂ):
    MemLp (fun w=>g (x-w)) 2 annulusMeasure:=
  (show MemLp (g ∘ Homeomorph.subLeft x) 2 volume from
    (hg.comp (Homeomorph.subLeft x).continuous).memLp_of_hasCompactSupport
      (hgc.comp_homeomorph (Homeomorph.subLeft x))).mono_measure Measure.restrict_le_self

def annularTranslatedKernelLp (g:ℂ→ℝ) (hg:Continuous g) (hgc:HasCompactSupport g) (x:ℂ):
    AnnularScalarL2:=(annularTranslatedKernelMemLp g hg hgc x).toLp _

theorem actualMollificationInnerPairing (Y:AnnularScalarL2) (g:ℂ→ℝ) (hg:Continuous g)
    (hgc:HasCompactSupport g) (x:ℂ) :
    actualMollification (annulus.indicator (fun w=>Y w)) g x=
      ⟪Y,annularTranslatedKernelLp g hg hgc x⟫_ℝ := by
  rw [mollificationLocalIntegral _ _ _ annulusMeasurable,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(annularTranslatedKernelMemLp g hg hgc x).coeFn_toLp] with w hw
  change Y w*g (x-w)=⟪Y w,(annularTranslatedKernelLp g hg hgc x) w⟫_ℝ
  rw [show (annularTranslatedKernelLp g hg hgc x) w=g (x-w) from hw]
  simp [RCLike.inner_apply,mul_comm]

theorem actualTranslatedKernelUniformNorm (g:ℂ→ℝ) (hg:Continuous g) (hgc:HasCompactSupport g) :
    ∃ B:ℝ,0≤B ∧ ∀ x,‖annularTranslatedKernelLp g hg hgc x‖≤B := by
  obtain ⟨C,hC⟩:=hgc.isCompact.exists_bound_of_continuousOn hg.continuousOn
  let C' := max C 0
  have hgB:∀ w,‖g w‖≤C':=by
    intro w
    by_cases hw:w∈tsupport g
    · exact (hC w hw).trans (le_max_left _ _)
    · have hz:g w=0:=by by_contra hn;exact hw (subset_tsupport g hn)
      rw [hz,norm_zero];exact le_max_right _ _
  letI : IsFiniteMeasure annulusMeasure:=⟨by
    rw [show annulusMeasure=volume.restrict annulus from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact annulusFinite.lt_top⟩
  let c:AnnularScalarL2:=(memLp_const C').toLp _
  refine ⟨‖c‖,norm_nonneg _,?_⟩
  intro x
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(annularTranslatedKernelMemLp g hg hgc x).coeFn_toLp,
    (memLp_const C' : MemLp (fun _:ℂ=>C') 2 annulusMeasure).coeFn_toLp] with w hw hc
  change ‖(annularTranslatedKernelLp g hg hgc x) w‖≤‖c w‖
  rw [show (annularTranslatedKernelLp g hg hgc x) w=g (x-w) from hw,show c w=C' from hc,
    show ‖C'‖=C' from Real.norm_of_nonneg (le_max_right _ _)]
  exact hgB _

theorem actualMollificationUniformMagnitude (Y:AnnularScalarL2) (g:ℂ→ℝ) (hg:Continuous g)
    (hgc:HasCompactSupport g) (B:ℝ) (hB:∀ x,‖annularTranslatedKernelLp g hg hgc x‖≤B) (x:ℂ):
    ‖actualMollification (annulus.indicator (fun w=>Y w)) g x‖≤‖Y‖*B := by
  rw [actualMollificationInnerPairing Y g hg hgc x]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))

theorem actualWeakConvolutionLimit (Y:ℕ→AnnularScalarL2) (Y₀:AnnularScalarL2)
    (hY:∀ T:AnnularScalarL2,Tendsto (fun n=>⟪Y n,T⟫_ℝ) atTop (𝓝 ⟪Y₀,T⟫_ℝ))
    (g:ℂ→ℝ) (hg:Continuous g) (hgc:HasCompactSupport g) (x:ℂ):
    Tendsto (fun n=>actualMollification (annulus.indicator (fun w=>Y n w)) g x) atTop
      (𝓝 (actualMollification (annulus.indicator (fun w=>Y₀ w)) g x)) := by
  simp_rw [actualMollificationInnerPairing _ g hg hgc x]
  exact hY (annularTranslatedKernelLp g hg hgc x)

#print axioms actualMollificationInnerPairing
#print axioms actualTranslatedKernelUniformNorm
#print axioms actualWeakConvolutionLimit
end
end LuRowlettLogPotential
