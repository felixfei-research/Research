import OseenActualCompressedZeroTrace
open MeasureTheory Filter Set Metric Function
noncomputable section
namespace OseenStability

def variationDelta (v:V→V) (t:ℝ):V→V:=differenceField (actualVariation v t) radial

theorem variation_outside (v:V→V) (t:ℝ) (x:V) (hx:x∉supportK v):
    actualVariation v t x=radial x ∧ actualVariationJet v t x=jet radial x := by
  obtain ⟨hv,hj⟩:=outsideK_zero v x hx
  constructor
  · unfold actualVariation normalized
    rw [hv]
    funext i;simp [normalizer,dot]
  · unfold actualVariationJet normalizedJ
    rw [hv,hj]
    funext i j;simp [normalizer,dot,matVec,trans]

theorem variation_delta_smooth (v:V→V) (h:smoothBallCore v) (t:ℝ) (i:Fin 3):
    ContDiff ℝ 2 (fun x=>variationDelta v t x i) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x=0
  · have hn:x∉supportK v:=hx ▸ supportK_avoidOrigin v h.1
    apply (contDiff_const (c:=(0:ℝ))).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(supportK_compact v h.1).isClosed.isOpen_compl.mem_nhds hn] with y hy
    simp [variationDelta,differenceField,(variation_outside v t y hy).1]
  · have hv:ContDiffAt ℝ 2 (fun y=>actualVariation v t y i) x:=
      (variation_components_smoothAt v h.2.1 (t,x) hx i).comp x (contDiff_const.prodMk contDiff_id).contDiffAt
    exact hv.sub (radial_smoothAt x hx i)

theorem variation_delta_support (v:V→V) (h:smoothBallCore v) (t:ℝ) (i:Fin 3):
    tsupport (fun x=>variationDelta v t x i)⊆supportK v := by
  apply closure_minimal _ (supportK_compact v h.1).isClosed
  intro x hx
  by_contra hn
  exact hx (by simp [variationDelta,differenceField,(variation_outside v t x hn).1])

theorem variation_delta_gradient (v:V→V) (h:smoothBallCore v) (t:ℝ) (x:V) (hx:x≠0) :
    jet (variationDelta v t) x=differenceJet (actualVariationJet v t) OseenRecovery.radialGradient x := by
  funext i j
  have hv:ContDiffAt ℝ 2 (fun y=>actualVariation v t y i) x:=
    (variation_components_smoothAt v h.2.1 (t,x) hx i).comp x (contDiff_const.prodMk contDiff_id).contDiffAt
  have he:=radial_smoothAt x hx i
  have hd:=((hv.differentiableAt (by norm_num)).hasFDerivAt.sub
    (he.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hjet:=congr_fun (congr_fun (actual_variation_jet v (fun i=>(h.2.1 i).of_le (by norm_num)) t x hx) i) j
  have hr:=congr_fun (congr_fun (radial_original_gradient x hx) i) j
  change pd (fun y=>actualVariation v t y i) j x=actualVariationJet v t x i j at hjet
  change pd (fun y=>radial y i) j x=OseenRecovery.radialGradient x i j at hr
  unfold variationDelta differenceField differenceJet jet pd at *
  change fderiv ℝ (fun y=>actualVariation v t y i-radial y i) x (basis j)=_
  rw [show fderiv ℝ (fun y=>actualVariation v t y i-radial y i) x=_ from hd]
  simp only [ContinuousLinearMap.sub_apply,Pi.sub_apply]
  rw [hjet,hr]

theorem variation_unit (v:V→V) (h:tangentCore v) (t:ℝ) (x:V) (hx:x≠0):
    dot (actualVariation v t x) (actualVariation v t x)=1 := by
  have hr:=radial_unit x hx
  have ht:=h.2 x
  have hd:=normDenom_pos (dot (v x) (v x)) t (dot_self_nonneg _)
  have hs:normalizer (dot (v x) (v x)) t^2=(1+dot (v x) (v x)*t^2)⁻¹ := by
    unfold normalizer
    rw [inv_pow,Real.sq_sqrt hd.le]
  have he:dot (actualVariation v t x) (actualVariation v t x)=
    (normalizer (dot (v x) (v x)) t)^2*(dot (radial x) (radial x)+2*t*dot (radial x) (v x)+t^2*dot (v x) (v x)) := by
    unfold actualVariation normalized dot
    ring
  rw [he,hs,hr,ht]
  field_simp
  ring

#print axioms variation_delta_smooth
#print axioms variation_delta_gradient
#print axioms variation_unit
end OseenStability
