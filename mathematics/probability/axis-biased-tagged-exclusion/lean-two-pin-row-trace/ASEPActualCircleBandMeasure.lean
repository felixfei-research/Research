import ASEPActualNormalizedBandMeasure
import Mathlib.Analysis.Fourier.AddCircle
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section

abbrev MomentumCircle := AddCircle (2*Real.pi)
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

def momentumBand (δ:ℝ) : Set MomentumCircle :=
  (fun x:ℝ=>(x:MomentumCircle)) '' Set.Icc (-δ) δ

theorem momentumBand_measurable (δ:ℝ) : MeasurableSet (momentumBand δ):=
  (isCompact_Icc.image (AddCircle.continuous_mk' (2*Real.pi))).isClosed.measurableSet

theorem fundamentalArc_inj {x y:ℝ} (hx:x∈Set.Ioc (-Real.pi) Real.pi)
    (hy:y∈Set.Ioc (-Real.pi) Real.pi) (he:(x:MomentumCircle)=(y:MomentumCircle)): x=y:=by
  have hx':-x∈Set.Ico (-Real.pi) (-Real.pi+2*Real.pi):=by
    constructor <;> linarith [hx.1,hx.2]
  have hy':-y∈Set.Ico (-Real.pi) (-Real.pi+2*Real.pi):=by
    constructor <;> linarith [hy.1,hy.2]
  have he':((-x:ℝ):MomentumCircle)=((-y:ℝ):MomentumCircle):=by simp only [AddCircle.coe_neg,he]
  have h: -x = -y :=(AddCircle.coe_eq_coe_iff_of_mem_Ico hx' hy').mp he'
  linarith

theorem momentumBand_preimage (δ:ℝ) (hd:δ<Real.pi) :
    ((fun x:ℝ=>(x:MomentumCircle)) ⁻¹' momentumBand δ) ∩ Set.Ioc (-Real.pi) Real.pi =
      Set.Icc (-δ) δ :=by
  ext x
  constructor
  · rintro ⟨⟨y,hy,he⟩,hx⟩
    have hy':y∈Set.Ioc (-Real.pi) Real.pi:=by constructor <;> linarith [hy.1,hy.2]
    have hxy:=fundamentalArc_inj hx hy' he.symm
    rwa [hxy]
  · intro hx
    exact ⟨⟨x,hx,rfl⟩,by constructor <;> linarith [hx.1,hx.2]⟩

theorem momentumBand_volume (δ:ℝ) (hd:δ<Real.pi) :
    (volume:Measure MomentumCircle) (momentumBand δ)=ENNReal.ofReal (2*δ) :=by
  have h:= (AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)).measure_preimage (momentumBand_measurable δ).nullMeasurableSet
  change (volume.restrict (Ioc (-Real.pi) (-Real.pi+2*Real.pi))) ((fun x:ℝ=>(x:MomentumCircle)) ⁻¹' momentumBand δ)=_ at h
  have hm : Measurable (fun x:ℝ=>(x:MomentumCircle)):=(AddCircle.continuous_mk' (2*Real.pi)).measurable
  have hs:MeasurableSet ((fun x:ℝ=>(x:MomentumCircle)) ⁻¹' momentumBand δ):=hm (momentumBand_measurable δ)
  rw [show -Real.pi+2*Real.pi=Real.pi by ring, Measure.restrict_apply hs,momentumBand_preimage δ hd,Real.volume_Icc,show δ- -δ=2*δ by ring] at h
  exact h.symm

theorem momentumBand_haar (δ:ℝ) (hd0:0≤δ) (hd:δ<Real.pi) :
    (AddCircle.haarAddCircle : Measure MomentumCircle).real (momentumBand δ)=δ/Real.pi :=by
  have h:=momentumBand_volume δ hd
  rw [AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply,smul_eq_mul] at h
  have ht:=congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at ht
  change (2*Real.pi)*(AddCircle.haarAddCircle : Measure MomentumCircle).real (momentumBand δ)=2*δ at ht
  apply (eq_div_iff Real.pi_ne_zero).mpr
  nlinarith

#print axioms momentumBand_preimage
#print axioms momentumBand_haar
end
end ASEPTwoPin
