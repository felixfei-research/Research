import ASEPActualFreeWeightedTransfer
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualPrincipalAbs_continuous:Continuous (fun z:UnitAddCircle=>|actualPrincipalCoord z|):=by
  have he:∀ z:UnitAddCircle,|actualPrincipalCoord z|=Real.arccos (1-‖fourier 1 z-1‖^2/2):=by
    intro z;rw [freeAxisPrincipal]
    have h:1-2*(1-Real.cos (actualPrincipalCoord z))/2=Real.cos (actualPrincipalCoord z):=by ring
    rw [h,←Real.cos_abs,Real.arccos_cos (abs_nonneg _) (actualPrincipalCoord_abs z)]
  simp_rw [he]
  exact Real.continuous_arccos.comp (continuous_const.sub (((fourier 1:C(UnitAddCircle,ℂ)).continuous.sub continuous_const).norm.pow 2 |>.div_const 2))

def physicalMomentumRadius (z:UnitTorus2):ℝ:=√((actualPrincipalCoord (z 0))^2+(actualPrincipalCoord (z 1))^2)

theorem physicalMomentumRadius_continuous:Continuous physicalMomentumRadius:=by
  have h:physicalMomentumRadius=(fun z:UnitTorus2=>√(|actualPrincipalCoord (z 0)|^2+|actualPrincipalCoord (z 1)|^2)):=by
    funext z;unfold physicalMomentumRadius;rw [sq_abs,sq_abs]
  rw [h]
  exact Real.continuous_sqrt.comp (((actualPrincipalAbs_continuous.comp (continuous_apply (0:Fin 2))).pow 2).add
    ((actualPrincipalAbs_continuous.comp (continuous_apply (1:Fin 2))).pow 2))

def inverseLogRadial (n:ℕ) (r:ℝ):ℝ:=if r=0 then 0 else (Real.log (2+(n:ℝ)/|r|))⁻¹

theorem inverseLogRadial_nonneg (n:ℕ) (r:ℝ):0 ≤ inverseLogRadial n r:=by
  unfold inverseLogRadial
  split_ifs
  · exact le_rfl
  · apply inv_nonneg.mpr
    apply Real.log_nonneg
    have h:0≤(n:ℝ)/|r|:=by positivity
    linarith

theorem inverseLogRadial_continuous (n:ℕ) (hn:0<n):Continuous (inverseLogRadial n):=by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr:r=0
  · subst r
    rw [continuousAt_iff_punctured_nhds]
    have ha:Tendsto (fun x:ℝ=>|x|) (nhdsWithin 0 ({0}:Set ℝ)ᶜ) (nhdsWithin 0 (Ioi 0)):=by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using continuous_abs.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=0) (s:=({0}:Set ℝ)ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact abs_pos.mpr (by exact hx)
    have hb:Tendsto (fun x:ℝ=>(n:ℝ)*|x|⁻¹) (nhdsWithin 0 ({0}:Set ℝ)ᶜ) atTop:=
      (tendsto_inv_nhdsGT_zero.comp ha).const_mul_atTop (by exact_mod_cast hn)
    have hc:Tendsto (fun x:ℝ=>2+(n:ℝ)/|x|) (nhdsWithin 0 ({0}:Set ℝ)ᶜ) atTop:=by
      apply tendsto_atTop_mono (g:=fun x:ℝ=>2+(n:ℝ)/|x|) _ hb
      intro x;change (n:ℝ)*|x|⁻¹≤2+(n:ℝ)/|x|;rw [div_eq_mul_inv];linarith
    have hd: Tendsto (fun x:ℝ=>(Real.log (2+(n:ℝ)/|x|))⁻¹) (nhdsWithin 0 ({0}:Set ℝ)ᶜ) (nhds 0):=
      (Real.tendsto_log_atTop.comp hc).inv_tendsto_atTop
    have he: (fun x:ℝ=>(Real.log (2+(n:ℝ)/|x|))⁻¹)=ᶠ[nhdsWithin 0 ({0}:Set ℝ)ᶜ] inverseLogRadial n:=by
      filter_upwards [self_mem_nhdsWithin] with x hx
      unfold inverseLogRadial;rw [if_neg (by exact hx)]
    simpa [inverseLogRadial] using hd.congr' he
  · have hbase:ContinuousAt (fun x:ℝ=>2+(n:ℝ)/|x|) r:=
      continuousAt_const.add (continuousAt_const.div continuous_abs.continuousAt (by exact abs_ne_zero.mpr hr))
    have hpos:1<2+(n:ℝ)/|r|:=by
      have h:0≤(n:ℝ)/|r|:=by positivity
      linarith
    have hlog:ContinuousAt (fun x:ℝ=>Real.log (2+(n:ℝ)/|x|)) r:=hbase.log (by linarith)
    have hi:ContinuousAt (fun x:ℝ=>(Real.log (2+(n:ℝ)/|x|))⁻¹) r:=hlog.inv₀ (ne_of_gt (Real.log_pos hpos))
    apply hi.congr
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    unfold inverseLogRadial;rw [if_neg hx]

def physicalLogMultiplier (n:ℕ) (hn:0<n):C(UnitTorus2,ℂ):=
  ⟨fun z=>↑(√(inverseLogRadial n (physicalMomentumRadius z))),
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ((inverseLogRadial_continuous n hn).comp physicalMomentumRadius_continuous))⟩

theorem physicalLogMultiplier_sq (n:ℕ) (hn:0<n) (z:UnitTorus2):
    ‖physicalLogMultiplier n hn z‖^2=inverseLogRadial n (physicalMomentumRadius z):=by
  change ‖(↑(√(inverseLogRadial n (physicalMomentumRadius z))):ℂ)‖^2=_
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (inverseLogRadial_nonneg _ _)]
theorem physicalLogMultiplier_nonzero (n:ℕ) (hn:0<n) (z:UnitTorus2) (hz:physicalMomentumRadius z≠0):
    ‖physicalLogMultiplier n hn z‖^2=(referenceFiberLog n z)⁻¹:=by
  rw [physicalLogMultiplier_sq,inverseLogRadial,if_neg hz,abs_of_nonneg (show 0≤physicalMomentumRadius z from Real.sqrt_nonneg _)]
  rfl

#print axioms physicalLogMultiplier_nonzero
end
end ASEPTwoPin
