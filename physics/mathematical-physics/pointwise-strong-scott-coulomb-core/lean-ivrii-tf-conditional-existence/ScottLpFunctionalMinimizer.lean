import ScottLpClarksonNorm

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric
open scoped ENNReal Topology BigOperators
local instance : Fact (1≤ENNReal.ofReal (5/2:ℝ)):=⟨by norm_num⟩
abbrev ScottDualFunctional:=ScottDualLp→L[ℝ]ℝ

def scDualPotential (F:ScottDualFunctional)(u:ScottDualLp):ℝ:=
    ‖u‖^((5:ℝ)/2)/(5/2)-F u

theorem sc_dual_potential_lower (F:ScottDualFunctional)(u:ScottDualLp):
    -(‖F‖*(1+(5/2:ℝ)*‖F‖))≤scDualPotential F u:=by
  have hF:F u≤‖F‖*‖u‖:=(le_abs_self _).trans (by simpa [Real.norm_eq_abs] using F.le_opNorm u)
  have hu:0≤‖u‖:=norm_nonneg _
  have hh:0≤‖F‖:=norm_nonneg _
  unfold scDualPotential
  by_cases h:‖u‖≤1+(5/2:ℝ)*‖F‖
  · have H:=mul_le_mul_of_nonneg_left h hh
    have hpow:=Real.rpow_nonneg hu ((5:ℝ)/2)
    linarith
  · have H:1≤‖u‖:=by linarith
    have hp:‖u‖^((2:ℝ))≤‖u‖^((5:ℝ)/2):=Real.rpow_le_rpow_of_exponent_le H (by norm_num)
    rw [Real.rpow_two] at hp
    have hq:=mul_le_mul_of_nonneg_right (show (5/2:ℝ)*‖F‖≤‖u‖ by linarith) hu
    have hneg:0≤‖F‖*(1+(5/2:ℝ)*‖F‖):=by positivity
    nlinarith

theorem sc_dual_potential_midpoint (F:ScottDualFunctional)(u v:ScottDualLp):
    scDualPotential F ((1/2:ℝ) • (u+v))+
      ‖(1/2:ℝ) • (u-v)‖^((5:ℝ)/2)/(5/2)≤
      (scDualPotential F u+scDualPotential F v)/2:=by
  unfold scDualPotential
  rw [map_smul,map_add,smul_eq_mul]
  have H:=sc_dualLp_clarkson_midpoint u v
  linarith

theorem sc_dual_potential_continuous (F:ScottDualFunctional):Continuous (scDualPotential F):=by
  unfold scDualPotential
  exact (((Real.continuous_rpow_const (by norm_num:0≤(5:ℝ)/2)).comp continuous_norm).div_const _).sub F.continuous

/-- An actual variational minimizer for every bounded real linear
functional on L^(5/2): uniform convexity is proved by our scalar-integral
midpoint inequality and completeness is from the pinned native Lp space.
The representation/differentiation step is separate. -/
theorem sc_dual_potential_has_minimizer (F:ScottDualFunctional):
    ∃ u:ScottDualLp,∀ v:ScottDualLp,scDualPotential F u≤scDualPotential F v:=by
  let J:=scDualPotential F
  let S:=range J
  let j:=sInf S
  have hb:BddBelow S:=⟨_,by rintro x ⟨v,rfl⟩;exact sc_dual_potential_lower F v⟩
  have hn:S.Nonempty:=⟨J 0,mem_range_self 0⟩
  have hj:∀ v:ScottDualLp,j≤J v:=fun v=>csInf_le hb (mem_range_self v)
  have hseq:∀ n:ℕ,∃ v:ScottDualLp,J v<j+1/((n:ℝ)+1):=by
    intro n
    have he:0<1/((n:ℝ)+1):=by positivity
    obtain ⟨e,⟨v,rfl⟩,he⟩:=exists_lt_of_csInf_lt hn (show sInf S<j+1/((n:ℝ)+1) by dsimp [j];linarith)
    exact ⟨v,he⟩
  choose u hu using hseq
  have hC:CauchySeq u:=by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ:ℝ:=(ε/2)^((5:ℝ)/2)/(5/2)
    have hδ:0<δ:=by unfold δ;positivity
    have H:=Metric.tendsto_nhds.mp tendsto_one_div_add_atTop_nhds_zero_nat δ hδ
    rw [eventually_atTop] at H
    obtain ⟨N,hN⟩:=H
    refine ⟨N,?_⟩
    intro m hm n hn'
    have hm' := hN m hm
    have hn'' := hN n hn'
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hm' hn''
    have H:=sc_dual_potential_midpoint F (u m) (u n)
    change J ((1/2:ℝ) • (u m+u n))+‖(1/2:ℝ) • (u m-u n)‖^((5:ℝ)/2)/(5/2)≤(J (u m)+J (u n))/2 at H
    have mid:=hj ((1/2:ℝ) • (u m+u n))
    have hmJ:=hu m
    have hnJ:=hu n
    have hh:‖(1/2:ℝ) • (u m-u n)‖^((5:ℝ)/2)/(5/2)<δ:=by linarith
    have hpow:‖(1/2:ℝ) • (u m-u n)‖^((5:ℝ)/2)<(ε/2)^((5:ℝ)/2):=by dsimp [δ] at hh;linarith
    have normlt:‖(1/2:ℝ) • (u m-u n)‖<ε/2:=by
      by_contra! hh
      exact (not_le_of_gt hpow) (Real.rpow_le_rpow (by positivity) hh (by norm_num))
    rw [norm_smul,Real.norm_of_nonneg (by norm_num:0≤(1/2:ℝ))] at normlt
    rw [dist_eq_norm]
    linarith
  obtain ⟨w,hw⟩:=cauchySeq_tendsto_of_complete hC
  have hjlim:Tendsto (fun n=>J (u n)) atTop (𝓝 j):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add j)
    · exact Filter.Eventually.of_forall (fun n=>hj _)
    · exact Filter.Eventually.of_forall (fun n=>by simpa [one_div] using (hu n).le)
  have hlim:Tendsto (fun n=>J (u n)) atTop (𝓝 (J w)):=(sc_dual_potential_continuous F).continuousAt.tendsto.comp hw
  have hwj:J w=j:=tendsto_nhds_unique hlim hjlim
  refine ⟨w,?_⟩
  intro v
  change J w≤J v
  rw [hwj]
  exact hj v

end
end ScottKinetic
#print axioms ScottKinetic.sc_dual_potential_midpoint
#print axioms ScottKinetic.sc_dual_potential_has_minimizer
