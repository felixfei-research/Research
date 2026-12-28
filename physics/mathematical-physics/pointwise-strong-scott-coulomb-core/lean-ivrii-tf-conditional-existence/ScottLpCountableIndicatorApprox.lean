import ScottLpCountableSetApprox

namespace ScottKinetic
noncomputable section
open ScottActual MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology BigOperators
local notation "X" => Space 3
local instance : Fact (1≤ENNReal.ofReal (5/2:ℝ)):=⟨by norm_num⟩

abbrev scFiniteBasisUnion (b:Set (Set X)) := {t:Finset b//volume (scBasisUnion b t)<⊤}

def scBasisIndicator {b:Set (Set X)}(hb:IsTopologicalBasis b)(t:scFiniteBasisUnion b)(c:ℝ):ScottDualLp:=
  indicatorConstLp (ENNReal.ofReal (5/2:ℝ)) (sc_basis_union_open hb t.val).measurableSet t.property.ne c

/-- Each finite-volume indicator is a norm limit of indicators on finite
unions of the countable basis, with the same coefficient. -/
theorem sc_indicator_basis_tendsto {b:Set (Set X)}(hb:IsTopologicalBasis b)
    (A:Set X)(hA:MeasurableSet A)(hfin:volume A≠⊤)(c:ℝ):
    ∃ t:ℕ→scFiniteBasisUnion b,
      Tendsto (fun n=>scBasisIndicator hb (t n) c) atTop
        (𝓝 (indicatorConstLp (ENNReal.ofReal (5/2:ℝ)) hA hfin c:ScottDualLp)):=by
  classical
  have H:∀ n:ℕ,∃ t:scFiniteBasisUnion b,volume (symmDiff (scBasisUnion b t.val) A)<
      ENNReal.ofReal (1/((n:ℝ)+1)):=by
    intro n
    obtain ⟨t,ht,he⟩:=sc_basis_union_measure_approx hb A hA hfin (ENNReal.ofReal (1/((n:ℝ)+1)))
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact ⟨⟨t,ht⟩,he⟩
  choose t ht using H
  refine ⟨t,?_⟩
  have he:Tendsto (fun n:ℕ=>ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0):=by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have H':Tendsto (fun n:ℕ=>volume (symmDiff (scBasisUnion b (t n).val) A)) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall (fun _=>zero_le _)) (Eventually.of_forall (fun n=>(ht n).le))
  exact tendsto_indicatorConstLp_set (p:=ENNReal.ofReal (5/2:ℝ)) (hs:=hA) (hμs:=hfin) (c:=c) (ht:=fun n=>(sc_basis_union_open hb (t n).val).measurableSet) (hμt:=fun n=>(t n).property.ne) (by simp) H'

/-- Continuous variation of the coefficient of an actual basis indicator. -/
theorem sc_basis_indicator_continuous {b:Set (Set X)}(hb:IsTopologicalBasis b)(t:scFiniteBasisUnion b):
    Continuous (scBasisIndicator hb t):=by
  rw [Metric.continuous_iff]
  intro c ε hε
  let C:ℝ:=(volume.real (scBasisUnion b t.val))^((2:ℝ)/5)
  have hC:0≤C:=Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨ε/(C+1),by positivity,?_⟩
  intro q hq
  rw [Real.dist_eq] at hq
  rw [dist_eq_norm]
  unfold scBasisIndicator
  rw [indicatorConstLp_sub,norm_indicatorConstLp (by norm_num:ENNReal.ofReal (5/2:ℝ)≠0) (by simp:ENNReal.ofReal (5/2:ℝ)≠⊤)]
  rw [show (ENNReal.ofReal (5/2:ℝ)).toReal=5/2 by norm_num]
  change ‖q-c‖*(volume.real (scBasisUnion b t.val))^(1/((5:ℝ)/2))<ε
  rw [show 1/((5:ℝ)/2)=2/5 by norm_num,Real.norm_eq_abs]
  change |q-c| * C<ε
  have hq':|q-c| * (C+1)<ε:=(lt_div_iff₀ (by positivity)).mp hq
  nlinarith [abs_nonneg (q-c)]

end
end ScottKinetic
#print axioms ScottKinetic.sc_indicator_basis_tendsto
#print axioms ScottKinetic.sc_basis_indicator_continuous
