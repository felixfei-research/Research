import PolaronSignedTailIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Pseudo.Basic

open Filter Topology
namespace BosePolaronActual

/-- The actual signed momentum remainder tends to zero with the
ultraviolet radial cutoff, for every fixed vector and every s>0. -/
theorem actual_signed_tail_tends_zero (A B ψ C s : ℝ) (hs : 0<s) :
    Tendsto (fun R : ℝ => C*(B^2/R+ψ*B/Real.sqrt R +
      A^2/R^(4*s:ℝ)+ψ*A/R^(2*s:ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => B^2/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun R : ℝ => ψ*B/Real.sqrt R) atTop (𝓝 0) := by
    simp only [Real.sqrt_eq_rpow]
    exact tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : 0<(1/2:ℝ)))
  have h3 : Tendsto (fun R : ℝ => A^2/R^(4*s:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith : 0<4*s))
  have h4 : Tendsto (fun R : ℝ => ψ*A/R^(2*s:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by linarith : 0<2*s))
  simpa using (((h1.add h2).add h3).add h4).const_mul C

/-- A family of true signed momentum ball integrals (u R) satisfying
the paper's uniform shell difference estimate has a full continuous
radial-cutoff limit, not just a selected sequence. -/
theorem actual_signed_radial_limit {V : Type*} [NormedAddCommGroup V]
    [CompleteSpace V] (u : ℝ → V) (A B ψ C s : ℝ) (hs : 0<s)
    (htail : ∀ R L : ℝ, 1≤R → R<L →
      ‖u L-u R‖ ≤ C*(B^2/R+ψ*B/Real.sqrt R+
      A^2/R^(4*s:ℝ)+ψ*A/R^(2*s:ℝ))) :
    ∃ momentum : V, Tendsto u atTop (𝓝 momentum) := by
  let b := fun R : ℝ => C*(B^2/R+ψ*B/Real.sqrt R+A^2/R^(4*s:ℝ)+ψ*A/R^(2*s:ℝ))
  have hb : Tendsto b atTop (𝓝 0) := actual_signed_tail_tends_zero A B ψ C s hs
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hnear := (Metric.tendsto_nhds.mp hb) ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 hnear
    refine ⟨max 1 N,?_⟩
    intro R hR L hL
    have hR1 : 1≤R := (le_max_left _ _).trans hR
    have hL1 : 1≤L := (le_max_left _ _).trans hL
    have hRN : N≤R := (le_max_right _ _).trans hR
    have hLN : N≤L := (le_max_right _ _).trans hL
    rcases lt_trichotomy R L with h | h | h
    · have hh := htail R L hR1 h
      have hbR := hN R hRN
      rw [Real.dist_eq,sub_zero] at hbR
      rw [dist_comm,dist_eq_norm]
      exact hh.trans_lt ((le_abs_self (b R)).trans_lt hbR)
    · subst L
      simpa using hε
    · have hh := htail L R hL1 h
      have hbL := hN L hLN
      rw [Real.dist_eq,sub_zero] at hbL
      rw [dist_eq_norm]
      exact hh.trans_lt ((le_abs_self (b L)).trans_lt hbL)
  exact cauchySeq_tendsto_of_complete hc

#print axioms BosePolaronActual.actual_signed_tail_tends_zero
#print axioms BosePolaronActual.actual_signed_radial_limit
end BosePolaronActual

