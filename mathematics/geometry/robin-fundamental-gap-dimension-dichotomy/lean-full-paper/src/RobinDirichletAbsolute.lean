import RobinDirichletKernel
import RobinActualAbsolute
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem robin_dirichlet_norm (K : CenteredRegion dim) (u : robinDirichletSpace K) :
    ‖u‖^2=‖robinDirichletMass K u‖^2+∑ i : Fin dim,‖partialMap K.region.carrier i u.val.val‖^2 :=
  bulk_graph_norm_sq K.region.carrier u.val.val
theorem robin_dirichlet_mass_le (K : CenteredRegion dim) (u : robinDirichletSpace K) :
    ‖robinDirichletMass K u‖^2≤‖u‖^2 := by
  rw [robin_dirichlet_norm]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>sq_nonneg _))
theorem robin_dirichlet_absolute (K : CenteredRegion dim) (u : robinDirichletSpace K) :
    ∃ v : robinDirichletSpace K,‖v‖≤‖u‖ ∧
      robinDirichletMass K v=absLp (BulkMeasure K.region.carrier) (robinDirichletMass K u) := by
  let x:=u.val
  have htr : H1Trace K x=0:=u.property
  have H (β : ℝ) (hβ : 0≤β) : ∃ y : H1 K.region,
      H1Mass K.region y=absLp _ (H1Mass K.region x) ∧
      ‖H1Mass K.region y‖^2+(∑ i : Fin dim,‖partialMap K.region.carrier i y.val‖^2)+β*‖H1Trace K y‖^2≤‖x‖^2 := by
    let E:=robinEnergyEquiv K β
    obtain ⟨w,hw,hm⟩:=robin_actual_absolute K hβ (E x)
    let y:=E.symm w
    have hM : H1Mass K.region y=absLp _ (H1Mass K.region x) := by
      change robinEnergyMass K β w=_
      change robinEnergyMass K β w=absLp _ (H1Mass K.region (E.symm (E x))) at hm
      rw [E.symm_apply_apply] at hm
      exact hm
    have hn0:=robinEnergy_norm K hβ x
    have hn1:=robinEnergy_norm K hβ y
    change ‖E x‖^2=_ at hn0
    change ‖E y‖^2=_ at hn1
    have hEx : ‖E x‖^2=‖x‖^2 := by
      rw [hn0,htr,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
      exact (bulk_graph_norm_sq K.region.carrier x.val).symm
    have hEy : E y=w:=E.apply_symm_apply w
    refine ⟨y,hM,?_⟩
    rw [←hn1,hEy,←hEx]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  obtain ⟨y,hy,hY⟩:=H 0 le_rfl
  have hyN : ‖y‖≤‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [show ‖y‖^2=_ from bulk_graph_norm_sq K.region.carrier y.val]
    simpa using hY
  have hyT : H1Trace K y=0 := by
    by_contra hn
    let b:=(‖x‖^2+1)/‖H1Trace K y‖^2
    have hpos : 0<‖H1Trace K y‖^2:=sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
    obtain ⟨v,hv,hvN⟩:=H b (div_nonneg (by positivity) hpos.le)
    have hEq : v=y:=actual_H1_mass_injective K.region (hv.trans hy.symm)
    rw [hEq] at hvN
    have hB : b*‖H1Trace K y‖^2=‖x‖^2+1:=div_mul_cancel₀ _ hpos.ne'
    rw [hB] at hvN
    linarith only [hvN,sq_nonneg ‖H1Mass K.region y‖,Finset.sum_nonneg (fun i : Fin dim => fun _ : i∈Finset.univ =>sq_nonneg ‖partialMap K.region.carrier i y.val‖)]
  exact ⟨⟨y,hyT⟩,hyN,hy⟩
#print axioms robin_dirichlet_norm
#print axioms robin_dirichlet_mass_le
#print axioms robin_dirichlet_absolute
end RobinFull
