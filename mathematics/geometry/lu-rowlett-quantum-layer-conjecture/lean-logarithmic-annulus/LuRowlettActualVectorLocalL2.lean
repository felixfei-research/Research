import LuRowlettActualStrongLocalHarmonic
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal BigOperators
namespace LuRowlettLogPotential
noncomputable section

theorem l2NormIntegral {α:Type*} [MeasurableSpace α] {μ:Measure α} (f:Lp ℝ 2 μ):
    ‖f‖^2=∫ x,‖f x‖^2 ∂μ:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>real_inner_self_eq_norm_sq _

theorem l2CoordinateIntegralLocalBound (f:Lp ℝ 2 annulusMeasure) (U:Set ℂ) (hU:U⊆annulus):
    (∫ x in U,‖f x‖^2)≤‖f‖^2:=by
  rw [l2NormIntegral]
  apply integral_mono_measure (Measure.restrict_mono hU le_rfl) (Eventually.of_forall fun _=>sq_nonneg _)
  simpa [ENNReal.toReal_ofNat,Real.rpow_two] using (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num)

theorem vector3CoordinateMemLp {α:Type*} [MeasurableSpace α] {μ:Measure α} (f:Fin 3→α→ℝ)
    (hf:∀ i,MemLp (f i) 2 μ) : MemLp (fun x=>WithLp.toLp 2 (fun i=>f i x):α→Vector3) 2 μ := by
  let E:=PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 3=>ℝ)
  have hpi:MemLp (fun x=>fun i=>f i x) 2 μ:=by
    have h1:MemLp (fun x=>fun i:Fin 3=>if i=0 then f 0 x else 0) 2 μ:=by
      let L:ℝ→L[ℝ](Fin 3→ℝ):=ContinuousLinearMap.pi (fun i=>if i=0 then ContinuousLinearMap.id ℝ ℝ else 0)
      exact (L.comp_memLp' (hf 0)).ae_eq (Eventually.of_forall fun x=>by
        funext i;by_cases hi:i=0 <;> simp [L,hi])
    have h2:MemLp (fun x=>fun i:Fin 3=>if i=1 then f 1 x else 0) 2 μ:=by
      let L:ℝ→L[ℝ](Fin 3→ℝ):=ContinuousLinearMap.pi (fun i=>if i=1 then ContinuousLinearMap.id ℝ ℝ else 0)
      exact (L.comp_memLp' (hf 1)).ae_eq (Eventually.of_forall fun x=>by
        funext i;by_cases hi:i=1 <;> simp [L,hi])
    have h3:MemLp (fun x=>fun i:Fin 3=>if i=2 then f 2 x else 0) 2 μ:=by
      let L:ℝ→L[ℝ](Fin 3→ℝ):=ContinuousLinearMap.pi (fun i=>if i=2 then ContinuousLinearMap.id ℝ ℝ else 0)
      exact (L.comp_memLp' (hf 2)).ae_eq (Eventually.of_forall fun x=>by
        funext i;by_cases hi:i=2 <;> simp [L,hi])
    exact ((h1.add h2).add h3).ae_eq (Eventually.of_forall fun x=>by
      funext i;fin_cases i <;> simp)
  exact E.symm.toContinuousLinearMap.comp_memLp' hpi

theorem vector3NormSqSum (f:Fin 3→ℝ) : ‖(WithLp.toLp 2 f:Vector3)‖^2=∑ i,‖f i‖^2:=by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

theorem vector3StrongL2 {α:Type*} [MeasurableSpace α] {μ:Measure α}
    (f:ℕ→Fin 3→α→ℝ) (g:Fin 3→α→ℝ)
    (hf:∀ n i,MemLp (f n i) 2 μ) (hg:∀ i,MemLp (g i) 2 μ)
    (h:∀ i,Tendsto (fun n=>∫ x,‖f n i x-g i x‖^2 ∂μ) atTop (𝓝 0)):
    Tendsto (fun n=>∫ x,‖(WithLp.toLp 2 (fun i=>f n i x):Vector3)-WithLp.toLp 2 (fun i=>g i x)‖^2 ∂μ) atTop (𝓝 0):=by
  have hEq:∀ n,(∫ x,‖(WithLp.toLp 2 (fun i=>f n i x):Vector3)-WithLp.toLp 2 (fun i=>g i x)‖^2 ∂μ)=
      ∑ i,∫ x,‖f n i x-g i x‖^2 ∂μ:=by
    intro n
    simp_rw [←WithLp.toLp_sub,vector3NormSqSum,Pi.sub_apply]
    exact integral_finset_sum _ (fun i _=>by
      simpa [ENNReal.toReal_ofNat,Real.rpow_two] using ((hf n i).sub (hg i)).integrable_norm_rpow (by norm_num) (by norm_num))
  simp_rw [hEq]
  simpa using tendsto_finset_sum Finset.univ (fun i _=>h i)

#print axioms l2NormIntegral
#print axioms vector3CoordinateMemLp
#print axioms vector3StrongL2
end
end LuRowlettLogPotential
