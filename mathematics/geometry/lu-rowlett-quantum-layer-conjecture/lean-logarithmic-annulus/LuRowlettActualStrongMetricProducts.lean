import LuRowlettActualWeakPoissonGradient
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem l2InnerDifferenceBound {α:Type*} [MeasurableSpace α] {m:Measure α}
    (u v u' v':α→E) (hu:MemLp u 2 m) (hv:MemLp v 2 m)
    (hu':MemLp u' 2 m) (hv':MemLp v' 2 m) :
    Integrable (fun x=>|⟪u x,v x⟫_ℝ-⟪u' x,v' x⟫_ℝ|) m ∧
    (∫ x,|⟪u x,v x⟫_ℝ-⟪u' x,v' x⟫_ℝ| ∂m)≤
      Real.sqrt (∫ x,‖u x-u' x‖^2 ∂m)*Real.sqrt (∫ x,‖v x‖^2 ∂m)+
      Real.sqrt (∫ x,‖u' x‖^2 ∂m)*Real.sqrt (∫ x,‖v x-v' x‖^2 ∂m) := by
  let A:=fun x=>‖u x-u' x‖*‖v x‖
  let B:=fun x=>‖u' x‖*‖v x-v' x‖
  have ha:MemLp (fun x=>‖u x-u' x‖) 2 m:=(hu.sub hu').norm
  have hb:MemLp (fun x=>‖v x-v' x‖) 2 m:=(hv.sub hv').norm
  have hA:Integrable A m:=ha.integrable_mul hv.norm
  have hB:Integrable B m:=hu'.norm.integrable_mul hb
  have hpoint:∀ x,|⟪u x,v x⟫_ℝ-⟪u' x,v' x⟫_ℝ|≤A x+B x:=by
    intro x
    rw [show ⟪u x,v x⟫_ℝ-⟪u' x,v' x⟫_ℝ=⟪u x-u' x,v x⟫_ℝ+⟪u' x,v x-v' x⟫_ℝ by rw [inner_sub_left,inner_sub_right]; ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
  have hI:Integrable (fun x=>|⟪u x,v x⟫_ℝ-⟪u' x,v' x⟫_ℝ|) m:=(hA.add hB).mono'
    (continuous_abs.comp_aestronglyMeasurable ((hu.aestronglyMeasurable.inner hv.aestronglyMeasurable).sub
      (hu'.aestronglyMeasurable.inner hv'.aestronglyMeasurable)))
    (Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_abs]; exact hpoint x))
  refine ⟨hI,?_⟩
  have hAb:∫ x,A x ∂m≤Real.sqrt (∫ x,‖u x-u' x‖^2 ∂m)*Real.sqrt (∫ x,‖v x‖^2 ∂m):=by
    simpa [A,abs_mul,abs_of_nonneg (norm_nonneg _)] using cauchyIntegralProducts (fun x=>‖u x-u' x‖) (fun x=>‖v x‖) ha hv.norm
  have hBb:∫ x,B x ∂m≤Real.sqrt (∫ x,‖u' x‖^2 ∂m)*Real.sqrt (∫ x,‖v x-v' x‖^2 ∂m):=by
    simpa [B,abs_mul,abs_of_nonneg (norm_nonneg _)] using cauchyIntegralProducts (fun x=>‖u' x‖) (fun x=>‖v x-v' x‖) hu'.norm hb
  calc
    _≤∫ x,A x+B x ∂m:=integral_mono hI (hA.add hB) hpoint
    _=_+_:=integral_add hA hB
    _≤_:=add_le_add hAb hBb

theorem strongL2InnerL1 {α ι:Type*} [MeasurableSpace α] {m:Measure α} {l:Filter ι}
    (u v:ι→α→E) (u' v':α→E)
    (hu:∀ i,MemLp (u i) 2 m) (hv:∀ i,MemLp (v i) 2 m)
    (hu':MemLp u' 2 m) (hv':MemLp v' 2 m)
    (hut:Tendsto (fun i=>∫ x,‖u i x-u' x‖^2 ∂m) l (𝓝 0))
    (hvt:Tendsto (fun i=>∫ x,‖v i x-v' x‖^2 ∂m) l (𝓝 0))
    (M:ℝ) (hMv:∀ᶠ i in l,(∫ x,‖v i x‖^2 ∂m)≤M) :
    Tendsto (fun i=>∫ x,|⟪u i x,v i x⟫_ℝ-⟪u' x,v' x⟫_ℝ| ∂m) l (𝓝 0) := by
  have hbound:∀ᶠ i in l,(∫ x,|⟪u i x,v i x⟫_ℝ-⟪u' x,v' x⟫_ℝ| ∂m)≤
      Real.sqrt (∫ x,‖u i x-u' x‖^2 ∂m)*Real.sqrt M+
      Real.sqrt (∫ x,‖u' x‖^2 ∂m)*Real.sqrt (∫ x,‖v i x-v' x‖^2 ∂m):=by
    filter_upwards [hMv] with i hi
    exact (l2InnerDifferenceBound _ _ _ _ (hu i) (hv i) hu' hv').2.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _)) _)
  have hS1:Tendsto (fun i=>Real.sqrt (∫ x,‖u i x-u' x‖^2 ∂m)) l (𝓝 0):=
    by simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hut
  have hS2:Tendsto (fun i=>Real.sqrt (∫ x,‖v i x-v' x‖^2 ∂m)) l (𝓝 0):=
    by simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hvt
  have hT:Tendsto (fun i=>Real.sqrt (∫ x,‖u i x-u' x‖^2 ∂m)*Real.sqrt M+
      Real.sqrt (∫ x,‖u' x‖^2 ∂m)*Real.sqrt (∫ x,‖v i x-v' x‖^2 ∂m)) l (𝓝 0):=
    by simpa using (hS1.mul tendsto_const_nhds).add (tendsto_const_nhds.mul hS2)
  exact squeeze_zero' (Eventually.of_forall (fun i=>integral_nonneg (fun _=>abs_nonneg _))) hbound hT

#print axioms l2InnerDifferenceBound
#print axioms strongL2InnerL1
end
end LuRowlettLogPotential
