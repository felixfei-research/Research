import NativeFockR180
noncomputable section
set_option maxHeartbeats 1800000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

def physicalRieszWeight (p:ℕ)(x:PhysSpace):ℝ:=(‖x‖^p)⁻¹

theorem physical_riesz_weight_nonneg (p:ℕ)(x:PhysSpace):0≤physicalRieszWeight p x:=by unfold physicalRieszWeight;positivity

theorem physical_riesz_schwartz_integrable (f:𝓢(PhysSpace,ℂ))(p:ℕ)(hp:1≤p)(hp2:p≤2):
    Integrable (fun x=>physicalRieszWeight p x*‖f x‖) volume:=by
  let C:=SchwartzMap.seminorm ℝ 0 0 f
  let core:=fun x:PhysSpace=>(Iic (1:ℝ)).indicator (fun r:ℝ=>(r^2)⁻¹) ‖x‖
  have hcore:Integrable core volume:=physical_radial_core_integrable 1 (by norm_num)
  have hdom:Integrable (fun x=>C*core x+‖f x‖) volume:=(hcore.const_mul C).add f.integrable.norm
  apply hdom.mono'
  · exact (((continuous_norm.pow p).measurable.inv).aestronglyMeasurable).mul f.continuous.norm.aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (physical_riesz_weight_nonneg p x) (norm_nonneg _))]
    have hC':‖f x‖≤C:=SchwartzMap.norm_le_seminorm ℝ f x
    let r:=‖x‖
    have hr:0≤r:=norm_nonneg _
    by_cases hx:r≤1
    · have hc:core x=(r^2)⁻¹:=indicator_of_mem (show ‖x‖∈Iic (1:ℝ) from hx) _
      rw [hc]
      have hR:physicalRieszWeight p x≤(r^2)⁻¹:=by
        unfold physicalRieszWeight
        change (r^p)⁻¹≤(r^2)⁻¹
        by_cases h0:r=0
        · rw [h0,zero_pow (by omega:p≠0),zero_pow (by norm_num:2≠0)]
        · have hr':0<r:=lt_of_le_of_ne hr (Ne.symm h0)
          apply (inv_le_inv₀ (pow_pos hr' _) (pow_pos hr' _)).mpr
          have hCases:p=1∨p=2:=by omega
          rcases hCases with rfl|rfl
          · rw [pow_one,pow_two]
            exact mul_le_of_le_one_right hr hx
          · rfl
      calc
        _≤(r^2)⁻¹*‖f x‖:=mul_le_mul_of_nonneg_right hR (norm_nonneg _)
        _≤(r^2)⁻¹*C:=mul_le_mul_of_nonneg_left hC' (by positivity)
        _≤_:=by rw [mul_comm];exact le_add_of_nonneg_right (norm_nonneg _)
    · have hc:core x=0:=indicator_of_notMem (show ‖x‖∉Iic (1:ℝ) from hx) _
      rw [hc,mul_zero,zero_add]
      have hR:physicalRieszWeight p x≤1:=by
        unfold physicalRieszWeight
        rw [inv_le_one₀ (pow_pos (lt_trans zero_lt_one (lt_of_not_ge hx)) _)]
        exact one_le_pow₀ (le_of_lt (lt_of_not_ge hx))
      exact mul_le_of_le_one_left (norm_nonneg _) hR

theorem physical_riesz_schwartz_complex_integrable (f:𝓢(PhysSpace,ℂ))(p:ℕ)(hp:1≤p)(hp2:p≤2):
    Integrable (fun x=>(physicalRieszWeight p x:ℂ)*f x) volume:=by
  apply (physical_riesz_schwartz_integrable f p hp hp2).mono'
  · exact (Complex.continuous_ofReal.measurable.comp ((continuous_norm.pow p).measurable.inv)).aestronglyMeasurable.mul f.continuous.aestronglyMeasurable
  · filter_upwards with x
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (physical_riesz_weight_nonneg p x)]

end NeutralFrohlichFock
