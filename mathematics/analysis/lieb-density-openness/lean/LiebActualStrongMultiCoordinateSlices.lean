import LiebActualComplexWavefunctionMarginal

/-! A full retained spatial variable consists of multiple scalar
coordinates. Disintegrate the actual product Sobolev approximation:
a common subsequence converges strongly in the value and one-coordinate
derivative fibres for almost every remaining retained coordinate. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace LiebFiniteSpinSewing
variable {Z X V : Type*} [MeasurableSpace Z] [MeasurableSpace X]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (μ : Measure Z) (ν : Measure X) [SFinite μ] [SFinite ν]

theorem actual_product_strong_slice_error_integrable
    (F G : Z×X→V) (hF : MemLp F 2 (μ.prod ν)) (hG : MemLp G 2 (μ.prod ν)) :
    Integrable (fun z=>∫ x,‖F (z,x)-G (z,x)‖^2 ∂ν) μ ∧
      (∫ z,∫ x,‖F (z,x)-G (z,x)‖^2 ∂ν ∂μ)=∫ p,‖F p-G p‖^2 ∂μ.prod ν := by
  have hI := (memLp_two_iff_integrable_sq_norm (hF.sub hG).aestronglyMeasurable).mp (hF.sub hG)
  exact ⟨hI.integral_prod_left,(integral_prod _ hI).symm⟩

theorem actual_product_strong_two_jet_slice_subsequence
    (F D : ℕ→Z×X→V) (f d : Z×X→V)
    (hF : ∀ n,MemLp (F n) 2 (μ.prod ν)) (hD : ∀ n,MemLp (D n) 2 (μ.prod ν))
    (hf : MemLp f 2 (μ.prod ν)) (hd : MemLp d 2 (μ.prod ν))
    (hS : Tendsto (fun n=>∫ p,‖F n p-f p‖^2 ∂μ.prod ν) atTop (𝓝 0))
    (hSd : Tendsto (fun n=>∫ p,‖D n p-d p‖^2 ∂μ.prod ν) atTop (𝓝 0)) :
    ∃ ns : ℕ→ℕ,StrictMono ns ∧ ∀ᵐ z ∂μ,
      MemLp (fun x=>f (z,x)) 2 ν ∧ MemLp (fun x=>d (z,x)) 2 ν ∧
      (∀ n,MemLp (fun x=>F (ns n) (z,x)) 2 ν) ∧
      (∀ n,MemLp (fun x=>D (ns n) (z,x)) 2 ν) ∧
      Tendsto (fun n=>∫ x,‖F (ns n) (z,x)-f (z,x)‖^2 ∂ν) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫ x,‖D (ns n) (z,x)-d (z,x)‖^2 ∂ν) atTop (𝓝 0) := by
  let A (n : ℕ) (z : Z) := ∫ x,‖F n (z,x)-f (z,x)‖^2 ∂ν
  let B (n : ℕ) (z : Z) := ∫ x,‖D n (z,x)-d (z,x)‖^2 ∂ν
  have hA (n z) : 0≤A n z := integral_nonneg (fun _=>sq_nonneg _)
  have hB (n z) : 0≤B n z := integral_nonneg (fun _=>sq_nonneg _)
  let C (n : ℕ) (z : Z) := Real.sqrt (A n z+B n z)
  have hSq (n z) : ‖C n z-(0:ℝ)‖^2=A n z+B n z := by
    simp only [C,sub_zero,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (add_nonneg (hA n z) (hB n z))]
  have hIA (n) := (actual_product_strong_slice_error_integrable μ ν (F n) f (hF n) hf).1
  have hIB (n) := (actual_product_strong_slice_error_integrable μ ν (D n) d (hD n) hd).1
  have hIC (n) : Integrable (fun z=>‖C n z-(0:ℝ)‖^2) μ := by
    simp_rw [hSq]
    exact (hIA n).add (hIB n)
  have hSC : Tendsto (fun n=>∫ z,‖C n z-(0:ℝ)‖^2 ∂μ) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫ z,‖C n z-(0:ℝ)‖^2 ∂μ)=
        (∫ p,‖F n p-f p‖^2 ∂μ.prod ν)+(∫ p,‖D n p-d p‖^2 ∂μ.prod ν) := by
      simp_rw [hSq]
      rw [integral_add (hIA n) (hIB n),(actual_product_strong_slice_error_integrable μ ν (F n) f (hF n) hf).2,
        (actual_product_strong_slice_error_integrable μ ν (D n) d (hD n) hd).2]
    simp_rw [he]
    simpa using hS.add hSd
  obtain ⟨ns,hns,hAe⟩ := (actual_L2_error_tendstoInMeasure_without_limit_measurability μ C (fun _=>0) hIC hSC).exists_seq_tendsto_ae
  have hFA : ∀ᵐ z ∂μ,∀ n,MemLp (fun x=>F n (z,x)) 2 ν :=
    ae_all_iff.mpr (fun n=>actual_Hilbert_fibre_L2_ae μ ν (F n) (hF n))
  have hDA : ∀ᵐ z ∂μ,∀ n,MemLp (fun x=>D n (z,x)) 2 ν :=
    ae_all_iff.mpr (fun n=>actual_Hilbert_fibre_L2_ae μ ν (D n) (hD n))
  refine ⟨ns,hns,?_⟩
  filter_upwards [hAe,hFA,hDA,actual_Hilbert_fibre_L2_ae μ ν f hf,actual_Hilbert_fibre_L2_ae μ ν d hd] with z hz hFz hDz hfz hdz
  have hL : Tendsto (fun n=>A (ns n) z+B (ns n) z) atTop (𝓝 0) := by
    have hh := hz.pow 2
    simpa only [C,Real.sq_sqrt (add_nonneg (hA _ _) (hB _ _)),zero_pow (by norm_num : (2:ℕ)≠0)] using hh
  refine ⟨hfz,hdz,fun n=>hFz (ns n),fun n=>hDz (ns n),?_,?_⟩
  · exact squeeze_zero (fun n=>hA (ns n) z) (fun n=>le_add_of_nonneg_right (hB (ns n) z)) hL
  · exact squeeze_zero (fun n=>hB (ns n) z) (fun n=>le_add_of_nonneg_left (hA (ns n) z)) hL

#print axioms actual_product_strong_slice_error_integrable
#print axioms actual_product_strong_two_jet_slice_subsequence
end LiebFiniteSpinSewing

