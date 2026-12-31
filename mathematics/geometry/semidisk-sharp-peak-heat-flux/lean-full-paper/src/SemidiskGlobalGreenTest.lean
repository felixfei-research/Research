import SemidiskGroundWeakPDE
import SemidiskGraphProduct
noncomputable section
open Set Filter MeasureTheory EndoJordan EndoConnected
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace SemidiskPhysical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem compact_cont_bounded {E:Type*} [NormedAddCommGroup E] {f:Point→E} (hf:Continuous f)
    (hc:HasCompactSupport f) : ∃ C:ℝ,0≤C ∧ ∀ z,‖f z‖≤C := by
  obtain ⟨M,hM⟩:=hc.bddAbove_image hf.norm.continuousOn
  refine ⟨max 0 M,le_max_left _ _,fun z=>?_⟩
  by_cases hz:z∈Function.support f
  · exact (hM ⟨z,subset_tsupport f hz,rfl⟩).trans (le_max_right _ _)
  · rw [Function.notMem_support.mp hz,norm_zero];exact le_max_left _ _

theorem compact_test_bounds {φ:Point→ℝ} (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) :
    ∃ C:ℝ,0≤C ∧ (∀ z,|φ z|≤C) ∧ (∀ z,‖actualGradient φ z‖≤C) := by
  obtain ⟨M,hM,h1⟩:=compact_cont_bounded hφ.continuous hc
  obtain ⟨N,hN,h2⟩:=compact_cont_bounded (endo_actual_gradient_cont (hφ.of_le (by simp))) (endo_actual_gradient_support hc)
  refine ⟨max M N,hM.trans (le_max_left _ _),fun z=>?_,fun z=>(h2 z).trans (le_max_right _ _)⟩
  exact (h1 z).trans (le_max_left _ _)

theorem physical_green_test {Ω:Set Point} (u:H10 Ω) (φ:Point→ℝ)
    (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) :
    (∫ z,mass Ω u z*planarLaplacian φ z)= -(∫ z,⟪actualGradient φ z,grad Ω u z⟫_ℝ) := by
  have he : ∀ᵐ z ∂(volume:Measure Point),∀ i : Fin 2,(endoGradComponent i (grad Ω u)) z=(grad Ω u z) i := by
    rw [ae_all_iff]; intro i; exact (EuclideanSpace.proj (𝕜:=ℝ) i).coeFn_compLpL _
  have hg:(∫ z,⟪actualGradient φ z,grad Ω u z⟫_ℝ)=
      ∫ z,∑ i : Fin 2,(endoGradComponent i (grad Ω u)) z*fderiv ℝ φ z (axis i) := by
    apply integral_congr_ae
    filter_upwards [he] with z he
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [he i]
    fin_cases i <;> rfl
  have h1 (i:Fin 2):Integrable (fun z=>(endoGradComponent i (grad Ω u)) z*fderiv ℝ φ z (axis i)) :=
    (Lp.memLp (endoGradComponent i (grad Ω u))).integrable_mul (q:=2)
      ((contDiff_partial hφ i).continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (axis i)))
  have h2 (i:Fin 2):Integrable (fun z=>mass Ω u z*fderiv ℝ (fun w=>fderiv ℝ φ w (axis i)) z (axis i)) :=
    (Lp.memLp (mass Ω u)).integrable_mul (q:=2) ((contDiff_partial (contDiff_partial hφ i) i).continuous.memLp_of_hasCompactSupport ((hc.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis i)))
  have hW (i:Fin 2):=(weakJet_integral Ω u (fun z=>fderiv ℝ φ z (axis i)) (contDiff_partial hφ i) (hc.fderiv_apply ℝ (axis i)) i)
  rw [hg,integral_finset_sum _ (fun i _=>h1 i)]
  simp only [planarLaplacian,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _=>h2 i)]
  have h0 : (∑ i :Fin 2,(∫ z,mass Ω u z*fderiv ℝ (fun w=>fderiv ℝ φ w (axis i)) z (axis i)))+
      (∑ i :Fin 2,(∫ z,(endoGradComponent i (grad Ω u)) z*fderiv ℝ φ z (axis i)))=0 := by
    rw [←Finset.sum_add_distrib];simp_rw [hW,Finset.sum_const_zero]
  linarith

theorem physical_green_test_full {Ω:Set Point} (u:H10 Ω) (φ:Point→ℝ)
    (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) :
    (∫ z,mass Ω u z*(planarLaplacian φ z+firstLambda Ω*φ z))=
      firstLambda Ω*(∫ z,mass Ω u z*φ z)-(∫ z,⟪actualGradient φ z,grad Ω u z⟫_ℝ) := by
  have h1(i:Fin 2):Integrable (fun z=>mass Ω u z*fderiv ℝ (fun w=>fderiv ℝ φ w (axis i)) z (axis i)) :=
    (Lp.memLp (mass Ω u)).integrable_mul (q:=2) ((contDiff_partial (contDiff_partial hφ i) i).continuous.memLp_of_hasCompactSupport ((hc.fderiv_apply ℝ (axis i)).fderiv_apply ℝ (axis i)))
  have hh:Integrable (fun z=>mass Ω u z*planarLaplacian φ z) := by
    simp only [planarLaplacian,Finset.mul_sum]
    exact integrable_finset_sum _ (fun i _=>h1 i)
  have hm:Integrable (fun z=>mass Ω u z*φ z):=(Lp.memLp (mass Ω u)).integrable_mul (q:=2) (hφ.continuous.memLp_of_hasCompactSupport hc)
  have hj:Integrable (fun z=>mass Ω u z*(firstLambda Ω*φ z)) := by
    convert hm.const_mul (firstLambda Ω) using 1 <;> funext z <;> ring
  simp only [mul_add]
  rw [integral_add hh hj,physical_green_test u φ hφ hc]
  have hc':(∫ z,mass Ω u z*(firstLambda Ω*φ z))=firstLambda Ω*∫ z,mass Ω u z*φ z := by
    rw [←integral_const_mul];congr 1;funext z;ring
  rw [hc'];ring

#print axioms compact_test_bounds
#print axioms physical_green_test_full
end SemidiskPhysical
