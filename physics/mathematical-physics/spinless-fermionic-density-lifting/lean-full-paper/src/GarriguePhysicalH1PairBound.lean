import GarrigueWeightedGraphClosure
import GarriguePhysicalPairAE
import LiebActualH1SmoothCore

noncomputable section
open scoped ENNReal NNReal Topology BigOperators ContDiff
open MeasureTheory Filter Set
namespace GarrigueFull
open LiebFiniteSpinSewing
variable {N d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
local notation "E" => (Fin (d+1)→ℝ)
local notation "X" => (Fin (N+1)→E)
local notation "Z" => ActualH1Ambient N d H

def physicalPairWeight (w:E→ℝ≥0∞) (i j:Fin (N+1)) (x:X) := w (x i-x j)

theorem physical_pairWeight_measurable {w:E→ℝ≥0∞} (hw:Measurable w) (i j:Fin (N+1)) :
    Measurable (physicalPairWeight w i j) := hw.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))

theorem physical_pairWeight_finite {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) (i j:Fin (N+1)) (hij:i≠j) :
    ∀ᵐ x ∂volume,physicalPairWeight w i j x≠⊤ :=
  physical_pair_ae (fun x=>w x≠⊤) (hw (measurableSet_singleton (⊤:ℝ≥0∞)) |>.compl) hf i j hij

theorem physical_pairForm_test {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    {C:ℝ≥0∞} (h:SmoothPotentialBound (H:=H) volume w C)
    (i j:Fin (N+1)) (hij:i≠j) (f:ActualH1SmoothTest (H:=H) Ω) :
    weightedSquareLIntegral (μ:=volume) (physicalPairWeight w i j) f.ambient.1 ≤
      C*graphSquaredBound (((d+1:ℕ):ℝ≥0∞)^2) f.ambient := by
  have hF := actual_H1_test_memLp f
  rw [weightedSquare_ae_congr (physicalPairWeight w i j) (show (f.ambient.1 : X→H)=ᵐ[volume] f.value from hF.1.coeFn_toLp)]
  have hV : (∫⁻ x,‖f.value x‖ₑ^(2:ℝ))=‖f.ambient.1‖ₑ^(2:ℝ) := by
    rw [←lp_square_lintegral]
    exact lintegral_congr_ae (hF.1.coeFn_toLp.symm.mono fun x hx=>congrArg (fun v:H=>‖v‖ₑ^(2:ℝ)) hx)
  have hJ (l:Fin (d+1)) : (∫⁻ x,‖f.jet (i,l) x‖ₑ^(2:ℝ))=‖f.ambient.2 (i,l)‖ₑ^(2:ℝ) := by
    rw [←lp_square_lintegral]
    exact lintegral_congr_ae ((hF.2 (i,l)).coeFn_toLp.symm.mono fun x hx=>congrArg (fun v:H=>‖v‖ₑ^(2:ℝ)) hx)
  have hD : (∫⁻ x,physicalSlotSquaredJet f.value i x)≤∑ l:Fin (N+1)×Fin (d+1),‖f.ambient.2 l‖ₑ^(2:ℝ) := by
    unfold physicalSlotSquaredJet
    rw [lintegral_finset_sum]
    · change (∑ l:Fin (d+1),∫⁻ x,‖f.jet (i,l) x‖ₑ^(2:ℝ))≤_
      simp_rw [hJ]
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (f:=fun k:Fin (N+1)=>∑ l:Fin (d+1),‖f.ambient.2 (k,l)‖ₑ^(2:ℝ)) (fun _ _=>zero_le _) (Finset.mem_univ i)
    · intro l _
      exact ((actual_H1_test_jet_smooth f (i,l)).continuous.enorm.measurable.pow_const _)
  have hf := physical_pairForm_smooth hw h f.value (f.smooth.of_le (by simp)) f.compact i j hij
  rw [hV] at hf
  exact hf.trans (mul_le_mul_left' (add_le_add_left (mul_le_mul_left' hD _) _) _)

theorem physical_pairForm_H1 {Ω:Set X} {w:E→ℝ≥0∞} (hw:Measurable w)
    (hf:∀ᵐ x ∂volume,w x≠⊤) {C:ℝ≥0∞} (hC:C≠⊤)
    (h:SmoothPotentialBound (H:=H) volume w C) (i j:Fin (N+1)) (hij:i≠j)
    {z:Z} (hz:z∈actualH1ZeroSet Ω) :
    weightedSquareLIntegral (μ:=volume) (physicalPairWeight w i j) z.1 ≤
      C*graphSquaredBound (((d+1:ℕ):ℝ≥0∞)^2) z := by
  apply weighted_graph_closure_bound _ (physical_pairWeight_measurable hw i j).aemeasurable
    (physical_pairWeight_finite hw hf i j hij) hC (by simp) _ hz
  rintro z ⟨f,rfl⟩
  exact physical_pairForm_test hw h i j hij f

#print axioms physical_pairWeight_measurable
#print axioms physical_pairWeight_finite
#print axioms physical_pairForm_test
#print axioms physical_pairForm_H1
end GarrigueFull
