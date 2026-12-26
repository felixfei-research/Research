import ScottHilbertFourier

namespace ScottActual
noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]

def weightedAmp (A : Space → E) (k:Space) : ℝ := ambientWeight k * ‖A k‖

def fourierSynthesis (A : Space → E) (x:Space) : E :=
  ∫ k : Space, fourierPhase k x • A k

def ampEnergy (A : Space → E) : ℝ := ∫ k : Space, weightedAmp A k ^ 2

theorem weightedAmp_nonneg (A : Space→E) (k:Space) : 0≤weightedAmp A k :=
  mul_nonneg (ambientWeight_pos k).le (norm_nonneg _)

theorem ampEnergy_nonneg (A:Space→E) : 0≤ampEnergy A :=
  integral_nonneg (fun _=>sq_nonneg _)

theorem weightedAmp_cancel (A:Space→E)(k:Space) :
    ambientBase k * weightedAmp A k = ‖A k‖ := by
  unfold ambientBase weightedAmp
  rw [←mul_assoc,inv_mul_cancel₀ (ambientWeight_pos k).ne',one_mul]

theorem weightedAmp_diff_cancel (A:Space→E)(x y k:Space) :
    ambientDiff x y k * weightedAmp A k =
      ‖fourierPhase k x-fourierPhase k y‖ * ‖A k‖ := by
  unfold ambientDiff weightedAmp
  field_simp [(ambientWeight_pos k).ne']

theorem amp_integrable (A:Space→E)(ha:AEStronglyMeasurable A volume)
    (hW:MemLp (weightedAmp A) 2 volume) : Integrable A := by
  have hp : MemLp (fun k => ambientBase k * weightedAmp A k) 1 volume :=
    hW.mul' ambientBase_memLp
  have hi := memLp_one_iff_integrable.mp hp
  have hi' : Integrable (fun k=>‖A k‖) := by
    simpa only [weightedAmp_cancel] using hi
  exact (integrable_norm_iff ha).mp hi'

theorem phase_amp_integrable (A:Space→E)(hA:Integrable A) (x:Space) :
    Integrable (fun k=>fourierPhase k x • A k) := by
  apply Integrable.mono' hA.norm ((phase_continuous x).aestronglyMeasurable.smul hA.1)
  filter_upwards [] with k
  rw [norm_smul,phase_norm,one_mul]

theorem real_L2_product_bound (f g:Space→ℝ) (hf:MemLp f 2 volume)(hg:MemLp g 2 volume)
    (hfpos:∀k,0≤f k)(hgpos:∀k,0≤g k) :
    (∫ k, f k*g k)≤Real.sqrt (∫ k, f k^2)*Real.sqrt (∫ k,g k^2) := by
  have h:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume) Real.HolderConjugate.two_two
    (ae_of_all _ hfpos) (ae_of_all _ hgpos) (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at h
  exact h

theorem synthesis_norm_bound (A:Space→E) (ha:AEStronglyMeasurable A volume)
    (hW:MemLp (weightedAmp A) 2 volume) (x:Space) :
    ‖fourierSynthesis A x‖≤Real.sqrt (6*unitVolume)*Real.sqrt (ampEnergy A) := by
  have h0:=norm_integral_le_integral_norm (μ:=volume) (f:=fun k : Space=>fourierPhase k x • A k)
  have h1 : (∫ k:Space, ‖fourierPhase k x • A k‖) =
      ∫ k,ambientBase k*weightedAmp A k := by
    congr 1
    funext k
    rw [norm_smul,phase_norm,one_mul,weightedAmp_cancel]
  unfold fourierSynthesis
  rw [h1] at h0
  refine h0.trans ((real_L2_product_bound ambientBase _ ambientBase_memLp hW
    ambientBase_nonneg (weightedAmp_nonneg A)).trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ambientBase_square_bound) (Real.sqrt_nonneg _)

theorem synthesis_diff_bound (A:Space→E)(ha:AEStronglyMeasurable A volume)
    (hW:MemLp (weightedAmp A) 2 volume) (x y:Space) :
    ‖fourierSynthesis A x-fourierSynthesis A y‖ ≤
      Real.sqrt (30*unitVolume*dist x y)*Real.sqrt (ampEnergy A) := by
  have hA:=amp_integrable A ha hW
  have hix:=phase_amp_integrable A hA x
  have hiy:=phase_amp_integrable A hA y
  have he :
      fourierSynthesis A x-fourierSynthesis A y =
        ∫ k:Space,(fourierPhase k x-fourierPhase k y) • A k := by
    unfold fourierSynthesis
    rw [←integral_sub hix hiy]
    congr 1
    funext k
    rw [sub_smul]
  rw [he]
  have h0:=norm_integral_le_integral_norm (μ:=volume) (f:=fun k:Space=>(fourierPhase k x-fourierPhase k y) • A k)
  have h1 : (∫ k:Space,‖(fourierPhase k x-fourierPhase k y) • A k‖) =
      ∫ k,ambientDiff x y k*weightedAmp A k := by
    congr 1
    funext k
    rw [norm_smul,weightedAmp_diff_cancel]
  rw [h1] at h0
  have hdiff:=ambientDiff_memLp_bound x y
  refine h0.trans ((real_L2_product_bound (ambientDiff x y) _ hdiff.1 hW
    (ambientDiff_nonneg x y) (weightedAmp_nonneg A)).trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdiff.2) (Real.sqrt_nonneg _)

theorem synthesis_density_bound (A:Space→E)(ha:AEStronglyMeasurable A volume)
    (hW:MemLp (weightedAmp A) 2 volume)(x:Space) :
    ‖fourierSynthesis A x‖^2 ≤ 6*unitVolume*ampEnergy A := by
  have h:=synthesis_norm_bound A ha hW x
  have hN:0≤‖fourierSynthesis A x‖ := norm_nonneg _
  have hR:0≤Real.sqrt (6*unitVolume)*Real.sqrt (ampEnergy A):=mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq:=mul_le_mul h h hN hR
  simp only [←pow_two] at hsq
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) unitVolume_pos.le),Real.sq_sqrt (ampEnergy_nonneg A)] at hsq
  exact hsq

theorem synthesis_density_holder (A:Space→E)(ha:AEStronglyMeasurable A volume)
    (hW:MemLp (weightedAmp A) 2 volume)(x y:Space) :
    |‖fourierSynthesis A x‖^2-‖fourierSynthesis A y‖^2| ≤
      (2*Real.sqrt (6*unitVolume)*Real.sqrt (30*unitVolume))*ampEnergy A*Real.sqrt (dist x y) := by
  let a:=‖fourierSynthesis A x‖
  let b:=‖fourierSynthesis A y‖
  have ha0:0≤a:=norm_nonneg _
  have hb0:0≤b:=norm_nonneg _
  have hxy : |a-b| ≤ ‖fourierSynthesis A x-fourierSynthesis A y‖ :=
    abs_norm_sub_norm_le _ _
  have hD:=synthesis_diff_bound A ha hW x y
  have hS : a+b≤2*Real.sqrt (6*unitVolume)*Real.sqrt (ampEnergy A) := by
    dsimp [a,b]
    linarith [synthesis_norm_bound A ha hW x,synthesis_norm_bound A ha hW y]
  change |a^2-b^2|≤_
  rw [show a^2-b^2=(a+b)*(a-b) by ring,abs_mul,abs_of_nonneg (add_nonneg ha0 hb0)]
  calc
    _ ≤ (2*Real.sqrt (6*unitVolume)*Real.sqrt (ampEnergy A)) *
         (Real.sqrt (30*unitVolume*dist x y)*Real.sqrt (ampEnergy A)) :=
      mul_le_mul hS (hxy.trans hD) (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg (by norm_num) unitVolume_pos.le :0≤30*unitVolume)]
      calc
        _ = (2*Real.sqrt (6*unitVolume)*Real.sqrt (30*unitVolume)*Real.sqrt (dist x y))*(Real.sqrt (ampEnergy A))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (ampEnergy_nonneg A)];ring

end
end ScottActual
#print axioms ScottActual.amp_integrable
#print axioms ScottActual.synthesis_norm_bound
#print axioms ScottActual.synthesis_diff_bound
#print axioms ScottActual.synthesis_density_bound
#print axioms ScottActual.synthesis_density_holder
