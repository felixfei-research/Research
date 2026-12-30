import ASEP1DRankCompletedJointInitialCharacteristic
open Classical Finset BigOperators MeasureTheory Set Filter Topology ProbabilityTheory ENNReal
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem genericWeightedEndpointCharacteristicTransfer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {α:Type*} (l:Filter α)
    (F G X Y:α→ℕ→Ω→ℝ) (hF:∀n i,MemLp (F n i) 2 μ) (hG:∀n i,MemLp (G n i) 2 μ)
    (hX:∀n i,MemLp (X n i) 2 μ) (hY:∀n i,MemLp (Y n i) 2 μ)
    (hL:∀i,Tendsto (fun n=>∫z,|F n i z-X n i z| ∂μ) l (𝓝 0))
    (hM:∀i,Tendsto (fun n=>∫z,|G n i z-Y n i z| ∂μ) l (𝓝 0))
    (W:α→Ω→ℂ) (hW:∀n,AEStronglyMeasurable (W n) μ) (hWn:∀n,∀ᵐz∂μ,‖W n z‖≤1)
    (m:ℕ) (a b:ℕ→ℝ):
    let f:=fun (H J:α→ℕ→Ω→ℝ) (n:α) z=>(∑i∈Finset.range m,
      (a i*(H n (i+1) z-H n i z)+b i*(J n (i+1) z-J n i z)))
    Tendsto (fun n=>‖(∫z,W n z*asepCharacteristicPhase (f F G n z) ∂μ)-(∫z,W n z*asepCharacteristicPhase (f X Y n z) ∂μ)‖) l (𝓝 0):=by
  dsimp only
  let P:=fun (H J:α→ℕ→Ω→ℝ) (n:α) z=>(∑i∈Finset.range m,
      (a i*(H n (i+1) z-H n i z)+b i*(J n (i+1) z-J n i z)))
  let d:=fun n i z=>F n i z-X n i z
  let e:=fun n i z=>G n i z-Y n i z
  have hd:=hL
  have he:=hM
  let Q:=fun (n:α) i z=>|a i| *(|d n (i+1) z|+|d n i z|)+|b i| *(|e n (i+1) z|+|e n i z|)
  have hdI(n:α)(i:ℕ):Integrable (d n i) μ:=((hF _ _).sub (hX _ _)).integrable (by norm_num)
  have heI(n:α)(i:ℕ):Integrable (e n i) μ:=((hG _ _).sub (hY _ _)).integrable (by norm_num)
  have hQI(n:α)(i:ℕ):Integrable (Q n i) μ:=(((hdI _ _).abs.add (hdI _ _).abs).const_mul _).add (((heI _ _).abs.add (heI _ _).abs).const_mul _)
  have hQ(n:α)(i:ℕ):(∫z,Q n i z ∂μ)=|a i| *((∫z,|d n (i+1) z| ∂μ)+(∫z,|d n i z| ∂μ))+|b i| *((∫z,|e n (i+1) z| ∂μ)+(∫z,|e n i z| ∂μ)):=by
    unfold Q
    have H:=integral_add (((hdI n (i+1)).abs.add (hdI n i).abs).const_mul |a i|) (((heI n (i+1)).abs.add (heI n i).abs).const_mul |b i|)
    simp only [Pi.add_apply] at H
    rw [H,integral_const_mul,integral_const_mul]
    exact congrArg₂ (·+·) (congrArg (|a i| *·) (integral_add (hdI n (i+1)).abs (hdI n i).abs)) (congrArg (|b i| *·) (integral_add (heI n (i+1)).abs (heI n i).abs))
  have hQt(i:ℕ):Tendsto (fun n=>∫z,Q n i z ∂μ) l (𝓝 0):=by
    simp_rw [hQ]
    simpa using (((hd (i+1)).add (hd i)).const_mul |a i|).add (((he (i+1)).add (he i)).const_mul |b i|)
  have hSum:Tendsto (fun n=>∑i∈Finset.range m,∫z,Q n i z ∂μ) l (𝓝 0):=by
    simpa using tendsto_finset_sum (Finset.range m) fun i _=>hQt i
  have hPI(H J:α→ℕ→Ω→ℝ)(hH:∀n i,MemLp (H n i) 2 μ)(hJ:∀n i,MemLp (J n i) 2 μ)(n:α):Integrable (P H J n) μ:=
    integrable_finset_sum _ fun i _=>((((hH _ _).sub (hH _ _)).const_mul _).add (((hJ _ _).sub (hJ _ _)).const_mul _)).integrable (by norm_num)
  have hB(n:α)(z:Ω):|P F G n z-P X Y n z|≤∑i∈Finset.range m,Q n i z:=by
    have hEq:P F G n z-P X Y n z=∑i∈Finset.range m,(a i*(d n (i+1) z-d n i z)+b i*(e n (i+1) z-e n i z)):=by
      unfold P
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      unfold d e
      ring
    rw [hEq]
    apply (abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _))
  apply squeeze_zero (fun _=>norm_nonneg _) _ hSum
  intro n
  change ‖(∫z,W n z*asepCharacteristicPhase (P F G n z) ∂μ)-(∫z,W n z*asepCharacteristicPhase (P X Y n z) ∂μ)‖≤_
  have hI:Integrable (fun z=>|P F G n z-P X Y n z|) μ:=((hPI F G hF hG n).sub (hPI X Y hX hY n)).abs
  calc
    _≤∫z,|P F G n z-P X Y n z| ∂μ:=genericWeightedCharacteristicDistance μ _ _ (W n) (hW n) (hWn n) (hPI F G hF hG n).aestronglyMeasurable (hPI X Y hX hY n).aestronglyMeasurable hI
    _≤∫z,∑i∈Finset.range m,Q n i z ∂μ:=integral_mono hI (integrable_finset_sum _ fun i _=>hQI n i) (hB n)
    _=_:=integral_finset_sum _ fun i _=>hQI n i
#print axioms genericWeightedEndpointCharacteristicTransfer
end
end ASEP1D
