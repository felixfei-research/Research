import ASEPGenericScaledEndpointL1
import ASEPGenericCharacteristicPhaseDistance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepGenericTwoAxisCharacteristicTransfer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (F G X Y:NNReal→Ω→ℝ) (hF:∀t,MemLp (F t) 2 μ) (hG:∀t,MemLp (G t) 2 μ)
    (hX:∀t,MemLp (X t) 2 μ) (hY:∀t,MemLp (Y t) 2 μ)
    (h0:∀ᵐz∂μ,F 0 z=X 0 z∧G 0 z=Y 0 z)
    (hL:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫z,(F T z-X T z)^2 ∂μ)) atTop (𝓝 0))
    (hM:Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫z,(G T z-Y T z)^2 ∂μ)) atTop (𝓝 0))
    (m:ℕ) (a b:ℕ→ℝ) (T:ℕ→NNReal):
    let f:=fun (H J:NNReal→Ω→ℝ) (n:ℕ) z=>(n:ℝ)⁻¹*(∑i∈Finset.range m,
      (a i*(H (((n^2:ℕ):NNReal)*T (i+1)) z-H (((n^2:ℕ):NNReal)*T i) z)+
       b i*(J (((n^2:ℕ):NNReal)*T (i+1)) z-J (((n^2:ℕ):NNReal)*T i) z)))
    Tendsto (fun n:ℕ=>‖(∫z,asepCharacteristicPhase (f F G n z) ∂μ)-(∫z,asepCharacteristicPhase (f X Y n z) ∂μ)‖) atTop (𝓝 0):=by
  dsimp only
  let R:=fun n:ℕ=>((n^2:ℕ):NNReal)
  let P:=fun (H J:NNReal→Ω→ℝ) (n:ℕ) z=>(n:ℝ)⁻¹*(∑i∈Finset.range m,
      (a i*(H (R n*T (i+1)) z-H (R n*T i) z)+b i*(J (R n*T (i+1)) z-J (R n*T i) z)))
  let d:=fun (n:ℕ) i z=>(n:ℝ)⁻¹*(F (R n*T i) z-X (R n*T i) z)
  let e:=fun (n:ℕ) i z=>(n:ℝ)⁻¹*(G (R n*T i) z-Y (R n*T i) z)
  have hd(i:ℕ):Tendsto (fun n=>∫z,|d n i z| ∂μ) atTop (𝓝 0):=asepGenericScaledEndpointL1 μ F X hF hX (h0.mono fun z hz=>hz.1) hL (T i)
  have he(i:ℕ):Tendsto (fun n=>∫z,|e n i z| ∂μ) atTop (𝓝 0):=asepGenericScaledEndpointL1 μ G Y hG hY (h0.mono fun z hz=>hz.2) hM (T i)
  let Q:=fun (n:ℕ) i z=>|a i| *(|d n (i+1) z|+|d n i z|)+|b i| *(|e n (i+1) z|+|e n i z|)
  have hdI(n i:ℕ):Integrable (d n i) μ:=(((hF _).sub (hX _)).const_mul _).integrable (by norm_num)
  have heI(n i:ℕ):Integrable (e n i) μ:=(((hG _).sub (hY _)).const_mul _).integrable (by norm_num)
  have hQI(n i:ℕ):Integrable (Q n i) μ:=(((hdI _ _).abs.add (hdI _ _).abs).const_mul _).add (((heI _ _).abs.add (heI _ _).abs).const_mul _)
  have hQ(n i:ℕ):(∫z,Q n i z ∂μ)=|a i| *((∫z,|d n (i+1) z| ∂μ)+(∫z,|d n i z| ∂μ))+|b i| *((∫z,|e n (i+1) z| ∂μ)+(∫z,|e n i z| ∂μ)):=by
    unfold Q
    have H:=integral_add (((hdI n (i+1)).abs.add (hdI n i).abs).const_mul |a i|) (((heI n (i+1)).abs.add (heI n i).abs).const_mul |b i|)
    simp only [Pi.add_apply] at H
    rw [H,integral_const_mul,integral_const_mul]
    exact congrArg₂ (·+·) (congrArg (|a i| *·) (integral_add (hdI n (i+1)).abs (hdI n i).abs)) (congrArg (|b i| *·) (integral_add (heI n (i+1)).abs (heI n i).abs))
  have hQt(i:ℕ):Tendsto (fun n=>∫z,Q n i z ∂μ) atTop (𝓝 0):=by
    simp_rw [hQ]
    simpa using (((hd (i+1)).add (hd i)).const_mul |a i|).add (((he (i+1)).add (he i)).const_mul |b i|)
  have hSum:Tendsto (fun n=>∑i∈Finset.range m,∫z,Q n i z ∂μ) atTop (𝓝 0):=by
    simpa using tendsto_finset_sum (Finset.range m) fun i _=>hQt i
  have hPI(H J:NNReal→Ω→ℝ)(hH:∀t,MemLp (H t) 2 μ)(hJ:∀t,MemLp (J t) 2 μ)(n:ℕ):Integrable (P H J n) μ:=
    (integrable_finset_sum _ fun i _=>((((hH _).sub (hH _)).const_mul _).add (((hJ _).sub (hJ _)).const_mul _)).integrable (by norm_num)).const_mul _
  have hB(n:ℕ)(z:Ω):|P F G n z-P X Y n z|≤∑i∈Finset.range m,Q n i z:=by
    have hEq:P F G n z-P X Y n z=∑i∈Finset.range m,(a i*(d n (i+1) z-d n i z)+b i*(e n (i+1) z-e n i z)):=by
      unfold P
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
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
  change ‖(∫z,asepCharacteristicPhase (P F G n z) ∂μ)-(∫z,asepCharacteristicPhase (P X Y n z) ∂μ)‖≤_
  have hI:Integrable (fun z=>|P F G n z-P X Y n z|) μ:=((hPI F G hF hG n).sub (hPI X Y hX hY n)).abs
  calc
    _≤∫z,|P F G n z-P X Y n z| ∂μ:=asepGenericCharacteristicIntegralDistance μ _ _ (hPI F G hF hG n).aestronglyMeasurable (hPI X Y hX hY n).aestronglyMeasurable hI
    _≤∫z,∑i∈Finset.range m,Q n i z ∂μ:=integral_mono hI (integrable_finset_sum _ fun i _=>hQI n i) (hB n)
    _=_:=integral_finset_sum _ fun i _=>hQI n i
#print axioms asepGenericTwoAxisCharacteristicTransfer
end
end ASEPTwoPin
