import ASEPActualPalmMarkedCylinderIntervalFourthMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmMarkedCylinderScaledGridModulus (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∃C:ℝ,0≤C∧∀T:NNReal,0<T→∀m:ℕ,0<m→∀ε:ℝ,0<ε→
      let D:=T/(m:NNReal)
      let I:=actualPalmMarkedEnvMartingale ρ p V g
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
        {a|∃j:Fin m,∃t:NNReal,t≤D∧ε*Real.sqrt (T:ℝ)< |I ((j.val:NNReal)*D+t) a-I ((j.val:NNReal)*D) a|}
        ≤ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/ε^4):=by
  let J:=‖actualPalmMarkedCylinderBracketObs ρ p V g‖
  let K:=actualPalmMarkedCylinderIncrementBoundConst ρ p V g
  let C:=4*J^2+3*K^2*J
  have hJ:0≤J:=norm_nonneg _
  have hK:0≤K:=by unfold K actualPalmMarkedCylinderIncrementBoundConst;positivity
  have hC:0≤C:=by unfold C;positivity
  have H (r D:NNReal) (ε:ℝ) (hε:0<ε):
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
       {a|∃t:NNReal,t≤D∧ε < |actualPalmMarkedEnvMartingale ρ p V g (r+t) a-actualPalmMarkedEnvMartingale ρ p V g r a|}
       ≤ENNReal.ofReal (C*((D:ℝ)^2+(D:ℝ))/ε^4):=by
    apply (actualPalmMarkedCylinderIntervalFourthMaximal ρ hρ hρ1 p hp hpos V g hg hReal r D ε hε).trans
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    change 4*J^2*(D:ℝ)^2+3*K^2*J*(D:ℝ)≤C*((D:ℝ)^2+(D:ℝ))
    unfold C
    have h1:0≤4*J^2*(D:ℝ):=mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg J)) D.2
    have h2:0≤3*K^2*J*(D:ℝ)^2:=mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg K)) hJ) (sq_nonneg _)
    linarith only [h1,h2]
  refine ⟨C,hC,?_⟩
  intro T hT m hm ε hε D I
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let E:=fun j:Fin m=>{a|∃t:NNReal,t≤D∧ε*Real.sqrt (T:ℝ)< |I ((j.val:NNReal)*D+t) a-I ((j.val:NNReal)*D) a|}
  have ht:0<(T:ℝ):=by exact_mod_cast hT
  have hm':0<(m:ℝ):=by exact_mod_cast hm
  have he:0<ε*Real.sqrt (T:ℝ):=mul_pos hε (Real.sqrt_pos.2 ht)
  have hd:0≤(D:ℝ):=D.2
  let R:=C*((D:ℝ)^2+(D:ℝ))/(ε*Real.sqrt (T:ℝ))^4
  have hR:0≤R:=by unfold R;positivity
  change μ {a|∃j:Fin m,a∈E j}≤_
  rw [show {a|∃j:Fin m,a∈E j}=⋃j:Fin m,E j by ext a;simp]
  apply (measure_iUnion_fintype_le μ E).trans
  calc
    (∑j:Fin m,μ (E j))≤∑j:Fin m,ENNReal.ofReal R:=Finset.sum_le_sum (fun j _=>H _ D _ he)
    _=ENNReal.ofReal ((m:ℝ)*R):=by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    _=ENNReal.ofReal (C*(1/(m:ℝ)+1/(T:ℝ))/ε^4):=by
      congr 1
      unfold R D
      push_cast
      rw [mul_pow,show (Real.sqrt (T:ℝ))^4=(T:ℝ)^2 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt ht.le]]
      field_simp

#print axioms actualPalmMarkedCylinderScaledGridModulus
end
end ASEPTwoPin
