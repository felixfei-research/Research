import ASEPFiniteRangeMarkedCylinderBracketSquareCandidate
import ASEPActualPalmMarkedCylinderBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedCylinderBracketSquareMartingale (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    (∀t,@StronglyMeasurable _ _ _ ((asepFiniteRangeMarkedNaturalPast D) t) (asepFiniteRangeMarkedCylinderSquareMinusBracket D ρ p V g t))∧
    (∀t,Integrable (asepFiniteRangeMarkedCylinderSquareMinusBracket D ρ p V g t) μ)∧
    ∀s t:NNReal,s≤t→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) B→
      (∫a in B,asepFiniteRangeMarkedCylinderSquareMinusBracket D ρ p V g t a ∂μ)=
      ∫a in B,asepFiniteRangeMarkedCylinderSquareMinusBracket D ρ p V g s a ∂μ:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  refine ⟨fun t=>?_,fun t=>?_,?_⟩
  · letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=(asepFiniteRangeMarkedNaturalPast D) t
    exact ((asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g t).pow 2).sub (asepFiniteRangeMarkedAdaptedSupIntegralMeasurable D _ t)
  · exact (asepFiniteRangeMarkedEnvMartingaleSquareIntegrable D ρ hρ hρ1 p hp hpos V g t).sub (asepFiniteRangeMarkedCylinderBracketIntegrable D ρ hρ hρ1 p hp hpos V g t)
  intro s t hst B hB
  let Φ:=fun x:NNReal=>∫a in B,asepFiniteRangeMarkedCylinderSquareMinusBracket D ρ p V g x a ∂μ
  let T:=t-s
  have ht:s+T=t:=add_tsub_cancel_of_le hst
  obtain ⟨C,hC,HC⟩:=asepFiniteRangeMarkedCylinderBracketLocalError D hD ρ hρ hρ1 p hp hpos V g hg hR
  have hE:∀ε:ℝ,0<ε→|Φ t-Φ s|≤ε*C*(T:ℝ):=by
    intro ε hε
    obtain ⟨K,hK,HK⟩:=HC ε hε
    have H (d:NNReal) (hd:(d:ℝ)≤1) (n:ℕ): |Φ (s+(n:NNReal)*d)-Φ s|≤
        ε*C*(n:ℝ)*(d:ℝ)+K*(n:ℝ)*(d:ℝ)^2:=by
      induction n with
      | zero=>simp
      | succ n ih=>
        let x:=s+(n:NNReal)*d
        have hsi:s≤x:=le_add_of_nonneg_right (zero_le _)
        have hB':@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) x) B:=(asepFiniteRangeMarkedNaturalPastMono D) hsi B hB
        have h1:=HK x d hd B hB'
        rw [←asepFiniteRangeMarkedCylinderSquareMinusBracketIncrement D ρ hρ hρ1 p hp hpos V g hg x d B hB'] at h1
        change |Φ (x+d)-Φ x|≤_ at h1
        have he:s+((n+1:ℕ):NNReal)*d=x+d:=by push_cast;dsimp [x];ring
        rw [he,Nat.cast_succ]
        calc
          _≤|Φ (x+d)-Φ x|+|Φ x-Φ s|:=abs_sub_le _ _ _
          _≤(ε*C*(d:ℝ)+K*(d:ℝ)^2)+(ε*C*(n:ℝ)*(d:ℝ)+K*(n:ℝ)*(d:ℝ)^2):=add_le_add h1 ih
          _=_:=by ring
    have hLimit:Tendsto (fun n:ℕ=>ε*C*(T:ℝ)+K*(T:ℝ)^2/((n:ℝ)+1)) atTop (𝓝 (ε*C*(T:ℝ))) :=by
      have HH:Tendsto (fun n:ℕ=>K*(T:ℝ)^2/((n:ℝ)+1)) atTop (𝓝 0):=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa only [add_zero] using tendsto_const_nhds.add HH
    apply ge_of_tendsto hLimit
    have hAt:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    filter_upwards [(tendsto_atTop.mp hAt) (T:ℝ)] with n hn
    let d:NNReal:=T/(n+1:NNReal)
    have hn':0<((n:NNReal)+1):=by positivity
    have hDen:(d:ℝ)=(T:ℝ)/((n:ℝ)+1):=by unfold d;push_cast;rfl
    have hd:(d:ℝ)≤1:=by rw [hDen,div_le_one (by positivity)];exact hn
    have hmul:((n:NNReal)+1)*d=T:=by unfold d;field_simp
    have HH:=H d hd (n+1)
    rw [Nat.cast_succ,hmul,ht,Nat.cast_succ,hDen] at HH
    convert HH using 1
    field_simp
  have hzero:|Φ t-Φ s|=0:=by
    by_contra hn
    have hp':0< |Φ t-Φ s|:=lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn)
    let ε:=|Φ t-Φ s|/(C*(T:ℝ)+1)
    have hε:0<ε:=div_pos hp' (by positivity)
    have H:=hE ε hε
    have H':ε*(C*(T:ℝ)+1)=|Φ t-Φ s|:=by unfold ε;field_simp
    nlinarith
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

#print axioms asepFiniteRangeMarkedCylinderBracketSquareMartingale
end
end ASEPTwoPin
