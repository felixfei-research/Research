import ASEPActualPalmSymmetricBackwardDynkinIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCylinderReflectedEnergyEqual (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0):
    (inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderGeneratorLp ρ (actualPalmReflectRate p) V g hg)).re=
    (inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderGeneratorLp ρ p V g hg)).re:=by
  rw [actualPalmCylinderLpAdjoint ρ p V V g g hg hg]
  rw [←inner_conj_symm,Complex.conj_re]

theorem actualPalmSymmetricCylinderAdditiveMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal) (ε:ℝ) (hε:0<ε):
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) {a|∃s:NNReal,s≤T∧ε < |actualPalmSymmetricCylinderAdditive ρ p V g s a| }≤
      ENNReal.ofReal (16*(T:ℝ)*actualPalmGraphEnergy
        (actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)/ε^2):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let I:=actualPalmSymmetricCylinderAdditive ρ p V g
  let M:=actualPalmMarkedEnvMartingale ρ p V g
  let N:=actualPalmBackwardEnvDynkin ρ p V g T
  have hnonempty:(actualPalmDenseMaximalTimes T).Nonempty:=⟨⟨T,le_rfl⟩,Or.inr rfl⟩
  obtain ⟨τ,hτ⟩:=(actualPalmDenseMaximalTimesCountable T).exists_eq_range hnonempty
  let times:=fun n:ℕ=>(τ n).1
  have ht:∀n,times n≤T:=fun n=>(τ n).2
  let σ:ℕ→NNReal:=fun n=>match n with | 0=>T | n+1=>T-times n
  have hσ:∀n,σ n≤T:=by intro n;cases n <;> simp [σ]
  have hEq:∀ᵐa ∂μ,∀n:ℕ,2*I (times n) a=M (times n) a+N T a-N (T-times n) a:=by
    rw [ae_all_iff]
    exact fun n=>actualPalmSymmetricCylinderBackwardIdentityAE ρ hρ hρ1 p hp hpos V g T (times n) (ht n)
  let A:= {a|∃s:NNReal,s≤T∧ε < |I s a|}
  let C:= {a|∃s:NNReal,s≤T∧ε/2 < |M s a|}
  let E:= {a|∃n:ℕ,ε/2 < |N (σ n) a|}
  have hIncl:∀ᵐa ∂μ,a∈A→a∈C∪E:=by
    filter_upwards [hEq] with a ha haA
    by_contra hnot
    have hc:∀s:NNReal,s≤T→|M s a|≤ε/2:=by
      intro s hs
      apply le_of_not_gt
      intro h;exact hnot (Or.inl ⟨s,hs,h⟩)
    have hn:∀n:ℕ,|N (σ n) a|≤ε/2:=by
      intro n;apply le_of_not_gt
      intro h;exact hnot (Or.inr ⟨n,h⟩)
    have hhit:= (actualPalmDenseMaximalTimesHit I a T ε (fun t ht=>actualPalmSymmetricCylinderAdditiveRightContinuous ρ p V g a t ht)).mp haA
    obtain ⟨s,hs,hbad⟩:=hhit
    rw [hτ] at hs
    obtain ⟨n,rfl⟩:=hs
    have H:=congrArg abs (ha n)
    rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at H
    have H1:=abs_sub_le (M (times n) a+N T a) 0 (N (T-times n) a)
    rw [sub_zero,zero_sub,abs_neg] at H1
    have H2:=abs_add_le (M (times n) a) (N T a)
    have hN0:|N T a|≤ε/2:=hn 0
    have hNn:|N (T-times n) a|≤ε/2:=hn (n+1)
    change ε < |I (times n) a| at hbad
    linarith [hc (times n) (ht n)]
  have hC:=actualPalmMarkedEnvCylinderMaximal ρ hρ hρ1 p hp hpos V g hg hReal T (ε/2) (by positivity)
  have hE:=actualPalmBackwardDynkinCountableMaximal ρ hρ hρ1 p hp hpos V g hg hReal T σ hσ (ε/2) (by positivity)
  rw [actualPalmCylinderReflectedEnergyEqual ρ p V g hg] at hE
  let D:=actualPalmGraphEnergy (actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
  have hD:0≤D:=actualPalmGraphEnergyNonneg ρ hρ hρ1 p hp hpos _ ((actualPalmCylinderGraph ρ p).le_topologicalClosure (Submodule.subset_span ⟨V,g,hg,rfl⟩))
  have heq:(-2*(inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderGeneratorLp ρ p V g hg)).re)*(T:ℝ)/(ε/2)^2=8*(T:ℝ)*D/ε^2:=by
    unfold D actualPalmGraphEnergy
    dsimp only
    ring
  rw [heq] at hC hE
  change μ A≤_
  apply (measure_mono_ae hIncl).trans
  apply (measure_union_le C E).trans
  apply (add_le_add hC hE).trans
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change 8*(T:ℝ)*D/ε^2+8*(T:ℝ)*D/ε^2≤16*(T:ℝ)*D/ε^2
  ring_nf
  rfl

#print axioms actualPalmCylinderReflectedEnergyEqual
#print axioms actualPalmSymmetricCylinderAdditiveMaximal
end
end ASEPTwoPin
