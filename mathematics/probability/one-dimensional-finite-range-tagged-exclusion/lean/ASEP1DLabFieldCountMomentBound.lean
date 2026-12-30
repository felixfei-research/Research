import ASEP1DLabFieldCountSquare
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2200000
theorem labFieldRateBound_nonneg (S D:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (C:ℝ) (hC:0≤C):0≤labFieldRateBound S D p C:=by
  unfold labFieldRateBound
  exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _=>hp i.val.1) (by positivity)) hC
theorem labFieldCountClipGrid_integrable_bound (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (K n:ℕ) (T:NNReal):
    Integrable (labFieldCountClipGrid S D K n T) (pathLaw S ρ hρ hρ1 p hp)∧
      (∫a,labFieldCountClipGrid S D K n T a∂pathLaw S ρ hρ hρ1 p hp)≤
        (2*labFieldRateBound S D p 1*(T:ℝ)+1)*labFieldRateBound S D p 1*(T:ℝ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let A:=labFieldRateBound S D p 1
  have hA:0≤A:=labFieldRateBound_nonneg S D p hp 1 (by norm_num)
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  have hτ:Monotone τ:=by intro j k hjk;unfold τ rankMeshTime;gcongr
  have hT:τ (n+1)=T:=rankMeshTime_end 0 T (zero_le _) n
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  let g:=fun j=>labFieldCountClipWeight S D K (τ j)
  let N:=fun j a=>labFieldCount S D a (τ j)
  have hI(j:ℕ):Integrable (fun a=>g j a*(N (j+1) a-N j a)) μ:=by
    have hNI:Integrable (fun a=>N (j+1) a-N j a) μ:=(labFieldCount_integrable S D hS ρ hρ hρ1 p hp hpos (τ (j+1))).sub (labFieldCount_integrable S D hS ρ hρ hρ1 p hp hpos (τ j))
    have hgM:Measurable (g j):=((labFieldCountClipWeight_adapted S D K (τ j)).mono (asepFiniteRangeMarkedNaturalPastLE _ _)).measurable
    simpa only [mul_comm] using integrable_boundedRight μ _ (g j) hNI hgM (2*(K:ℝ)+1) (fun a=>(labFieldCountClipWeight_bounds S D K (τ j) a).2)
  refine ⟨integrable_finset_sum _ fun j _=>hI j,?_⟩
  change (∫a,∑j∈Finset.range (n+1),g j a*(N (j+1) a-N j a)∂μ)≤_
  rw [integral_finset_sum _ (fun j _=>hI j)]
  calc
    _≤∑j∈Finset.range (n+1),A*((τ (j+1):ℝ)-(τ j:ℝ))*(2*A*(T:ℝ)+1):=by
      apply Finset.sum_le_sum
      intro j hj
      have hst:τ j≤τ (j+1):=hτ (Nat.le_succ _)
      have hJ:τ j≤T:=(hτ (Nat.le_of_lt (Finset.mem_range.mp hj))).trans (le_of_eq hT)
      have H:=labFieldCountConditional_bound S D hS ρ hρ hρ1 p hp hpos (τ j) (τ (j+1)) hst (g j) (labFieldCountClipWeight_adapted S D K (τ j)) (2*(K:ℝ)+1) (fun a=>(labFieldCountClipWeight_bounds S D K (τ j) a).2) (fun a=>(labFieldCountClipWeight_bounds S D K (τ j) a).1)
      apply H.trans
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)))
      have H':=labFieldCountClipWeight_integral_bound S D hS ρ hρ hρ1 p hp hpos K (τ j)
      apply H'.trans
      have hh:=mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hJ) (mul_nonneg (by norm_num:0≤(2:ℝ)) hA)
      linarith only [hh]
    _=_:=by
      simp_rw [mul_assoc,mul_comm A _,←mul_assoc]
      rw [←Finset.sum_mul,←Finset.sum_mul,Finset.sum_range_sub (fun j=>(τ j:ℝ)) (n+1),hT,h0]
      simp [A];ring
theorem labFieldCountClipGrid_positive_domAE (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (K n:ℕ) (T:NNReal):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,0≤labFieldCountClipGrid S D K n T a∧
      |labFieldCountClipGrid S D K n T a|≤(2*(K:ℝ)+1)*labFieldCount S D a T:=by
  filter_upwards [labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp] with a hf0
  have hf:=hf0 D
  let τ:=rankMeshTime 0 (rankMeshWidth 0 T n)
  have hτ:Monotone τ:=by intro j k hjk;unfold τ rankMeshTime;gcongr
  have hT:τ (n+1)=T:=rankMeshTime_end 0 T (zero_le _) n
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  have hN:=labFieldCount_mono S D a hf
  have hΔ(j:ℕ):0≤labFieldCount S D a (τ (j+1))-labFieldCount S D a (τ j):=sub_nonneg.mpr (hN (hτ (Nat.le_succ _)))
  have hPos:0≤labFieldCountClipGrid S D K n T a:=by
    unfold labFieldCountClipGrid
    exact Finset.sum_nonneg fun j _=>mul_nonneg (labFieldCountClipWeight_bounds S D K (τ j) a).1 (hΔ j)
  refine ⟨hPos,?_⟩
  rw [abs_of_nonneg hPos]
  unfold labFieldCountClipGrid
  change (∑j∈Finset.range (n+1),labFieldCountClipWeight S D K (τ j) a*(labFieldCount S D a (τ (j+1))-labFieldCount S D a (τ j)))≤_
  calc
    _≤∑j∈Finset.range (n+1),(2*(K:ℝ)+1)*(labFieldCount S D a (τ (j+1))-labFieldCount S D a (τ j)):=by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (labFieldCountClipWeight_bounds S D K (τ j) a).2) (hΔ j)
    _=_:=by
      rw [←Finset.mul_sum,Finset.sum_range_sub (fun j=>labFieldCount S D a (τ j)) (n+1),hT,h0,labFieldCount_initial S D a (hf 0),sub_zero]
theorem labFieldCountClipMoment_integrable_bound (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (K:ℕ) (T:NNReal):
    Integrable (fun a=>labCountClipMoment K (labFieldCountNat S D a T)) (pathLaw S ρ hρ hρ1 p hp)∧
      (∫a,labCountClipMoment K (labFieldCountNat S D a T)∂pathLaw S ρ hρ hρ1 p hp)≤
        (2*labFieldRateBound S D p 1*(T:ℝ)+1)*labFieldRateBound S D p 1*(T:ℝ):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let E:=(2*labFieldRateBound S D p 1*(T:ℝ)+1)*labFieldRateBound S D p 1*(T:ℝ)
  have hI:=fun n=>labFieldCountClipGrid_integrable_bound S D hS ρ hρ hρ1 p hp hpos K n T
  have hD:Integrable (fun a=>(2*(K:ℝ)+1)*labFieldCount S D a T) μ:=(labFieldCount_integrable S D hS ρ hρ hρ1 p hp hpos T).const_mul _
  have hlim:=labFieldCountClipGrid_eventuallyAE S D hS ρ hρ hρ1 p hp K T
  have H:Integrable (fun a=>labCountClipMoment K (labFieldCountNat S D a T)) μ:=by
    apply nonnegative_aeEventual_integrable μ (fun n=>labFieldCountClipGrid S D K n T) _ E (fun n=>(hI n).1)
    · intro n
      filter_upwards [labFieldCountClipGrid_positive_domAE S D hS ρ hρ hρ1 p hp K n T] with a ha
      exact ha.1
    · exact fun n=>(hI n).2
    · exact hlim
  have hTend:∀ᵐa∂μ,Tendsto (fun n=>labFieldCountClipGrid S D K n T a) atTop (𝓝 (labCountClipMoment K (labFieldCountNat S D a T))):=by
    filter_upwards [hlim] with a ha
    exact tendsto_const_nhds.congr' (ha.mono fun n hn=>hn.symm)
  have h:=tendsto_integral_of_dominated_convergence (μ:=μ) (fun a=>(2*(K:ℝ)+1)*labFieldCount S D a T) (fun n=>(hI n).1.aestronglyMeasurable) hD
    (fun n=>by filter_upwards [labFieldCountClipGrid_positive_domAE S D hS ρ hρ hρ1 p hp K n T] with a ha;rw [Real.norm_eq_abs];exact ha.2) hTend
  exact ⟨H,le_of_tendsto_of_tendsto h tendsto_const_nhds (Eventually.of_forall fun n=>(hI n).2)⟩
theorem labFieldCount_squareIntegrable (S D:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (T:NNReal):
    Integrable (fun a=>(labFieldCount S D a T)^2) (pathLaw S ρ hρ hρ1 p hp):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let E:=(2*labFieldRateBound S D p 1*(T:ℝ)+1)*labFieldRateBound S D p 1*(T:ℝ)
  have hI:=fun K=>labFieldCountClipMoment_integrable_bound S D hS ρ hρ hρ1 p hp hpos K T
  apply nonnegative_aeEventual_integrable μ (fun K a=>labCountClipMoment K (labFieldCountNat S D a T)) _ E (fun K=>(hI K).1)
  · exact fun K=>Eventually.of_forall fun a=>labCountClipMoment_nonneg _ _
  · exact fun K=>(hI K).2
  · filter_upwards [labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp] with a ha
    filter_upwards [eventually_ge_atTop (labFieldCountNat S D a T)] with K hK
    rw [labCountClipMoment_eqSq K _ hK,labFieldCountNat_eq S D a T (ha D T)]
#print axioms labFieldRateBound_nonneg
#print axioms labFieldCountClipGrid_integrable_bound
#print axioms labFieldCountClipGrid_positive_domAE
#print axioms labFieldCountClipMoment_integrable_bound
#print axioms labFieldCount_squareIntegrable
end
end ASEP1D
