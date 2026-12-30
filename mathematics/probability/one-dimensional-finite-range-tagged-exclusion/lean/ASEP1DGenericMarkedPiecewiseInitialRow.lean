import ASEP1DGenericCompensatedInitialLimit
import ASEP1DRankCompletedGaussianCharacteristic
import ASEPFiniteRangeMarkedPiecewiseCharacteristicRow
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem genericMarked_piecewiseInitialRow {I:Type*} (D:Finset Site)
    (μ:Measure (ASEPFiniteRangeMarkedRealTimePath D)) [IsProbabilityMeasure μ]
    (M B:I→NNReal→ASEPFiniteRangeMarkedRealTimePath D→ℝ)
    (hM:∀i,asepFiniteRangeMarkedNaturalMartingaleProperty D μ (M i))
    (hL2:∀i t,MemLp (M i t) 2 μ)
    (hBx:∀i t,@StronglyMeasurable _ ℝ _ (asepFiniteRangeMarkedNaturalPast D t) (B i t))
    (hB:∀i t,Integrable (B i t) μ)
    (C Cbr:ℝ) (hC:0≤C) (hCbr:0≤Cbr)
    (hMom:∀(i:I) (u v:NNReal),u≤v→v-u≤1→∀r:ℕ,r≤4→Integrable (fun a=>|M i v a-M i u a|^r) μ∧(∫a,|M i v a-M i u a|^r∂μ)≤C)
    (hBound:∀i,∀ᵐa∂μ,∀u v:NNReal,u≤v→0≤B i v a-B i u a∧B i v a-B i u a≤Cbr*((v:ℝ)-(u:ℝ)))
    (hCancel:∀i u v,u≤v→∀A:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D u) A→(∫a in A,(M i v a-M i u a)^2-(B i v a-B i u a)∂μ)=0)
    (N:ℕ→ℕ) (τ:ℕ→ℕ→NNReal) (hτ:∀m,Monotone (τ m)) (hunit:∀m j,j<N m→τ m (j+1)-τ m j≤1)
    (sel:ℕ→ℕ→I) (s:ℕ→ℝ) (hs:∀m,0≤s m) (K Q:ℝ) (hK:0≤K) (hQ:Q≤K)
    (hScale:∀m,(s m)^2*Cbr/2≤1) (hSumBound:∀m,(s m)^2*(N m:ℝ)*Cbr/2≤K)
    (hL3:Tendsto (fun m=>(N m:ℝ)*(s m)^3) atTop (𝓝 0))
    (hL4:Tendsto (fun m=>(N m:ℝ)*(s m)^4) atTop (𝓝 0))
    (Z:ℕ→ASEPFiniteRangeMarkedRealTimePath D→ℂ)
    (hZm:∀m,@StronglyMeasurable _ ℂ _ (asepFiniteRangeMarkedNaturalPast D (τ m 0)) (Z m))
    (hZn:∀m,∀ᵐa∂μ,‖Z m a‖≤1):
    let x:=fun m j a=>s m*(M (sel m j) (τ m (j+1)) a-M (sel m j) (τ m j) a)
    let d:=fun m j a=>(s m)^2/2*(B (sel m j) (τ m (j+1)) a-B (sel m j) (τ m j) a)
    Tendsto (fun m=>∫a,|(∑j∈Finset.range (N m),d m j a)-Q|∂μ) atTop (𝓝 0)→
    Tendsto (fun m=>‖(∫a,Z m a*asepCharacteristicPhase (∑j∈Finset.range (N m),x m j a)∂μ)-(Real.exp (-Q):ℂ)*(∫a,Z m a∂μ)‖) atTop (𝓝 0):=by
  dsimp only
  intro hBracket
  let L:=Cbr/2
  have hL:0≤L:=by unfold L;positivity
  let x:=fun m j a=>s m*(M (sel m j) (τ m (j+1)) a-M (sel m j) (τ m j) a)
  let d:=fun m j a=>(s m)^2/2*(B (sel m j) (τ m (j+1)) a-B (sel m j) (τ m j) a)
  let past:=fun m j=>asepFiniteRangeMarkedNaturalPast D (τ m j)
  have hpast:∀m j,past m j≤(inferInstance:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D)):=fun m j=>asepFiniteRangeMarkedNaturalPastLE D _
  have hmono:∀m,Monotone (past m):=fun m=> (asepFiniteRangeMarkedNaturalPastMono D).comp (hτ m)
  have hxM:∀m j,@StronglyMeasurable _ ℝ _ (past m (j+1)) (x m j):=fun m j=>stronglyMeasurable_const.mul (((hM (sel m j)).1 _).sub (((hM (sel m j)).1 _).mono (hmono m (Nat.le_succ _))))
  have hdM:∀m j,@StronglyMeasurable _ ℝ _ (past m (j+1)) (d m j):=fun m j=>stronglyMeasurable_const.mul ((hBx (sel m j) _).sub ((hBx (sel m j) _).mono (hmono m (Nat.le_succ _))))
  have hxI:∀m j,Integrable (x m j) μ:=fun m j=>(((hM (sel m j)).2.1 _).sub ((hM (sel m j)).2.1 _)).const_mul _
  have hdI:∀m j,Integrable (d m j) μ:=fun m j=>((hB (sel m j) _).sub (hB (sel m j) _)).const_mul _
  have hx2:∀m j,Integrable (fun a=>(x m j a)^2) μ:=fun m j=>
    (memLp_two_iff_integrable_sq (hxI m j).aestronglyMeasurable).mp (((hL2 (sel m j) _).sub (hL2 (sel m j) _)).const_mul _)
  have hdb:∀m j,j<N m→∀ᵐa∂μ,0≤d m j a∧d m j a≤L*(s m)^2:=by
    intro m j hj
    filter_upwards [hBound (sel m j)] with a ha
    have H:=ha (τ m j) (τ m (j+1)) (hτ m (Nat.le_succ j))
    have hu:((τ m (j+1):ℝ)-(τ m j:ℝ))≤1:=by rw [←NNReal.coe_sub (hτ m (Nat.le_succ j))];exact_mod_cast hunit m j hj
    have H2:B (sel m j) (τ m (j+1)) a-B (sel m j) (τ m j) a≤Cbr:=H.2.trans (by simpa using mul_le_mul_of_nonneg_left hu hCbr)
    change 0≤d m j a∧d m j a≤_
    unfold d L
    exact ⟨mul_nonneg (by positivity) H.1,(mul_le_mul_of_nonneg_left H2 (by positivity)).trans_eq (by ring)⟩
  have hxmom (m j:ℕ) (hj:j<N m) (r:ℕ) (hr:r≤4):
      Integrable (fun a=>|x m j a|^r) μ∧(∫a,|x m j a|^r ∂μ)≤C*(s m)^r:=by
    have H:=hMom (sel m j) (τ m j) (τ m (j+1)) (hτ m (Nat.le_succ j)) (hunit m j hj) r hr
    simp_rw [x,abs_mul,abs_of_nonneg (hs m),mul_pow]
    refine ⟨H.1.const_mul _,?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left H.2 (pow_nonneg (hs m) r)).trans_eq (mul_comm _ _)
  have herr:∀m j,j<N m→Integrable (fun a=>4*|x m j a|^3+4*d m j a*|x m j a|+(d m j a)^2) μ:=fun m j hj=>
    (asepGenericCompensatedMomentBound μ (x m j) (d m j) C L (s m) hC hL (hs m) (by simpa using (hxmom m j hj 1 (by decide)).1)
      (hxmom m j hj 3 (by decide)).1 (hdI m j).aestronglyMeasurable (hdb m j hj) (by simpa using (hxmom m j hj 1 (by decide)).2)
      (hxmom m j hj 3 (by decide)).2).1
  have hsmall:∀m j,j<N m→∀ᵐa∂μ,0≤d m j a∧d m j a≤1:=fun m j hj=>(hdb m j hj).mono fun a ha=>⟨ha.1,ha.2.trans (by unfold L;convert hScale m using 1 <;> ring)⟩
  have hMean:∀m j,j<N m→∀A:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (past m j) A→∫a in A,x m j a ∂μ=0:=by
    intro m j hj A hA
    unfold x
    rw [integral_const_mul,integral_sub ((hM (sel m j)).2.1 _).integrableOn ((hM (sel m j)).2.1 _).integrableOn,(hM (sel m j)).2.2 _ _ (hτ m (Nat.le_succ j)) A hA,sub_self,mul_zero]
  have hVar:∀m j,j<N m→∀A:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (past m j) A→∫a in A,d m j a-(x m j a)^2/2 ∂μ=0:=by
    intro m j hj A hA
    have H:=hCancel (sel m j) (τ m j) (τ m (j+1)) (hτ m (Nat.le_succ j)) A hA
    change (∫a in A,(M (sel m j) (τ m (j+1)) a-M (sel m j) (τ m j) a)^2-(B (sel m j) (τ m (j+1)) a-B (sel m j) (τ m j) a) ∂μ)=0 at H
    have he:∀a,d m j a-(x m j a)^2/2= -((s m)^2/2)*((M (sel m j) (τ m (j+1)) a-M (sel m j) (τ m j) a)^2-(B (sel m j) (τ m (j+1)) a-B (sel m j) (τ m j) a)):=by intro a;unfold d x;ring
    simp_rw [he]
    rw [integral_const_mul,H,mul_zero]
  have hF:∀m j,j≤N m→@StronglyMeasurable _ ℂ _ (past m j) (asepCompensatedCharacteristicRow (x m) (d m) j):=fun m j _=>
    asepGenericCompensatedRowMeasurable (past m) (hmono m) (x m) (d m) j (fun i _=>hxM m i) (fun i _=>hdM m i)
  have hSum:∀m j,j≤N m→∀ᵐa∂μ,∑i∈Finset.range j,d m i a≤K:=by
    intro m j hj
    have H:∀ᵐa∂μ,∀i∈Finset.range j,d m i a≤L*(s m)^2:=by
      rw [ae_all_iff]
      intro i
      by_cases hi:i∈Finset.range j
      · exact (hdb m i ((Finset.mem_range.mp hi).trans_le hj)).mono fun a ha _=>ha.2
      · exact Eventually.of_forall fun a h=>False.elim (hi h)
    filter_upwards [H] with a ha
    calc
      _≤∑i∈Finset.range j,L*(s m)^2:=Finset.sum_le_sum ha
      _=(j:ℝ)*(L*(s m)^2):=by simp [nsmul_eq_mul]
      _≤(N m:ℝ)*(L*(s m)^2):=mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (by positivity)
      _≤K:=by unfold L;convert hSumBound m using 1 <;> ring
  have hxS(m:ℕ):@StronglyMeasurable _ ℝ _ (past m (N m)) (fun a=>∑j∈Finset.range (N m),x m j a):=by
    rw [show (fun a=>∑j∈Finset.range (N m),x m j a)=∑j∈Finset.range (N m),x m j by ext a;simp]
    exact Finset.stronglyMeasurable_sum _ fun j hj=>(hxM m j).mono (hmono m (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
  have hdS(m:ℕ):@StronglyMeasurable _ ℝ _ (past m (N m)) (fun a=>∑j∈Finset.range (N m),d m j a):=by
    rw [show (fun a=>∑j∈Finset.range (N m),d m j a)=∑j∈Finset.range (N m),d m j by ext a;simp]
    exact Finset.stronglyMeasurable_sum _ fun j hj=>(hdM m j).mono (hmono m (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))
  have hχ(m:ℕ):AEStronglyMeasurable (fun a=>asepCharacteristicPhase (∑j∈Finset.range (N m),x m j a)) μ:=
    asepCharacteristicPhaseContinuous.comp_aestronglyMeasurable (((hxS m).mono (hpast m _)).aestronglyMeasurable)
  have hq(m:ℕ):AEStronglyMeasurable (fun a=>∑j∈Finset.range (N m),d m j a) μ:=((hdS m).mono (hpast m _)).aestronglyMeasurable
  have hE(m:ℕ):Integrable (fun a=>|(∑j∈Finset.range (N m),d m j a)-Q|) μ:=by
    have hI:Integrable (fun a=>∑j∈Finset.range (N m),d m j a) μ:=integrable_finset_sum _ (fun j _=>hdI m j)
    exact (hI.sub (integrable_const _)).norm
  have hError:=asepGenericCompensatedRowMomentLimit μ x d N C L s hC hL hs
    (fun m j hj=>by simpa using (hxmom m j hj 1 (by decide)).1)
    (fun m j hj=>(hxmom m j hj 3 (by decide)).1)
    (fun m j _=>(hdI m j).aestronglyMeasurable) hdb
    (fun m j hj=>by simpa using (hxmom m j hj 1 (by decide)).2)
    (fun m j hj=>(hxmom m j hj 3 (by decide)).2) hL3 hL4
  exact genericCompensatedCharacteristicInitialLimit μ x d N K Q hQ hK past hpast (fun m j _=>hxI m j) (fun m j _=>hdI m j)
    (fun m j _=>hx2 m j) herr hsmall hMean hVar hF hSum hχ hq hE hError Z (fun m k=>(hZm m).mono (hmono m (Nat.zero_le k))) hZn hBracket

#print axioms genericMarked_piecewiseInitialRow
end
end ASEP1D
