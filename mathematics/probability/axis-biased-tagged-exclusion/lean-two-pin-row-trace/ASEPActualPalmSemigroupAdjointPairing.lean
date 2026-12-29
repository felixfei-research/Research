import ASEPActualPalmMarkedTaggedKVMartingaleBracketLindeberg
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

theorem actualPalmSuppliedGeneratorShift (ρ:ℝ) (p:Fin 4→ℝ) (S:ActualPalmSuppliedSemigroup ρ p)
    (u v:GlobalCloudL2) (h:HasDerivWithinAt (fun t=>S.P t u) v (Ici 0) 0) (a:ℝ) (ha:0≤a):
    HasDerivWithinAt (fun t=>S.P t (S.P a u)) (S.P a v) (Ici 0) 0:=by
  have H:=((S.P a).restrictScalars ℝ).hasFDerivAt (x:=S.P 0 u) |>.hasFDerivWithinAt (s:=Set.univ)
  have hh:=H.comp_hasDerivWithinAt 0 h (mapsTo_univ _ _)
  apply hh.congr
  · intro t ht
    change S.P t (S.P a u)=S.P a (S.P t u)
    rw [←S.semigroup t a ht ha,←S.semigroup a t ha ht,add_comm]
  · change S.P 0 (S.P a u)=S.P a (S.P 0 u)
    rw [S.identity,S.identity]

theorem actualPalmSuppliedSemigroupAdjointPairingCore (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (p:Fin 4→ℝ)
    (F:ActualPalmSuppliedSemigroup ρ p) (R:ActualPalmSuppliedSemigroup ρ (actualPalmReflectRate p))
    (u v f g:GlobalCloudL2)
    (hR:HasDerivWithinAt (fun t=>R.P t u) v (Ici 0) 0)
    (hF:HasDerivWithinAt (fun t=>F.P t f) g (Ici 0) 0) (t:ℝ) (ht:0≤t):
    inner ℂ u (F.P t f)=inner ℂ (R.P t u) f:=by
  have hAdj:∀u v:GlobalCloudL2,HasDerivWithinAt (fun t=>R.P t u) v (Ici 0) 0→
      ∀f g:GlobalCloudL2,HasDerivWithinAt (fun t=>F.P t f) g (Ici 0) 0→inner ℂ u g=inner ℂ v f:=
    fun a b hab=>((actualPalmBothCoreAndHilbertAdjoint ρ hρ hρ1 p F R).2.2 a b).mp hab
  let H:=fun s:ℝ=>inner ℂ (R.P (t-s) u) (F.P s f)
  have hC:ContinuousOn H (Icc 0 t):=by
    apply ContinuousOn.inner
    · apply (R.strongContinuous u).comp (continuous_const.sub continuous_id).continuousOn
      intro s hs;exact sub_nonneg.mpr hs.2
    · exact (F.strongContinuous f).mono (fun _ hs=>hs.1)
  have hD (s:ℝ) (hs:s∈Ioo 0 t):HasDerivAt H 0 s:=by
    have hF':HasDerivAt (fun x=>F.P x f) (F.P s g) s:=
      (actualPalmContractionDerivativePropagation (fun x=>(F.P x).restrictScalars ℝ) F.contract F.identity F.semigroup F.strongContinuous f g hF t s ⟨hs.1.le,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hR':HasDerivAt (fun x=>R.P x u) (R.P (t-s) v) (t-s):=
      (actualPalmContractionDerivativePropagation (fun x=>(R.P x).restrictScalars ℝ) R.contract R.identity R.semigroup R.strongContinuous u v hR t (t-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩).hasDerivAt (Icc_mem_nhds (by linarith [hs.2]) (by linarith [hs.1]))
    have hR'':HasDerivAt (fun x=>R.P (t-x) u) (-(R.P (t-s) v)) s:=by
      simpa only [Function.comp_def,neg_one_smul] using hR'.scomp s ((hasDerivAt_id s).const_sub t)
    have hE:=hAdj (R.P (t-s) u) (R.P (t-s) v) (actualPalmSuppliedGeneratorShift ρ (actualPalmReflectRate p) R u v hR (t-s) (by linarith [hs.2]))
      (F.P s f) (F.P s g) (actualPalmSuppliedGeneratorShift ρ p F f g hF s hs.1.le)
    have h :=hR''.inner ℂ hF'
    rw [inner_neg_left,←hE,add_neg_cancel] at h
    exact h
  have HE:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hC hD (intervalIntegrable_const (c:=(0:ℂ)))
  simp only [intervalIntegral.integral_zero] at HE
  unfold H at HE
  rw [sub_self,sub_zero,R.identity,F.identity] at HE
  exact sub_eq_zero.mp HE.symm

#print axioms actualPalmSuppliedGeneratorShift
#print axioms actualPalmSuppliedSemigroupAdjointPairingCore
end
end ASEPTwoPin
