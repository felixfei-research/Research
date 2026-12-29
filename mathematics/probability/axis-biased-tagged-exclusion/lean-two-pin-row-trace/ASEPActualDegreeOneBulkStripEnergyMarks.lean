import ASEPActualDegreeOneBulkStripGeometry
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualFiniteDirectedMarkEnergy {ι:Type*} (I:Finset ι) (n:ℕ) (g:Finset Site→ℂ)
    (a b:ι→Site) (B:ι→Finset Site)
    (hi:Set.InjOn (fun i=>(a i,b i,B i)) I)
    (hn:∀i∈I,neighbor (a i) (b i)) (hc:∀i∈I,(B i).card=n):
    ENNReal.ofReal (∑i∈I,‖g (B i)-g (swapSet (a i) (b i) (B i))‖^2)≤complexExchangeEnergy n g:=by
  unfold complexExchangeEnergy
  let T:ι→(Site×Site)×Finset Site:=fun i=>((a i,b i),B i)
  have hti:Set.InjOn T I:=by
    intro i hi' j hj' h
    apply hi hi' hj'
    exact Prod.ext (congrArg (fun z:(Site×Site)×Finset Site=>z.1.1) h) (Prod.ext (congrArg (fun z:(Site×Site)×Finset Site=>z.1.2) h) (congrArg (fun z:(Site×Site)×Finset Site=>z.2) h))
  let F:((Site×Site)×Finset Site)→ℝ≥0∞:=fun e=>if neighbor e.1.1 e.1.2 ∧ e.2.card=n then ENNReal.ofReal (‖g e.2-g (swapSet e.1.1 e.1.2 e.2)‖^2) else 0
  change _≤∑' e,F e
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  have h:∑i∈I,ENNReal.ofReal (‖g (B i)-g (swapSet (a i) (b i) (B i))‖^2)=∑i∈I,F (T i):=by
    apply Finset.sum_congr rfl
    intro i hI
    unfold F T
    rw [if_pos ⟨hn i hI,hc i hI⟩]
  rw [h,←Finset.sum_image hti]
  exact ENNReal.sum_le_tsum (I.image T)

theorem actualFiniteSingletonGradientEnergy (I:Finset ℕ) (u:JointOrbitSeq) (a b:ℕ→Site)
    (hi:Set.InjOn a I) (hn:∀i∈I,neighbor (a i) (b i)):
    ENNReal.ofReal (∑i∈I,‖u (actualPalmSiteIndex (a i))-u (actualPalmSiteIndex (b i))‖^2)≤
      complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u):=by
  have h:=actualFiniteDirectedMarkEnergy I 1 (actualDegreeOneCloudCoeff u) a b (fun i=>{a i})
    (fun i hI j hJ he=>hi hI hJ (congrArg Prod.fst he)) hn (by simp)
  apply le_trans _ h
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum
  intro i hI
  rw [actualDegreeOneCloudCoeff_singleton,show swapSet (a i) (b i) ({a i}:Finset Site)={b i} by simp [swapSet],actualDegreeOneCloudCoeff_singleton]

theorem actualFinitePinnedGradientEnergy (I:Finset ℕ) (g:Finset Site→ℂ) (a b c:ℕ→Site)
    (hi:Set.InjOn b I) (hn:∀i∈I,neighbor (b i) (c i))
    (hab:∀i∈I,a i≠b i) (hac:∀i∈I,a i≠c i):
    ENNReal.ofReal (∑i∈I,‖g {a i,b i}-g {a i,c i}‖^2)≤complexExchangeEnergy 2 g:=by
  have h:=actualFiniteDirectedMarkEnergy I 2 g b c (fun i=>{a i,b i})
    (fun i hI j hJ he=>hi hI hJ (congrArg Prod.fst he)) hn (by
      intro i hI
      rw [Finset.card_insert_of_notMem (by simpa using hab i hI)]
      simp)
  apply le_trans _ h
  apply ENNReal.ofReal_le_ofReal
  apply Finset.sum_le_sum
  intro i hI
  have ha:a i≠b i:=hab i hI
  have hc:a i≠c i:=hac i hI
  have hswap:swapSet (b i) (c i) ({a i,b i}:Finset Site)={a i,c i}:=by
    rw [show ({a i,b i}:Finset Site)=insert (b i) {a i} by ext x;simp [or_comm],
      swap_insert_endpoint _ _ _ (by simp [Ne.symm ha]) (by simp [Ne.symm hc])]
    ext x;simp [or_comm]
  rw [hswap]

#print axioms actualFiniteDirectedMarkEnergy
#print axioms actualFiniteSingletonGradientEnergy
#print axioms actualFinitePinnedGradientEnergy
end
end ASEPTwoPin
