import LondonActualAdaptiveTaylorGeometry
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 24000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable (I:S→Type*) [∀s,Fintype (I s)] [∀s,DecidableEq (I s)]

def londonAdaptiveTaylorPotential (y:S→E)(ell:S→ℝ)(i j:S):E×E→ℝ:=
  if i=j then 0 else londonNeutralTaylorResidual (y i-y j) (ell i) (ell j)

lemma london_adaptive_taylor_measurable (y:S→E)(ell:S→ℝ)(i j:S):
    Measurable (londonAdaptiveTaylorPotential y ell i j):=by
  unfold londonAdaptiveTaylorPotential
  split
  · exact measurable_const
  · exact london_neutral_taylor_measurable _ _ _

lemma london_adaptive_taylor_potential_bound (y:S→E)(s:S→ℝ){A R:ℝ}(hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hSmall:∀i j,i≠j→A*Real.log (s i)≤dist (y i) (y j)/10)(i j:S)(p:E×E):
    |londonAdaptiveTaylorPotential y (fun i=>A*Real.log (s i)) i j p|≤londonAdaptiveTaylorBound y s A i j:=by
  by_cases h:i=j
  · simp [londonAdaptiveTaylorPotential,londonAdaptiveTaylorBound,h]
  · unfold londonAdaptiveTaylorPotential londonAdaptiveTaylorBound
    rw [if_neg h,if_neg h]
    have hp:0<‖y i-y j‖:=by rw [←dist_eq_norm];exact (zero_lt_one.trans_le hR).trans_le ((hS i).trans (hSep i j h))
    have hi:0≤A*Real.log (s i):=mul_nonneg hA (Real.log_nonneg (hR.trans (hS i)))
    have hj:0≤A*Real.log (s j):=mul_nonneg hA (Real.log_nonneg (hR.trans (hS j)))
    exact actual_london_neutral_taylor_bound (y i-y j) hp hi hj
      (by rw [←dist_eq_norm];exact hSmall i j h)
      (by rw [←dist_eq_norm,dist_comm];exact hSmall j i (Ne.symm h)) p

def londonAdaptiveTaylorMatrix (u:(i:S)→Option (I i)→LondonAtomicH1Graph μ)
    (y:S→E)(s:S→ℝ){A R:ℝ}(hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hSmall:∀i j,i≠j→A*Real.log (s i)≤dist (y i) (y j)/10)
    (i j:S):(Option (I i)×Option (I j))→(Option (I i)×Option (I j))→ℝ:=
  londonPhysicalPairMatrix μ (fun k=>(u i k).1) (fun k=>(u j k).1)
    (londonAdaptiveTaylorPotential y (fun i=>A*Real.log (s i)) i j)
    (london_adaptive_taylor_measurable y _ i j)
    (london_adaptive_taylor_bound_nonneg y s hA hR hS i j)
    (london_adaptive_taylor_potential_bound y s hA hR hS hSep hSmall i j)

def londonTensorPhysicalResidualEnergy
    (u:(s:S)→Option (I s)→Lp ℝ 2 μ)(V:S→S→E×E→ℝ)
    (v:LondonTensorH I):ℝ:=
  (1/2:ℝ)*(∑i:S,∑j:S,∫x:S→E,V i j (x i,x j)*(londonTensorProductWave μ (fun s=>Option (I s)) u v x)^2 ∂Measure.pi (fun _:S=>μ))

/-- All exact algebraic hypotheses for the global residual kernel are
satisfied by the real adaptive Coulomb Taylor remainder, in arbitrary
orthonormal finite local orbital spaces containing genuine radial grounds. -/
theorem actual_london_adaptive_taylor_compression (hDim:Module.finrank ℝ E=3)
    (u:(i:S)→Option (I i)→LondonAtomicH1Graph μ)
    (hOrtho:∀s i j,⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then 1 else 0)
    (y:S→E)(s:S→ℝ){A R:ℝ}(hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hSmall:∀i j,i≠j→A*Real.log (s i)≤dist (y i) (y j)/10)
    (hSupp:∀i,u i none∈londonAtomicDirichlet μ (A*Real.log (s i)))
    (hRot:∀i:S,∀T:E≃ₗᵢ[ℝ] E,londonAtomicRotateGraph μ T (u i none)=u i none):
    let ell:=fun i=>A*Real.log (s i)
    let V:=londonAdaptiveTaylorPotential y ell
    let C:=londonAdaptiveTaylorBound y s A
    let M:=londonAdaptiveTaylorMatrix μ I u y s hA hR hS hSep hSmall
    (∀i k l,M i i k l=0)∧(∀i j k l,M i j k l=M i j l k)∧
    (∀i j k l,M i j (none,k) (none,l)=0)∧(∀i j k l,M i j (k,none) (l,none)=0)∧
    (∀i j k l,M i j (none,none) (some k,some l)=M j i (none,none) (some l,some k))∧
    (∀i j (f:Option (I i)×Option (I j)→ℝ),
      (∑k:Option (I i)×Option (I j),(∑l:Option (I i)×Option (I j),M i j k l*f l)^2)≤C i j^2*∑k:Option (I i)×Option (I j),(f k)^2)∧
    (∀v:LondonTensorH I,londonTensorPhysicalResidualEnergy μ I (fun s t=>(u s t).1) V v=
      (1/2:ℝ)*(∑i:S,∑j:S,⟪v,londonFiniteTensorPairOperator (fun s=>Option (I s)) i j (M i j) v⟫_ℝ)):=by
  intro ell V C M
  have hV(i j:S):Measurable (V i j):=london_adaptive_taylor_measurable y ell i j
  have hC(i j:S):0≤C i j:=london_adaptive_taylor_bound_nonneg y s hA hR hS i j
  have hVB(i j:S)(p:E×E):|V i j p|≤C i j:=london_adaptive_taylor_potential_bound y s hA hR hS hSep hSmall i j p
  have hMat(i j:S)(k l:Option (I i)×Option (I j)):=london_physical_pair_matrix_integral μ
    (fun k=>(u i k).1) (fun k=>(u j k).1) (V i j) (hV i j) (hC i j) (hVB i j) k l
  have hZero(i:S)(k l:Option (I i)×Option (I i)):M i i k l=0:=by
    change londonPhysicalPairMatrix μ _ _ (V i i) (hV i i) (hC i i) (hVB i i) k l=0
    rw [(hMat i i k l).2]
    simp [V,londonAdaptiveTaylorPotential]
  have hSym(i j:S)(k l:Option (I i)×Option (I j)):M i j k l=M i j l k:=
    london_physical_pair_matrix_symm μ (fun k=>(u i k).1) (fun k=>(u j k).1) (V i j) (hV i j) (hC i j) (hVB i j) k l
  have hVac(i j:S): (∀k l,M i j (none,k) (none,l)=0)∧(∀k l,M i j (k,none) (l,none)=0):=by
    by_cases h:i=j
    · subst j;exact ⟨fun _ _=>hZero _ _ _,fun _ _=>hZero _ _ _⟩
    · have hi(i:S):0≤ell i:=mul_nonneg hA (Real.log_nonneg (hR.trans (hS i)))
      have hMg(i:S):‖(u i none).1‖=1:=by
        have H:=hOrtho i none none
        rw [if_pos rfl,real_inner_self_eq_norm_sq] at H
        nlinarith [norm_nonneg (u i none).1]
      have hp:0<‖y i-y j‖:=by rw [←dist_eq_norm];exact (zero_lt_one.trans_le hR).trans_le ((hS i).trans (hSep i j h))
      have hs1:ell i≤‖y i-y j‖/10:=by rw [←dist_eq_norm];exact hSmall i j h
      have hs2:ell j≤‖y i-y j‖/10:=by rw [←dist_eq_norm,dist_comm];exact hSmall j i (Ne.symm h)
      have H:=actual_london_taylor_pair_vacuum_matrix μ I hDim u ell hi hSupp hMg hRot (y i-y j) hp i j hs1 hs2
      simp only [M,londonAdaptiveTaylorMatrix,londonAdaptiveTaylorPotential,londonAdaptiveTaylorBound,if_neg h]
      exact H
  refine ⟨hZero,hSym,fun i j=> (hVac i j).1,fun i j=>(hVac i j).2,?_,?_,?_⟩
  · intro i j k l
    have hSwap(p:E×E):V j i (p.2,p.1)=V i j p:=by
      by_cases h:i=j
      · subst j;simp [V,londonAdaptiveTaylorPotential]
      · simp only [V,londonAdaptiveTaylorPotential,if_neg h,if_neg (Ne.symm h)]
        rw [show y j-y i=-(y i-y j) by abel]
        exact london_neutral_taylor_swap _ _ _ _
    change londonPhysicalPairMatrix μ _ _ (V i j) (hV i j) (hC i j) (hVB i j) (none,none) (some k,some l)=
      londonPhysicalPairMatrix μ _ _ (V j i) (hV j i) (hC j i) (hVB j i) (none,none) (some l,some k)
    rw [(hMat i j _ _).2,(hMat j i _ _).2]
    let F:=fun p:E×E=>V j i p*(u j none).1 p.1*(u j (some l)).1 p.1*(u i none).1 p.2*(u i (some k)).1 p.2
    have H:=MeasureTheory.integral_prod_swap (μ:=μ) (ν:=μ) F
    -- swap the literal pair coordinates, then use the Coulomb orientation identity.
    calc
      _=(∫p:E×E,F p.swap ∂μ.prod μ):=by
        apply integral_congr_ae
        filter_upwards [] with p
        unfold F
        simp only [Prod.fst_swap,Prod.snd_swap]; rw [show V j i p.swap=V i j p from hSwap p]
        ring
      _=_:=H
  · intro i j f
    exact actual_london_physical_pair_compression μ (fun k=>(u i k).1) (fun k=>(u j k).1)
      (hOrtho i) (hOrtho j) (V i j) (hV i j) (hC i j) (hVB i j) f
  · intro v
    unfold londonTensorPhysicalResidualEnergy
    congr 1
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    by_cases h:i=j
    · subst j
      have hM:londonFiniteTensorPairOperator (fun s=>Option (I s)) i i (M i i) v=0:=by
        apply PiLp.ext;intro c
        simp [london_finite_tensor_pair_apply,hZero]
      simp [V,londonAdaptiveTaylorPotential,hM]
    · exact (actual_london_tensor_physical_pair_expectation μ (fun s=>Option (I s))
        (fun s t=>(u s t).1) hOrtho i j h (V i j) (hV i j) (hC i j) (hVB i j) v).2

#print axioms actual_london_adaptive_taylor_compression
end
end LondonLower
