import LondonActualNeutralSpectatorCore
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S T:Type*}[Fintype S][DecidableEq S][Fintype T][DecidableEq T]
variable {I:Type*}[Fintype I][DecidableEq I]

def londonAssignedNeutralShiftedForm (b:I→E)(W:S→E→ℝ)(e:S→ℝ)(F:((S⊕T)→E)→ℝ):ℝ:=
  ∑i:S,((∫q:(S⊕T)→E,londonOneBodySiteDensity b F q (Sum.inl i) ∂londonManyMeasure μ (S⊕T))-
    (∫q:(S⊕T)→E,W i (q (Sum.inl i))*(F q)^2 ∂londonManyMeasure μ (S⊕T))-
      e i*(∫q:(S⊕T)→E,(F q)^2 ∂londonManyMeasure μ (S⊕T)))

def londonAssignedNeutralCoulomb (y:S→E)(F:((S⊕T)→E)→ℝ):ℝ:=
  (1/2:ℝ)*(∑i:S,∑j:S,if i=j then 0 else
    ∫q:(S⊕T)→E,londonNeutralPairPotential (y j-y i) (q (Sum.inl i)) (q (Sum.inl j))*(F q)^2 ∂londonManyMeasure μ (S⊕T))

/-- Lift any actual uniform neutral compact-core estimate to a spatial
component with arbitrarily many spectator electrons. Absolute
integrability of every kinetic, nuclear, shell and neutral pair term is
proved for the literal compact C¹ full wave. The conditional neutral
fibers are genuine localized C¹ waves, and their estimate integrates
without any neutral-versus-defect factorization of the full wave. -/
theorem actual_london_neutral_spectator_lower (hDim:Module.finrank ℝ E=3)(b:OrthonormalBasis I ℝ E)
    (y:S→E)(ℓ:S→ℝ)(W:S→E→ℝ)(e:S→ℝ)(d:S→ℝ)
    (hW:∀i,Measurable (W i))(hd:∀i,0≤d i)(hB:∀i x,0≤W i x ∧ W i x≤d i)
    (hSep:∀i j,i≠j→0<dist (y i) (y j))
    (hSmall:∀i j,i≠j→ℓ i≤dist (y i) (y j)/10)
    (θ K:ℝ)
    (hLocal:∀f:(S→E)→ℝ,ContDiff ℝ 1 f→
      (∃r:S→ℝ,(∀i,r i<ℓ i) ∧ ∀x i,r i≤‖x i‖→f x=0)→
      -(∫x:S→E,(f x)^2 ∂londonManyMeasure μ S)*K≤
        (1-θ)*londonManyLiteralShiftedForm μ b W e f+londonManyLiteralNeutralCoulomb μ y f)
    (F:((S⊕T)→E)→ℝ)(hF:ContDiff ℝ 1 F)(hFS:HasCompactSupport F)
    (r:S→ℝ)(hr:∀i,r i<ℓ i)(hR:∀q i,r i≤‖q (Sum.inl i)‖→F q=0):
    -(∫q:(S⊕T)→E,(F q)^2 ∂londonManyMeasure μ (S⊕T))*K≤
      (1-θ)*londonAssignedNeutralShiftedForm μ b W e F+londonAssignedNeutralCoulomb μ y F:=by
  let ν:=londonManyMeasure μ (S⊕T)
  let νN:=londonManyMeasure μ S
  let νT:=londonManyMeasure μ T
  let sp:=londonNeutralSpectatorSplit (E:=E) S T
  let mass:=fun q:(S⊕T)→E=>(F q)^2
  let A:=fun i:S=>fun q:(S⊕T)→E=>londonOneBodySiteDensity b F q (Sum.inl i)
  let B:=fun i:S=>fun q:(S⊕T)→E=>W i (q (Sum.inl i))*(F q)^2
  let C:=fun i j:S=>fun q:(S⊕T)→E=>if i=j then 0 else
    londonNeutralPairPotential (y j-y i) (q (Sum.inl i)) (q (Sum.inl j))*(F q)^2
  have hm:Integrable mass ν:=(hF.continuous.memLp_of_hasCompactSupport hFS).integrable_sq
  obtain ⟨R,hR0,hRS⟩:=london_many_compact_radius F hFS
  have hAd:=actual_london_ionic_compact_core_admissible μ hDim b F hF hR0.le hRS
  have hA(i:S):Integrable (A i) ν:=by
    have hK:Integrable (fun q:(S⊕T)→E=>∑j:I,(londonSiteSlope F q (Sum.inl i) (b j))^2) ν:=
      integrable_finset_sum Finset.univ (fun j _=>(hAd.2.1 (Sum.inl i) j).integrable_sq)
    have hV:Integrable (fun q:(S⊕T)→E=>(1-2*‖q (Sum.inl i)‖⁻¹)*(F q)^2) ν:=by
      apply (hAd.2.2 (Sum.inl i)).mono' ((show Measurable (fun q:(S⊕T)→E=>1-2*‖q (Sum.inl i)‖⁻¹) by measurability).aestronglyMeasurable.mul hAd.1.integrable_sq.1)
      filter_upwards [] with q
      change |(1-2*‖q (Sum.inl i)‖⁻¹)*(F q)^2|≤_
      rw [abs_mul,abs_of_nonneg (sq_nonneg (F q))]
    exact (hK.add hV).const_mul _
  have hBi(i:S):Integrable (B i) ν:=by
    apply (hm.const_mul (d i)).mono' (((hW i).comp (measurable_pi_apply (Sum.inl i))).aestronglyMeasurable.mul hm.1)
    filter_upwards [] with q
    change |W i (q (Sum.inl i))*(F q)^2|≤d i*(F q)^2
    rw [abs_mul,abs_of_nonneg (hB i _).1,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hB i _).2 (sq_nonneg _)
  have hCi(i j:S):Integrable (C i j) ν:=by
    by_cases hij:i=j
    · simp [C,hij]
    · let Y:=fun i:S=>-y i
      have hDist(i j:S):dist (Y i) (Y j)=dist (y i) (y j):=dist_neg_neg _ _
      have hSepY(i j:S)(h:i≠j):0<dist (Y i) (Y j):=by rw [hDist];exact hSep i j h
      have hSmallY(i j:S)(h:i≠j):ℓ i≤dist (Y i) (Y j)/10:=by rw [hDist];exact hSmall i j h
      let V:=fun q:(S⊕T)→E=>londonManyPairCutoff Y ℓ i j (fun k=>q (Sum.inl k))
      have hVm:Measurable V:=(london_many_pair_cutoff_measurable Y ℓ i j).comp
        (measurable_pi_lambda _ (fun k=>measurable_pi_apply (Sum.inl k)))
      have hVb(q:((S⊕T)→E)):|V q|≤8*(dist (Y i) (Y j))⁻¹:=london_many_pair_cutoff_bound Y ℓ hSepY hSmallY i j _
      have hVE:C i j=(fun q=>V q*(F q)^2):=by
        funext q
        unfold C V londonManyPairCutoff
        rw [if_neg hij,if_neg hij]
        by_cases hq:‖q (Sum.inl i)‖≤ℓ i ∧ ‖q (Sum.inl j)‖≤ℓ j
        · rw [if_pos hq]
          rw [show Y i-Y j=y j-y i by unfold Y;abel]
        · rw [if_neg hq]
          push_neg at hq
          by_cases hi:ℓ i≤‖q (Sum.inl i)‖
          · simp [hR q i ((hr i).le.trans hi)]
          · have hj:ℓ j≤‖q (Sum.inl j)‖:=(hq (le_of_not_ge hi)).le
            simp [hR q j ((hr j).le.trans hj)]
      rw [hVE]
      apply (hm.const_mul (8*(dist (Y i) (Y j))⁻¹)).mono' (hVm.aestronglyMeasurable.mul hm.1)
      filter_upwards [] with q
      change |V q*(F q)^2|≤(8*(dist (Y i) (Y j))⁻¹)*(F q)^2
      rw [abs_mul,abs_of_nonneg (sq_nonneg (F q))]
      exact mul_le_mul_of_nonneg_right (hVb q) (sq_nonneg _)
  let m':=fun z:T→E=>∫x:S→E,mass (sp.symm (x,z)) ∂νN
  let A':=fun i:S=>fun z:T→E=>∫x:S→E,A i (sp.symm (x,z)) ∂νN
  let B':=fun i:S=>fun z:T→E=>∫x:S→E,B i (sp.symm (x,z)) ∂νN
  let C':=fun i j:S=>fun z:T→E=>∫x:S→E,C i j (sp.symm (x,z)) ∂νN
  let D':=fun z:T→E=>∑i:S,(A' i z-B' i z-e i*m' z)
  let V':=fun z:T→E=>(1/2:ℝ)*∑i:S,∑j:S,C' i j z
  have hMF:=london_neutral_spectator_fubini μ mass hm
  have hAF(i:S):=london_neutral_spectator_fubini μ (A i) (hA i)
  have hBF(i:S):=london_neutral_spectator_fubini μ (B i) (hBi i)
  have hCF(i j:S):=london_neutral_spectator_fubini μ (C i j) (hCi i j)
  have hM':Integrable m' νT:=hMF.2.1
  have hA'(i:S):Integrable (A' i) νT:=(hAF i).2.1
  have hB'(i:S):Integrable (B' i) νT:=(hBF i).2.1
  have hC'(i j:S):Integrable (C' i j) νT:=(hCF i j).2.1
  have hD':Integrable D' νT:=integrable_finset_sum Finset.univ (fun i _=>((hA' i).sub (hB' i)).sub (hM'.const_mul (e i)))
  have hV':Integrable V' νT:=(integrable_finset_sum Finset.univ (fun i _=>integrable_finset_sum Finset.univ (fun j _=>hC' i j))).const_mul _
  have hSlice(z:T→E):-(m' z)*K≤(1-θ)*D' z+V' z:=by
    let f:=londonNeutralSpectatorSlice F z
    have hf:ContDiff ℝ 1 f:=london_neutral_spectator_slice_smooth F hF z
    have hS:∀x i,r i≤‖x i‖→f x=0:=london_neutral_spectator_slice_support F r hR z
    have H:=hLocal f hf ⟨r,hr,hS⟩
    have hD:londonManyLiteralShiftedForm μ b W e f=D' z:=by
      unfold londonManyLiteralShiftedForm D' A' B' m' A B mass
      apply Finset.sum_congr rfl;intro i _
      have H:(fun x:S→E=>londonOneBodySiteDensity b f x i)=fun x:S→E=>londonOneBodySiteDensity b F (sp.symm (x,z)) (Sum.inl i):=
        funext (fun x=>london_neutral_spectator_site_density b F z x i)
      rw [H]
      rfl
    have hV:londonManyLiteralNeutralCoulomb μ y f=V' z:=by
      unfold londonManyLiteralNeutralCoulomb V' C' C
      congr 1;apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _
      by_cases hij:i=j
      · simp [hij]
      · simp only [if_neg hij]
        rfl
    rw [hD,hV] at H
    exact H
  have H:=integral_mono (hM'.neg.mul_const K) ((hD'.const_mul (1-θ)).add hV') hSlice
  have hDRead:(∫z:T→E,D' z ∂νT)=londonAssignedNeutralShiftedForm μ b W e F:=by
    unfold D' londonAssignedNeutralShiftedForm
    have HE:=integral_finset_sum (μ:=νT) Finset.univ (fun i _=>((hA' i).sub (hB' i)).sub (hM'.const_mul (e i)))
    change (∫z:T→E,∑i:S,(A' i z-B' i z-e i*m' z) ∂νT)=∑i:S,∫z:T→E,A' i z-B' i z-e i*m' z ∂νT at HE
    rw [HE]
    apply Finset.sum_congr rfl;intro i _
    have HS:=integral_sub ((hA' i).sub (hB' i)) (hM'.const_mul (e i))
    change (∫z:T→E,A' i z-B' i z-e i*m' z ∂νT)=(∫z:T→E,A' i z-B' i z ∂νT)-∫z:T→E,e i*m' z ∂νT at HS
    have HT:=integral_sub (hA' i) (hB' i)
    change (∫z:T→E,A' i z-B' i z ∂νT)=(∫z:T→E,A' i z ∂νT)-∫z:T→E,B' i z ∂νT at HT
    rw [HS,HT,integral_const_mul,(hAF i).2.2,(hBF i).2.2,hMF.2.2]
  have hVRead:(∫z:T→E,V' z ∂νT)=londonAssignedNeutralCoulomb μ y F:=by
    unfold V' londonAssignedNeutralCoulomb
    rw [integral_const_mul,integral_finset_sum _ (fun i _=>integrable_finset_sum Finset.univ (fun j _=>hC' i j))]
    congr 1
    apply Finset.sum_congr rfl;intro i _
    rw [integral_finset_sum _ (fun j _=>hC' i j)]
    apply Finset.sum_congr rfl;intro j _
    rw [(hCF i j).2.2]
    unfold C
    by_cases hij:i=j <;> simp [hij]
  change (∫z:T→E,-(m' z)*K ∂νT)≤∫z:T→E,(1-θ)*D' z+V' z ∂νT at H
  rw [integral_mul_const,integral_neg,integral_add (hD'.const_mul _) hV',integral_const_mul,hDRead,hVRead,hMF.2.2] at H
  exact H

#print axioms actual_london_neutral_spectator_lower
end
end LondonLower
