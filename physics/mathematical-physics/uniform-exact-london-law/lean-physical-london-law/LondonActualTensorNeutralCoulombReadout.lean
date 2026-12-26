import LondonActualFinitePhysicalCoulombLower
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

def londonTensorPhysicalCoulombEnergy
    (u:(s:S)→Option (I s)→Lp ℝ 2 μ)(y:S→E)(v:LondonTensorH I):ℝ:=
  (1/2:ℝ)*(∑s:S,∑t:S,if s=t then 0 else
    ∫x:S→E,londonNeutralPairPotential (y s-y t) (x s) (x t)*(londonTensorProductWave μ (fun s=>Option (I s)) u v x)^2 ∂Measure.pi (fun _:S=>μ))

/-- Exact identification with the untruncated physical neutral Coulomb
interaction for every finite genuine Dirichlet-product wave. The
cutoff does not change the energy on the actual local supports. -/
theorem actual_london_tensor_neutral_coulomb_readout
    (b:OrthonormalBasis (Fin 3) ℝ E)(u:(s:S)→Option (I s)→LondonAtomicH1Graph μ)
    (hOrtho:∀s i j,⟪(u s i).1,(u s j).1⟫_ℝ=if i=j then 1 else 0)
    (y:S→E)(s:S→ℝ){A R:ℝ}(hA:0≤A)(hR:1≤R)(hS:∀i,R≤s i)
    (hSep:∀i j,i≠j→s i≤dist (y i) (y j))
    (hSmall:∀i j,i≠j→A*Real.log (s i)≤dist (y i) (y j)/10)
    (hSupp:∀i j,u i j∈londonAtomicDirichlet μ (A*Real.log (s i)))(v:LondonTensorH I):
    londonTensorPhysicalCoulombEnergy μ I (fun s t=>(u s t).1) y v=
      londonTensorPhysicalDipoleEnergy μ I (fun s t=>(u s t).1) (londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y) (londonLocalCoordinate b (fun i=>A*Real.log (s i))) v+
      londonTensorPhysicalResidualEnergy μ I (fun s t=>(u s t).1) (londonAdaptiveTaylorPotential y (fun i=>A*Real.log (s i))) v:=by
  let ν:=Measure.pi (fun _:S=>μ)
  let ell:=fun i=>A*Real.log (s i)
  let χ:=londonLocalCoordinate b ell
  let T:=londonHessianTensor (fun x k=>⟪b k,x⟫_ℝ) y
  let V:=londonAdaptiveTaylorPotential y ell
  let ψ:=londonTensorProductWave μ (fun s=>Option (I s)) (fun s t=>(u s t).1) v
  have hEll(i:S):0≤ell i:=mul_nonneg hA (Real.log_nonneg (hR.trans (hS i)))
  have hOrbs:∀ᵐx:S→E ∂ν,∀i:S,∀j:Option (I i),ell i≤‖x i‖→(u i j).1 (x i)=0:=by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact (Measure.quasiMeasurePreserving_eval (fun _:S=>μ) i).ae (actual_london_dirichlet_zero_exterior μ _ _ (hSupp i j))
  have hWave:∀ᵐx:S→E ∂ν,∀i:S,ell i≤‖x i‖→ψ x=0:=by
    filter_upwards [hOrbs] with x hx
    intro i hi
    unfold ψ londonTensorProductWave
    apply Finset.sum_eq_zero;intro c _
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hx i (c i) hi),mul_zero]
  let F:=fun (i j:S)(k l:Fin 3)(x:S→E)=>T (i,k) (j,l)*(χ (i,k) (x i)*χ (j,l) (x j)*(ψ x)^2)
  have hF(i j:S)(k l:Fin 3):Integrable (F i j k l) ν:=by
    by_cases h:i=j
    · subst j
      have H:T (i,k) (i,l)=0:=by simp [T,londonHessianTensor]
      simp [F,H]
    · exact ((actual_london_tensor_physical_coordinate_expectation μ (fun s=>Option (I s))
        (fun s t=>(u s t).1) hOrtho i j h (χ (i,k)) (χ (j,l))
        (london_local_coordinate_measurable b ell _) (london_local_coordinate_measurable b ell _)
        (hEll i) (hEll j) (london_local_coordinate_bound b ell hEll _) (london_local_coordinate_bound b ell hEll _) v).1).const_mul _
  let DR:=fun (i j:S) (x:S→E)=>∑k:Fin 3,∑l:Fin 3,F i j k l x
  have hDR(i j:S):Integrable (DR i j) ν:=integrable_finset_sum _ (fun k _=>integrable_finset_sum _ (fun l _=>hF i j k l))
  have hRV(i j:S):Integrable (fun x:S→E=>V i j (x i,x j)*(ψ x)^2) ν:=by
    by_cases h:i=j
    · subst j;simp [V,londonAdaptiveTaylorPotential]
    · exact (actual_london_tensor_physical_pair_expectation μ (fun s=>Option (I s))
        (fun s t=>(u s t).1) hOrtho i j h (V i j) (london_adaptive_taylor_measurable y ell i j)
        (london_adaptive_taylor_bound_nonneg y s hA hR hS i j)
        (london_adaptive_taylor_potential_bound y s hA hR hS hSep hSmall i j) v).1
  have hPair(i j:S): (if i=j then 0 else
    ∫x:S→E,londonNeutralPairPotential (y i-y j) (x i) (x j)*(ψ x)^2 ∂ν)=
      (∑k:Fin 3,∑l:Fin 3,T (i,k) (j,l)*(∫x:S→E,χ (i,k) (x i)*χ (j,l) (x j)*(ψ x)^2 ∂ν))+
      (∫x:S→E,V i j (x i,x j)*(ψ x)^2 ∂ν):=by
    by_cases h:i=j
    · subst j
      have H(k l:Fin 3):T (i,k) (i,l)=0:=by simp [T,londonHessianTensor]
      simp [H,V,londonAdaptiveTaylorPotential]
    · rw [if_neg h]
      have hp:0<dist (y i) (y j):=(zero_lt_one.trans_le hR).trans_le ((hS i).trans (hSep i j h))
      have HE:(fun x:S→E=>londonNeutralPairPotential (y i-y j) (x i) (x j)*(ψ x)^2)=ᶠ[ae ν]
          fun x:S→E=>DR i j x+V i j (x i,x j)*(ψ x)^2:=by
        filter_upwards [hWave] with x hx
        by_cases hi:ell i≤‖x i‖
        · simp [DR,F,hx i hi]
        · by_cases hj:ell j≤‖x j‖
          · simp [DR,F,hx j hj]
          · have hd:=actual_london_local_dipole_cartesian b y ell i j h hp (x i) (x j) (le_of_not_ge hi) (le_of_not_ge hj)
            have hDRx:DR i j x=londonPhysicalTruncatedDipole T χ i j (x i,x j)*(ψ x)^2:=by
              unfold DR londonPhysicalTruncatedDipole
              simp only [Finset.sum_mul]
              apply Finset.sum_congr rfl;intro k _
              apply Finset.sum_congr rfl;intro l _
              unfold F;ring
            rw [hDRx,hd]
            unfold V londonAdaptiveTaylorPotential londonNeutralTaylorResidual
            rw [if_neg h,if_pos ⟨le_of_not_ge hi,le_of_not_ge hj⟩]
            ring
      rw [integral_congr_ae HE]
      rw [integral_add (hDR i j) (hRV i j)]
      unfold DR
      rw [integral_finset_sum _ (fun k _=>integrable_finset_sum _ (fun l _=>hF i j k l))]
      simp_rw [integral_finset_sum _ (fun l _=>hF i j _ l)]
      simp_rw [F,integral_const_mul]
  unfold londonTensorPhysicalCoulombEnergy londonTensorPhysicalDipoleEnergy londonTensorPhysicalResidualEnergy
  change (1/2:ℝ)*(∑i:S,∑j:S,if i=j then 0 else ∫x:S→E,londonNeutralPairPotential (y i-y j) (x i) (x j)*(ψ x)^2 ∂ν)=_
  simp_rw [hPair,Finset.sum_add_distrib]
  rw [mul_add]
  congr 1
  simp_rw [Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]

#print axioms actual_london_tensor_neutral_coulomb_readout
end
end LondonLower
