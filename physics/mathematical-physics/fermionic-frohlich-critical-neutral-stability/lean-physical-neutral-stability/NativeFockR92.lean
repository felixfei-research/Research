import NativeFockR91

/-! True electronic probability density and its derivative for the
finite smooth compact Fock core. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit
variable {U:Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def jointFockMass (K:ℕ)(ψ:∀ n,U×Sector n→E)(X:U):ℝ :=
  finiteFockEnergy K (fun n z=>ψ n (X,z))

theorem actual_sector_mass_C1 {n:ℕ}(u:U×Sector n→E)
    (hs:ContDiff ℝ 1 u)(hc:HasCompactSupport u):
    ContDiff ℝ 1 (fun X=>sectorEnergy (fun z=>u (X,z))) ∧
    HasCompactSupport (fun X=>sectorEnergy (fun z=>u (X,z))) ∧
    ∀ X w, fderiv ℝ (fun X=>sectorEnergy (fun z=>u (X,z))) X w =
      2*pairEnergy (jointPartial u X w) (fun z=>u (X,z)) := by
  let F:U×Sector n→ℝ:=fun q=>inner ℝ (u q) (u q)
  have hF:ContDiff ℝ 1 F:=ContDiff.inner ℝ hs hs
  have hFc:HasCompactSupport F:=by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro q hq
    apply subset_tsupport
    by_contra H
    have hu0 : u q = 0 := by simpa [Function.mem_support] using H
    exact hq (by simp [F,hu0])
  have H:=actual_compact_marginal_smooth (volume:Measure (Sector n)) F hF hFc
  have he:(fun X=>sectorEnergy (fun z=>u (X,z)))=fun X=>∫ z,F (X,z) ∂volume:=by
    funext X
    unfold sectorEnergy F
    simp [ν,particleVolume_eq_volume,real_inner_self_eq_norm_sq]
  rw [he]
  refine ⟨H.1,H.2.1,?_⟩
  intro X w
  rw [H.2.2]
  have hder(z:Sector n):fderiv ℝ F (X,z) (w,0)=2*inner ℝ (jointPartial u X w z) (u (X,z)):=by
    have hline:HasDerivAt (fun t:ℝ=>(X+t•w,z)) (w,(0:Sector n)) 0:=by
      convert (((hasDerivAt_id (0:ℝ)).smul_const (w,(0:Sector n))).const_add (X,z)) using 1
      all_goals first | (funext t; simp) | simp
    have hFd:HasFDerivAt F (fderiv ℝ F (X,z)) (X+(0:ℝ)•w,z):=by
      simpa using (hF.differentiable le_rfl (X,z)).hasFDerivAt
    have hUd:HasFDerivAt u (fderiv ℝ u (X,z)) (X+(0:ℝ)•w,z):=by
      simpa using (hs.differentiable le_rfl (X,z)).hasFDerivAt
    have h1:=hFd.comp_hasDerivAt 0 hline
    have h2:=hUd.comp_hasDerivAt 0 hline
    have h3:=HasDerivAt.inner ℝ h2 h2
    have h4:=h1.deriv.symm.trans h3.deriv
    simpa [Function.comp_apply,jointPartial,real_inner_comm, two_mul,F] using h4
  simp_rw [hder,integral_const_mul]
  simp [pairEnergy,ν,particleVolume_eq_volume]

theorem actual_fock_mass_C1 (K:ℕ)(ψ:∀ n,U×Sector n→E)
    (hs:∀ n≤K,ContDiff ℝ 1 (ψ n))(hc:∀ n≤K,HasCompactSupport (ψ n)):
    ContDiff ℝ 1 (jointFockMass K ψ) ∧ HasCompactSupport (jointFockMass K ψ) ∧
    ∀ X w,fderiv ℝ (jointFockMass K ψ) X w=
      2*∑ n∈Finset.range (K+1),pairEnergy (jointPartial (ψ n) X w) (fun z=>ψ n (X,z)) := by
  let G(n:ℕ):U→ℝ:=fun X=>sectorEnergy (fun z=>ψ n (X,z))
  have h (n:ℕ) (hn:n∈Finset.range (K+1)):=actual_sector_mass_C1 (ψ n)
    (hs _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn))) (hc _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  have he:jointFockMass K ψ=∑ n ∈ Finset.range (K+1),G n:=by
    funext X
    simp [jointFockMass,finiteFockEnergy,G]
  rw [he]
  refine ⟨?_,?_,?_⟩
  · have he2:(∑ n ∈ Finset.range (K+1),G n)=(fun X=>∑ n ∈ Finset.range (K+1),G n X):=by funext X;simp
    rw [he2]
    exact ContDiff.sum (fun n hn=>(h n hn).1)
  · apply HasCompactSupport.of_support_subset_isCompact (K := ⋃ n ∈ Finset.range (K+1), tsupport (G n))
    · exact (Finset.range (K+1)).finite_toSet.isCompact_biUnion fun n hn=>(h n hn).2.1
    · intro X hX
      by_contra H
      apply hX
      have hz(n:ℕ)(hn:n∈Finset.range (K+1)): G n X=0 := by 
        by_contra hh
        exact H (mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨hn,subset_tsupport _ hh⟩⟩)
      simp only [Finset.sum_apply]
      exact Finset.sum_eq_zero hz
  · intro X w
    rw [fderiv_sum (fun n hn=>((h n hn).1.differentiable le_rfl _)),ContinuousLinearMap.sum_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n hn=>(h n hn).2.2 _ _)

end NeutralFrohlichFock
