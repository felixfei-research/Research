import RobinStripProfiles
import RobinStripLimitTail
import RobinLocalSurplusLimit
import RobinEndpointPairLimit
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 2500000
theorem strip_local_surplus_limit (s:StripLimitData) (i:Fin 2)
    (hMom:∀ᵐ x ∂(volume:Measure ℝ),x∈s.J→
      (∫ y in Ioo (0:ℝ) 1,(2*y-1)*s.P 1 i (stripCoordinates s.a s.b (x,y)))=
        (2*cos (s.k/2)-2*(∫ y in Ioo (0:ℝ) 1,stripCos s.k y))*s.A i x)
    {l t δ:ℝ} (hlt:l<t) (hδ:0<δ) (hIJ:Icc l t⊆s.J)
    {g:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) (hgc:HasCompactSupport g) (hSupp:tsupport g⊆Ioo l t)
    (hS:∀ n x,x∈Icc l t→localizedAxial (s.K n) (s.β n) (s.hβ n) x∈Ioo (0:ℝ) 1)
    (hW:∀ n x,x∈Icc l t→1/2≤localizedWidth (s.K n) (s.β n) (s.hβ n) x)
    (hSlope:∀ n,∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→
      DifferentiableAt ℝ (localizedRoof (s.K n) (s.β n) (s.hβ n)) x ∧ DifferentiableAt ℝ (localizedFloor (s.K n) (s.β n) (s.hβ n)) x ∧
      |localizedGraphSlope (s.K n) (s.β n) (s.hβ n) 0 x|≤1/δ ∧ |localizedGraphSlope (s.K n) (s.β n) (s.hβ n) 1 x|≤1/δ)
    (hD:∀ j,∀ᵐ x ∂(volume:Measure ℝ),x∈Ioo l t→Tendsto (fun n=>localizedGraphSlope (s.K n) (s.β n) (s.hβ n) j x) atTop (𝓝 s.a)):
    Tendsto (fun n=>(∫ x,localizedSurplusWeight (s.K n) (s.β n) (s.hβ n) 0 g x*localizedEndpointTrace (s.K n) (s.β n) (s.hβ n) (s.u n i) 0 x)+
      (∫ x,localizedSurplusWeight (s.K n) (s.β n) (s.hβ n) 1 g x*localizedEndpointTrace (s.K n) (s.β n) (s.hβ n) (s.u n i) 1 x)) atTop
      (𝓝 (s.surplus*(∫ x,g x*s.A i x))) := by
  have hG:MemLp g 2 volume:=hg.continuous.memLp_of_hasCompactSupport hgc
  have hSupp':Function.support g⊆Icc l t:=(subset_tsupport _).trans (hSupp.trans Ioo_subset_Icc_self)
  have hgS:=hSupp'.trans hIJ
  have hs:∀ x∉Icc l t,g x=0:=fun x hx=>Function.notMem_support.mp (fun h=>hx (hSupp' h))
  obtain ⟨G,hG0,hGb⟩:=continuous_compact_abs_bound hg.continuous hgc
  have HE:=localized_endpoint_pair_limit s.K s.β s.hβ (fun n=>s.u n i) s.J s.Jopen s.a s.b hG0 hlt.le hg.continuous hSupp' hIJ hGb
    s.hInterior s.hRoofPoint s.hFloorPoint hS hW (s.V i) (s.P 1 i) s.Cnonneg (fun n=>s.hBound n i) (s.hV i) (s.hP 1 i)
  rw [strip_endpoint_pair_readout s.J s.a s.b s.k (s.V i) (s.P 1 i) (s.A i) (s.hRank i) hMom hg.continuous.measurable hG hgS] at HE
  have Hne (x:ℝ):∀ᵐ y ∂(volume:Measure ℝ),y≠x:=by
    rw [ae_iff];simp
  have hSlope' (n:ℕ) (j:Fin 2):∀ᵐ x ∂(volume:Measure ℝ),x∈Icc l t→|localizedGraphSlope (s.K n) (s.β n) (s.hβ n) j x|≤1/δ:=by
    filter_upwards [hSlope n,Hne l,Hne t] with x hx hl ht hX
    have h:=hx ⟨lt_of_le_of_ne hX.1 (Ne.symm hl),lt_of_le_of_ne hX.2 ht⟩
    fin_cases j
    · exact h.2.2.1
    · exact h.2.2.2
  have hD' (j:Fin 2):∀ᵐ x ∂(volume:Measure ℝ),x∈Icc l t→Tendsto (fun n=>localizedGraphSlope (s.K n) (s.β n) (s.hβ n) j x) atTop (𝓝 s.a):=by
    filter_upwards [hD j,Hne l,Hne t] with x hx hl ht hX
    exact hx ⟨lt_of_le_of_ne hX.1 (Ne.symm hl),lt_of_le_of_ne hX.2 ht⟩
  have HP:Tendsto (fun n=>s.β n*alignedThickness (s.K n)) atTop (𝓝 s.p) ∨ Tendsto (fun n=>s.β n*alignedThickness (s.K n)) atTop atTop:=s.pLimit.imp And.left And.left
  have H:=local_surplus_limit s.K s.β s.hβ (fun n=>s.u n i) hlt.le (show 0≤1/δ by positivity) hG0 s.Cnonneg hg.continuous.measurable hG hGb hs hW hSlope'
    (fun n=>s.hTrace n i) s.a (2*cos (s.k/2)*(∫ x,g x*s.A i x)) s.p HP s.pnonneg s.hρ hD' (fun x hx=>s.hWidthPoint x (hIJ hx))
    (fun x hx=>by
      filter_upwards [s.hInterior x (hIJ hx)] with n hn
      exact hn) HE
  convert H using 2
  classical
  unfold StripLimitData.surplus
  split_ifs with h
  · have hk:s.k=2*evenRoot (s.p/2):=by
      rcases s.pLimit with ⟨_,hk⟩|⟨hInf,_⟩
      · exact hk
      · exfalso
        have H1:∀ᶠ n in atTop,s.p+1≤s.β n*alignedThickness (s.K n):=(tendsto_atTop.1 hInf) _
        have H2:∀ᶠ n in atTop,s.β n*alignedThickness (s.K n)<s.p+1:=h.eventually (gt_mem_nhds (by linarith))
        obtain ⟨n,h1,h2⟩:=(H1.and H2).exists
        exact (not_lt_of_ge h1) h2
    rw [show s.k/2=evenRoot (s.p/2) by rw [hk];ring]
    ring
  · simp
#print axioms strip_local_surplus_limit
end RobinFull
