import ASEP1DPhysicalRankHeightAllReal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
def initialHeightRay (ρ:ℝ) (η:ℤ→Bool) (x:ℤ):ℝ:=
  if 0≤x then -(∑j∈Finset.range x.toNat,labCenteredOcc ρ η (j:ℤ))
  else ∑j∈Finset.range x.natAbs,labCenteredOcc ρ η (-(j:ℤ)-1)
theorem initialHeightRay_measurable (ρ:ℝ) (x:ℤ):Measurable (fun η=>initialHeightRay ρ η x):=by
  unfold initialHeightRay
  split_ifs
  · exact (Finset.measurable_sum _ fun j _=>labCenteredOcc_measurable ρ _).neg
  · exact Finset.measurable_sum _ fun j _=>labCenteredOcc_measurable ρ _
theorem initialHeightRay_positive (ρ:ℝ) (η:ℤ→Bool) (x:ℤ) (hx:0≤x):
    (∑r∈Finset.Ioc 0 x,labCenteredOcc ρ (labFillOrigin true η) r)=
      ∑j∈Finset.range x.toNat,labCenteredOcc ρ η (j:ℤ):=by
  symm
  apply Finset.sum_bij (fun (j:ℕ) _=>(j:ℤ)+1)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc]
    have hcast:((x.toNat:ℕ):ℤ)=x:=Int.toNat_of_nonneg hx
    omega
  · intro i hi j hj h
    omega
  · intro r hr
    rw [Finset.mem_Ioc] at hr
    refine ⟨(r-1).toNat,?_,?_⟩
    · rw [Finset.mem_range]
      omega
    · omega
  · intro j hj
    unfold labCenteredOcc labOccReal labFillOrigin squeeze
    have h:(j:ℤ)+1≠0:=by omega
    simp [h]
theorem initialHeightRay_negative (ρ:ℝ) (η:ℤ→Bool) (x:ℤ) (hx:x<0):
    (∑r∈Finset.Ioc x 0,labCenteredOcc ρ (labFillOrigin true η) r)=
      (1-ρ)+(∑j∈Finset.range (x.natAbs-1),labCenteredOcc ρ η (-(j:ℤ)-1)):=by
  have h0:(0:ℤ)∈Finset.Ioc x 0:=Finset.mem_Ioc.mpr ⟨hx,le_rfl⟩
  rw [←Finset.insert_erase h0,Finset.sum_insert (Finset.notMem_erase _ _)]
  have hzero:labCenteredOcc ρ (labFillOrigin true η) 0=1-ρ:=by simp [labCenteredOcc,labOccReal,labFillOrigin]
  rw [hzero]
  congr 1
  symm
  apply Finset.sum_bij (fun (j:ℕ) _=>-(j:ℤ)-1)
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_erase,Finset.mem_Ioc]
    have hN:(x.natAbs:ℤ)= -x:=by omega
    omega
  · intro i hi j hj h
    omega
  · intro r hr
    rw [Finset.mem_erase,Finset.mem_Ioc] at hr
    refine ⟨(-r-1).toNat,?_,?_⟩
    · rw [Finset.mem_range]
      have hN:(x.natAbs:ℤ)= -x:=by omega
      omega
    · omega
  · intro j hj
    unfold labCenteredOcc labOccReal labFillOrigin squeeze
    have h:-(j:ℤ)-1≠0:=by omega
    have h1:¬(1:ℤ)< -(j:ℤ):=by omega
    simp [h,h1]
theorem initialHeightRay_AE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀x:ℤ,
      |actualCenteredHeight S ρ p a x 0-initialHeightRay ρ (envAt S a 0) x|≤1:=by
  filter_upwards [actualHeightSpatial_sumAE S hS ρ hρ hρ1 p hp,initialLab_particleAE S ρ hρ hρ1 p hp] with a hSum hInit
  intro x
  by_cases hx:0≤x
  · have H:=hSum 0 x hx 0
    rw [heightInitialOrigin_zero,sub_zero,hInit,initialHeightRay_positive _ _ _ hx] at H
    rw [H,initialHeightRay,if_pos hx,sub_self,abs_zero]
    norm_num
  · have hx':x<0:=lt_of_not_ge hx
    have H:=hSum x 0 hx'.le 0
    rw [heightInitialOrigin_zero,zero_sub,hInit,initialHeightRay_negative _ _ _ hx'] at H
    have hN:0<x.natAbs:=by omega
    have hN':x.natAbs=(x.natAbs-1)+1:=by omega
    rw [initialHeightRay,if_neg hx,hN',Finset.sum_range_succ]
    have E:actualCenteredHeight S ρ p a x 0-(∑j∈Finset.range (x.natAbs-1),labCenteredOcc ρ (envAt S a 0) (-(j:ℤ)-1)+labCenteredOcc ρ (envAt S a 0) (-((x.natAbs-1:ℕ):ℤ)-1))=
      1-ρ-labCenteredOcc ρ (envAt S a 0) (-((x.natAbs-1:ℕ):ℤ)-1):=by linarith
    rw [E]
    unfold labCenteredOcc labOccReal
    split_ifs <;> norm_num
#print axioms initialHeightRay_measurable
#print axioms initialHeightRay_positive
#print axioms initialHeightRay_negative
#print axioms initialHeightRay_AE
end
end ASEP1D
