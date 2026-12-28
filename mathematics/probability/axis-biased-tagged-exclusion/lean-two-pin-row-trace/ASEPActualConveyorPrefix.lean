import ASEPActualConveyorRowEnergy
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

theorem actualCloudPrefix (f:Finset Site→ℂ) (B:Finset Site) (x:ℤ) :
    (∑ y∈(conveyorIndices B).filter (fun y=>x<y),cutDiff f B y)=f (cloudCut x B)-f B := by
  classical
  let H:ℤ:=max (cutRadius B:ℤ) x
  let N:ℕ:=(H-x).toNat
  have hxH:x≤H:=le_max_right _ _
  have hcast:(N:ℤ)=H-x:=Int.toNat_of_nonneg (sub_nonneg.mpr hxH)
  have hH : cloudCut H B=B := cloudCut_high H B (fun k hk=>(cutRadius_bounds B k hk).2.trans (le_max_left _ _))
  have he : (∑ k∈Finset.range N,cutDiff f B (H-(k:ℤ)))=f (cloudCut x B)-f B := by
    have hh:=Finset.sum_range_sub (fun k:ℕ=>f (cloudCut (H-(k:ℤ)) B)) N
    have heq:∀ k:ℕ,cutDiff f B (H-(k:ℤ))=f (cloudCut (H-((k+1:ℕ):ℤ)) B)-f (cloudCut (H-(k:ℤ)) B):=by
      intro k;unfold cutDiff;push_cast;congr 2;ring
    simp_rw [heq];rw [hh,show H-(N:ℤ)=x by omega];simp [hH]
  rw [←he]
  have hfilter: (∑ k∈(Finset.range N).filter (fun k:ℕ=>H-(k:ℤ)∈conveyorIndices B),cutDiff f B (H-(k:ℤ)))=
    ∑ k∈Finset.range N,cutDiff f B (H-(k:ℤ)) := by
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro k hk;split_ifs with h
    ·rfl
    ·exact (cutDiff_inactive f B _ h).symm
  rw [←hfilter];symm
  apply Finset.sum_bij (fun (k:ℕ) _=>H-(k:ℤ))
  ·intro k hk
   obtain ⟨hkr,hkm⟩:=Finset.mem_filter.mp hk
   have hlt:=Finset.mem_range.mp hkr
   exact Finset.mem_filter.mpr ⟨hkm,by omega⟩
  ·intro k hk l hl hh;omega
  ·intro y hy
   obtain ⟨hym,hyx⟩:=Finset.mem_filter.mp hy
   have hyH:y≤H:=(cutRadius_bounds B y hym).2.trans (le_max_left _ _)
   let k:ℕ:=(H-y).toNat
   have hk:(k:ℤ)=H-y:=Int.toNat_of_nonneg (sub_nonneg.mpr hyH)
   have hlt:k<N:=by omega
   have hh:H-(k:ℤ)=y:=by omega
   exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,by rw [hh];exact hym⟩,hh⟩
  · intro k hk;rfl

def pathEnergyReal (f:Finset Site→ℂ) (B:Finset Site) : ℝ := ∑ x∈conveyorIndices B,‖cutDiff f B x‖^2

theorem pathEnergy_nonneg (f:Finset Site→ℂ) (B:Finset Site) : 0≤pathEnergyReal f B:=Finset.sum_nonneg fun _ _=>sq_nonneg _

theorem prefix_bound (n:ℕ) (g:Finset Site→ℂ) (B:Finset Site) (hc:B.card=n) (x:ℤ) :
    ‖g (cloudCut x B)-g B‖^2≤(n:ℝ)*pathEnergyReal g B := by
  rw [←actualCloudPrefix]
  let S:Finset ℤ:=(conveyorIndices B).filter (fun y=>x<y)
  have hh:= norm_sum_le S (cutDiff g B)
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq S (fun _=>(1:ℝ)) (fun y=>‖cutDiff g B y‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hcs
  have hn:S.card≤n:=((Finset.card_filter_le _ _).trans (conveyorIndices_card B)).trans_eq hc
  have he : (∑ y∈S,‖cutDiff g B y‖^2)≤pathEnergyReal g B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>sq_nonneg _)
  apply ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>norm_nonneg _)).mpr hh).trans
  exact hcs.trans (mul_le_mul (by exact_mod_cast hn) he (Finset.sum_nonneg fun _ _=>sq_nonneg _) (by positivity))

theorem triangular_prefix_bound (n:ℕ) (g:Finset Site→ℂ) (B:Finset Site) (hc:B.card=n) :
    (∑ x∈conveyorIndices B,‖g B-g (cloudCut x B)‖^2)≤(n:ℝ)^2*pathEnergyReal g B := by
  calc
    _ ≤ ∑ x∈conveyorIndices B,(n:ℝ)*pathEnergyReal g B:=Finset.sum_le_sum (fun x _=>by rw [norm_sub_rev];exact prefix_bound n g B hc x)
    _ = ((conveyorIndices B).card:ℝ)*((n:ℝ)*pathEnergyReal g B):=by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (n:ℝ)*((n:ℝ)*pathEnergyReal g B):=mul_le_mul_of_nonneg_right (by exact_mod_cast (conveyorIndices_card B).trans_eq hc) (mul_nonneg (Nat.cast_nonneg _) (pathEnergy_nonneg g B))
    _ = _ := by ring

#print axioms actualCloudPrefix
#print axioms triangular_prefix_bound
end
end ASEPTwoPin
