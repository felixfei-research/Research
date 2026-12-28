import ASEPActualConveyorCloudStep
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def cutDiff (f:Finset Site→ℂ) (B:Finset Site) (x:ℤ) : ℂ := f (cloudCut (x-1) B)-f (cloudCut x B)

def cutRadius (B:Finset Site) : ℕ := (∑ x∈conveyorIndices B,x.natAbs)+1

theorem cutRadius_bounds (B:Finset Site) (x:ℤ) (hx:x∈conveyorIndices B) :
    -(cutRadius B:ℤ)<x ∧ x≤(cutRadius B:ℤ) := by
  have hs:=Finset.single_le_sum (f:=Int.natAbs) (fun _ _=>Nat.zero_le _) hx
  have hl:x≤(x.natAbs:ℤ):=Int.le_natAbs
  have hr:-x≤(x.natAbs:ℤ):=by simpa using (Int.le_natAbs (a:=-x))
  unfold cutRadius
  omega

theorem cutDiff_inactive (f:Finset Site→ℂ) (B:Finset Site) (x:ℤ) (hx:x∉conveyorIndices B) : cutDiff f B x=0 := by
  rw [cutDiff,cloudCut_inactive x B (fun h=>hx ((conveyorIndices_mem _ _).mpr h)),sub_self]

theorem actualCloudTelescope (f:Finset Site→ℂ) (B:Finset Site) :
    (∑ x∈conveyorIndices B, cutDiff f B x)=f (successorCloud B)-f B := by
  classical
  let M:=cutRadius B
  let H:ℤ:=M
  let N:=2*M
  have hH : cloudCut H B=B := cloudCut_high H B (fun x hx=>(cutRadius_bounds B x hx).2)
  have hL : cloudCut (H-(N:ℤ)) B=successorCloud B:=by
    apply cloudCut_low; intro x hx
    have hh: H-(N:ℤ) = -(cutRadius B:ℤ):=by unfold H N M; push_cast; ring
    rw [hh];exact (cutRadius_bounds B x hx).1
  have he : (∑ k∈Finset.range N,cutDiff f B (H-(k:ℤ)))=f (successorCloud B)-f B := by
    have hh:=Finset.sum_range_sub (fun k:ℕ=>f (cloudCut (H-(k:ℤ)) B)) N
    have heq: ∀ k:ℕ, cutDiff f B (H-(k:ℤ))=f (cloudCut (H-((k+1:ℕ):ℤ)) B)-f (cloudCut (H-(k:ℤ)) B):=by
      intro k; unfold cutDiff; push_cast;congr 2; ring
    simp_rw [heq];rw [hh,hL];simp [hH]
  rw [←he]
  have hfilter: (∑ k∈(Finset.range N).filter (fun k:ℕ=>H-(k:ℤ)∈conveyorIndices B),cutDiff f B (H-(k:ℤ)))=
    ∑ k∈Finset.range N,cutDiff f B (H-(k:ℤ)) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl;intro k hk;split_ifs with h
    · rfl
    · exact (cutDiff_inactive f B _ h).symm
  rw [←hfilter]
  symm
  apply Finset.sum_bij (fun (k:ℕ) _=>H-(k:ℤ))
  · intro k hk;exact (Finset.mem_filter.mp hk).2
  · intro k hk l hl he;omega
  · intro x hx
    have hbo:=cutRadius_bounds B x hx
    have hn:0≤H-x:=by change 0≤(cutRadius B:ℤ)-x;omega
    let k:ℕ:=(H-x).toNat
    have hk:(k:ℤ)=H-x:=Int.toNat_of_nonneg hn
    have hcast:(N:ℤ)=2*H:=by unfold N H; push_cast; ring
    have hi:k<N:=by omega
    have hh:H-(k:ℤ)=x:=by omega
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hh ▸ hx⟩,hh⟩
  · intro k hk;rfl

theorem actualCloudShiftBound (n:ℕ) (f:Finset Site→ℂ) (B:Finset Site) (hcard:B.card=n) :
    ‖f (successorCloud B)-f B‖^2≤(n:ℝ)*(∑ x∈conveyorIndices B,‖cutDiff f B x‖^2) := by
  rw [←actualCloudTelescope]
  have hh:=norm_sum_le (conveyorIndices B) (cutDiff f B)
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq (conveyorIndices B) (fun _=> (1:ℝ)) (fun x=>‖cutDiff f B x‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at hc
  apply ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>norm_nonneg _)).mpr hh).trans
  exact hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (conveyorIndices_card B).trans_eq hcard) (Finset.sum_nonneg fun _ _=>sq_nonneg _))

#print axioms actualCloudTelescope
#print axioms actualCloudShiftBound
end
end ASEPTwoPin
