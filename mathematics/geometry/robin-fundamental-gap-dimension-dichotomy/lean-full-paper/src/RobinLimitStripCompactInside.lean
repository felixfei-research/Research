import RobinLimitStripGeometry
noncomputable section
open Set Filter Metric
open scoped Topology NNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem localized_strip_compact_inside (K:ℕ→DiameterAlignedBody) (β:ℕ→ℝ) (hβ:∀ n,0<β n)
    (J:Set ℝ) (a b:ℝ)
    (hS:∀ l r, l ∈ J → r ∈ J → ∀ᶠ n in atTop,∀ s ∈ Icc l r, localizedAxial (K n) (β n) (hβ n) s∈Ioo (0:ℝ) 1)
    (hR:∀ l r, l ∈ J → r ∈ J → TendstoUniformlyOn (fun n=>localizedRoof (K n) (β n) (hβ n)) (fun x=>a*x+b+1) atTop (Icc l r))
    (hF:∀ l r, l ∈ J → r ∈ J → TendstoUniformlyOn (fun n=>localizedFloor (K n) (β n) (hβ n)) (fun x=>a*x+b) atTop (Icc l r))
    {C:Set (Point 2)} (hC:IsCompact C) (hCJ:C⊆limitStrip J a b) :
    ∀ᶠ n in atTop,C⊆(localizedRegion (K n) (β n) (hβ n)).carrier := by
  by_cases hN:C.Nonempty
  · let X:=euclideanX '' C
    have hX:IsCompact X:=hC.image euclideanX_lipschitz.continuous
    have hXN:X.Nonempty:=hN.image _
    let l:=sInf X
    let r:=sSup X
    have hl:l∈X:=hX.sInf_mem hXN
    have hr:r∈X:=hX.sSup_mem hXN
    have hXJ:X⊆J:=by rintro x ⟨z,hz,rfl⟩;exact (hCJ hz).1
    have hlJ:=hXJ hl
    have hrJ:=hXJ hr
    let L (z:Point 2):=euclideanY z-(a*euclideanX z+b)
    let R (z:Point 2):=a*euclideanX z+b+1-euclideanY z
    have hLc:Continuous L:=euclideanY_lipschitz.continuous.sub (continuous_const.mul euclideanX_lipschitz.continuous |>.add continuous_const)
    have hRc:Continuous R:=(continuous_const.mul euclideanX_lipschitz.continuous |>.add continuous_const |>.add continuous_const).sub euclideanY_lipschitz.continuous
    obtain ⟨z₁,hz₁,hLmin⟩:=hC.exists_isMinOn hN hLc.continuousOn
    obtain ⟨z₂,hz₂,hRmin⟩:=hC.exists_isMinOn hN hRc.continuousOn
    have hL0:0<L z₁:=sub_pos.mpr (hCJ hz₁).2.1
    have hR0:0<R z₂:=sub_pos.mpr (hCJ hz₂).2.2
    let δ:=min (L z₁) (R z₂)/2
    have hδ:0<δ:=by dsimp [δ];positivity
    have hFL:=Metric.tendstoUniformlyOn_iff.mp (hF l r hlJ hrJ) δ hδ
    have hRL:=Metric.tendstoUniformlyOn_iff.mp (hR l r hlJ hrJ) δ hδ
    filter_upwards [hS l r hlJ hrJ,hFL,hRL] with n hn hfn hrn z hz
    let x:=euclideanX z
    let y:=euclideanY z
    have hx:x∈X:=⟨z,hz,rfl⟩
    have hxI:x∈Icc l r:=⟨csInf_le hX.bddBelow hx,le_csSup hX.bddAbove hx⟩
    have hA:=hfn x hxI
    have hB:=hrn x hxI
    rw [Real.dist_eq,abs_lt] at hA hB
    have h1:=hLmin hz
    have h2:=hRmin hz
    have hF0:δ<L z₁:=by have H:=min_le_left (L z₁) (R z₂);dsimp [δ];linarith
    have hR0':δ<R z₂:=by have H:=min_le_right (L z₁) (R z₂);dsimp [δ];linarith
    rw [←planeCart_reconstruct z,localized_region_mem (K n) (hβ n)]
    refine ⟨hn x hxI,?_,?_⟩
    · dsimp [L,x,y] at *;linarith [hA.1,h1,hF0]
    · dsimp [R,x,y] at *;linarith [hB.2,h2,hR0']
  · exact Eventually.of_forall fun n z hz=>False.elim (hN ⟨z,hz⟩)
#print axioms localized_strip_compact_inside
end RobinFull
