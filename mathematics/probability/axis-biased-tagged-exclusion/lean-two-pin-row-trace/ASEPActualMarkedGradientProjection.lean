import ASEPActualMomentumArbitraryShift
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section

def lineSeq (B:Finset Site) (h:B.Nonempty) (g:Finset Site→ℂ)
    (hg:Summable fun C=>‖g C‖^2) : OrbitSeq:=
  ⟨fun k=>g (verticalShiftCloud k B),memℓp_gen (by
      have hs:=hg.comp_injective (fun j k he=>actualVerticalOrbitFreeness B h j k he)
      simpa [Function.comp_def] using hs)⟩

theorem lineSeq_as_orbit (n:ℕ) (B:Finset Site) (hc:B.card=n) (hn:0<n)
    (g:Finset Site→ℂ) (hg:Summable fun C=>‖g C‖^2):
    let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
    let q:=degreeCoords n C
    lineSeq B C.val.property g hg=actualOrbitShiftN (-q.2) (physicalOrbitSeq n g hg q.1) :=by
  dsimp only
  let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
  let q:=degreeCoords n C
  change lineSeq B C.val.property g hg=actualOrbitShiftN (-q.2) (physicalOrbitSeq n g hg q.1)
  have he:verticalShiftCloud q.2 q.1.val.val=B:=congrArg (fun C:DegreeCloud n=>C.val.val) (degreeAssemble_coords n C)
  apply lp.ext;funext k
  rw [actualOrbitShiftN_val]
  change g (verticalShiftCloud k B)=g (verticalShiftCloud (k- -q.2) q.1.val.val)
  rw [←he,verticalShiftCloud_add]
  congr 2; omega

theorem actualCloudProjection_line (n:ℕ) (B:Finset Site) (hc:B.card=n) (hn:0<n) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun C=>‖g C‖^2) (k:ℤ):
    actualOrbitMomentumProjection δ (lineSeq B (Finset.card_pos.mp (by rw [hc];exact hn)) g hg) k =
      actualCloudMomentumProjection n hn δ g hg (verticalShiftCloud k B):=by
  rw [lineSeq_as_orbit n B hc hn g hg,actualOrbitProjectionShiftN,actualOrbitShiftN_val]
  let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
  let q:=degreeCoords n C
  change actualOrbitMomentumProjection δ (physicalOrbitSeq n g hg q.1) (k- -q.2)=_
  have he:verticalShiftCloud q.2 q.1.val.val=B:=congrArg (fun C:DegreeCloud n=>C.val.val) (degreeAssemble_coords n C)
  rw [←he,verticalShiftCloud_add,actualCloudProjection_orbit]
  have hk : k- -q.2=q.2+k:=by omega
  rw [hk]

theorem verticalShiftCloud_swap (k:ℤ) (x y:Site) (B:Finset Site):
    verticalShiftCloud k (swapSet x y B)=swapSet (verticalShiftSite k x) (verticalShiftSite k y) (verticalShiftCloud k B):=by
  classical
  unfold verticalShiftCloud swapSet
  rw [Finset.map_map,Finset.map_map]
  congr 1
  apply Function.Embedding.ext;intro p
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  change verticalShiftSite k (Equiv.swap x y p) = Equiv.swap (verticalShiftSite k x) (verticalShiftSite k y) (verticalShiftSite k p)
  have hi:Function.Injective (verticalShiftSite k):=(verticalShiftEquiv k).injective
  by_cases hx:p=x
  · subst p;simp
  · by_cases hy:p=y
    · subst p;simp
    · have hx':verticalShiftSite k p≠verticalShiftSite k x:=fun he=>hx (hi he)
      have hy':verticalShiftSite k p≠verticalShiftSite k y:=fun he=>hy (hi he)
      rw [Equiv.swap_apply_of_ne_of_ne hx hy,Equiv.swap_apply_of_ne_of_ne hx' hy']

def markedGradientSeq (n:ℕ) (B:Finset Site) (hc:B.card=n) (hn:0<n) (x y:Site)
    (g:Finset Site→ℂ) (hg:Summable fun C=>‖g C‖^2):OrbitSeq:=
  lineSeq B (Finset.card_pos.mp (by rw [hc];exact hn)) g hg-
    lineSeq (swapSet x y B) (Finset.card_pos.mp (by rw [swapSet_card,hc];exact hn)) g hg

theorem markedGradientSeq_val (n:ℕ) (B:Finset Site) (hc:B.card=n) (hn:0<n) (x y:Site)
    (g:Finset Site→ℂ) (hg:Summable fun C=>‖g C‖^2) (k:ℤ):
    markedGradientSeq n B hc hn x y g hg k=
      g (verticalShiftCloud k B)-g (swapSet (verticalShiftSite k x) (verticalShiftSite k y) (verticalShiftCloud k B)):=by
  unfold markedGradientSeq
  rw [lp.coeFn_sub]
  change _ - g (verticalShiftCloud k (swapSet x y B)) = _
  rw [verticalShiftCloud_swap]
  rfl

theorem actualProjectedMarkedGradient (n:ℕ) (B:Finset Site) (hc:B.card=n) (hn:0<n) (x y:Site) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun C=>‖g C‖^2) (k:ℤ):
    actualOrbitMomentumProjection δ (markedGradientSeq n B hc hn x y g hg) k=
      actualCloudMomentumProjection n hn δ g hg (verticalShiftCloud k B)-
      actualCloudMomentumProjection n hn δ g hg (swapSet (verticalShiftSite k x) (verticalShiftSite k y) (verticalShiftCloud k B)):=by
  unfold markedGradientSeq
  rw [actualOrbitProjectionSub,lp.coeFn_sub]
  change actualOrbitMomentumProjection δ (lineSeq B _ g hg) k-actualOrbitMomentumProjection δ (lineSeq (swapSet x y B) _ g hg) k=_
  rw [actualCloudProjection_line n B hc hn δ g hg k,
    actualCloudProjection_line n (swapSet x y B) ((swapSet_card x y B).trans hc) hn δ g hg k,verticalShiftCloud_swap]

#print axioms actualProjectedMarkedGradient
#print axioms verticalShiftCloud_swap
end
end ASEPTwoPin
