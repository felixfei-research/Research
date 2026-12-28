import ASEPActualMomentumShiftCommutation
open Finset BigOperators ENNReal MeasureTheory Set
namespace ASEPTwoPin
noncomputable section

def inverseShiftDerivative (g:Finset Site→ℂ) (B:Finset Site):ℂ:=g (tyInvCloud B)-g B

theorem tyInvCloud_verticalShift (B:Finset Site):
    tyInvCloud B=verticalShiftCloud (-1) B:=by
  ext p
  unfold tyInvCloud verticalShiftCloud
  constructor
  · intro hp;obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    exact Finset.mem_map.mpr ⟨q,hq,by simp [tyEquiv,tyInv,verticalShiftEquiv,verticalShiftSite,sub_eq_add_neg]⟩
  · intro hp;obtain ⟨q,hq,rfl⟩:=Finset.mem_map.mp hp
    exact Finset.mem_map.mpr ⟨q,hq,by simp [tyEquiv,tyInv,verticalShiftEquiv,verticalShiftSite,sub_eq_add_neg]⟩

theorem tyInvCloud_orbit (B:Finset Site) (k:ℤ):
    tyInvCloud (verticalShiftCloud k B)=verticalShiftCloud (k-1) B:=by
  rw [tyInvCloud_verticalShift,verticalShiftCloud_add,sub_eq_add_neg]

theorem actualInverseDerivativeL2 (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖inverseShiftDerivative g B‖^2:=by
  have hi:Function.Injective tyInvCloud:=tyCloudEquiv.symm.injective
  have hs:= (hg.comp_injective hi).mul_left 2
  have ht:=hg.mul_left 2
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) _ (hs.add ht)
  intro B
  unfold inverseShiftDerivative
  have hh:=norm_sub_le (g (tyInvCloud B)) (g B)
  have hh':‖g (tyInvCloud B)-g B‖^2≤(‖g (tyInvCloud B)‖+‖g B‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hh
  simp only [Function.comp_def]
  apply hh'.trans
  nlinarith [sq_nonneg (‖g (tyInvCloud B)‖-‖g B‖)]

theorem physicalOrbitDerivative (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2)
    (A:BottomDegreeCloud n):
    physicalOrbitSeq n (inverseShiftDerivative g) (actualInverseDerivativeL2 g hg) A=
      actualOrbitShift (physicalOrbitSeq n g hg A)-physicalOrbitSeq n g hg A:=by
  apply lp.ext;funext k
  rw [lp.coeFn_sub]
  change inverseShiftDerivative g (verticalShiftCloud k A.val.val)=actualOrbitShift (physicalOrbitSeq n g hg A) k-physicalOrbitSeq n g hg A k
  rw [actualOrbitShift_val]
  change g (tyInvCloud (verticalShiftCloud k A.val.val))-g (verticalShiftCloud k A.val.val)=g (verticalShiftCloud (k-1) A.val.val)-g (verticalShiftCloud k A.val.val)
  rw [tyInvCloud_orbit]

theorem actualCloudProjectionDerivative (n:ℕ) (hn:0<n) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (A:BottomDegreeCloud n) (k:ℤ):
    inverseShiftDerivative (actualCloudMomentumProjection n hn δ g hg) (verticalShiftCloud k A.val.val)=
      actualCloudMomentumProjection n hn δ (inverseShiftDerivative g) (actualInverseDerivativeL2 g hg) (verticalShiftCloud k A.val.val):=by
  change actualCloudMomentumProjection n hn δ g hg (tyInvCloud (verticalShiftCloud k A.val.val))-actualCloudMomentumProjection n hn δ g hg (verticalShiftCloud k A.val.val)=_
  rw [tyInvCloud_orbit,actualCloudProjection_orbit,actualCloudProjection_orbit,actualCloudProjection_orbit,physicalOrbitDerivative]
  rw [actualOrbitDerivativeCommute,lp.coeFn_sub]
  change _=actualOrbitShift (actualOrbitMomentumProjection δ (physicalOrbitSeq n g hg A)) k-_
  rw [actualOrbitShift_val]

theorem inverseDerivativeProjection_allDegree (n:ℕ) (hn:0<n) (δ:ℝ)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (B:Finset Site) (hc:B.card=n):
    inverseShiftDerivative (actualCloudMomentumProjection n hn δ g hg) B=
      actualCloudMomentumProjection n hn δ (inverseShiftDerivative g) (actualInverseDerivativeL2 g hg) B:=by
  let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hc];exact hn)⟩,hc⟩
  let q:=degreeCoords n C
  have he:verticalShiftCloud q.2 q.1.val.val=B:=congrArg (fun C:DegreeCloud n=>C.val.val) (degreeAssemble_coords n C)
  rw [←he]
  exact actualCloudProjectionDerivative n hn δ g hg q.1 q.2

#print axioms actualInverseDerivativeL2
#print axioms inverseDerivativeProjection_allDegree
end
end ASEPTwoPin
