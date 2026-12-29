import ASEPActualDegreeOneCompletedSkewStrip
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem actualDegreeOneCompletedNorthSkewDefect (u w:JointOrbitSeq) (R:Finset Site)
    (hR:∀a∉R,u (actualPalmSiteIndex a)=0∧w (actualPalmSiteIndex a)=0)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤)
    (hW:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)≠⊤):
    let E:=actualDegreeOneSkewEdge (fun x=>u (actualPalmSiteIndex x)) (fun x=>w (actualPalmSiteIndex x))
    ‖(∑'a:Site,E a (actualPalmSiteEquiv .verticalForward a))-(∑'a:Site,E a (a+(0,1)))‖^2≤
      1032*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)).toReal:=by
  intro E
  let f:=fun x=>u (actualPalmSiteIndex x)
  let g:=fun x=>w (actualPalmSiteIndex x)
  let U:=(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal
  let W:=(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)).toReal
  have hz:∀a∉R,∀b,E a b=0:=by
    intro a ha b
    unfold E actualDegreeOneSkewEdge
    dsimp only
    rw [(hR a ha).1,(hR a ha).2,star_zero,zero_mul,mul_zero,sub_self]
  have hE:=actualDegreeOneSkewEdgeReverse f g
  obtain ⟨N,hN⟩:=actualDegreeOneCompletedNorthStripFinite E hE R hz
  rw [hN,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  let A:=∑j∈Finset.range N,actualDegreeOneStripLowerCycle E j
  let B:=∑j∈Finset.range N,actualDegreeOneStripUpperCycle E j
  let C:=∑j∈Finset.range N,actualDegreeOneStripPlaquette E j
  let D:=actualDegreeOneStripEndpoint E
  change ‖A+B-C-D‖^2≤1032*U*W
  have hA:‖A‖^2≤50*U*W:=by
    unfold A actualDegreeOneStripLowerCycle
    change ‖∑j∈Finset.range N,(actualDegreeOneSkewEdge f g (actualDegreeOneStripL (j+1)) (actualDegreeOneStripM j)+actualDegreeOneSkewEdge f g (actualDegreeOneStripM j) (actualDegreeOneStripM (j+1))+actualDegreeOneSkewEdge f g (actualDegreeOneStripM (j+1)) (actualDegreeOneStripL (j+1)))‖^2≤_
    simp_rw [actualDegreeOneSkewTriangle]
    exact actualSkewTriangleStripEnergy (Finset.range N) u w (fun i=>actualDegreeOneStripL (i+1)) (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripM (i+1)) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) hU hW
  have hB:‖B‖^2≤50*U*W:=by
    unfold B actualDegreeOneStripUpperCycle
    change ‖∑j∈Finset.range N,(actualDegreeOneSkewEdge f g (actualDegreeOneStripM j) (actualDegreeOneStripH (j+1))+actualDegreeOneSkewEdge f g (actualDegreeOneStripH (j+1)) (actualDegreeOneStripH j)+actualDegreeOneSkewEdge f g (actualDegreeOneStripH j) (actualDegreeOneStripM j))‖^2≤_
    simp_rw [actualDegreeOneSkewTriangle]
    exact actualSkewTriangleStripEnergy (Finset.range N) u w (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripH (i+1)) (fun i=>actualDegreeOneStripH i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) hU hW
  have hC:‖C‖^2≤108*U*W:=by
    unfold C actualDegreeOneStripPlaquette
    change ‖∑j∈Finset.range N,(actualDegreeOneSkewEdge f g (actualDegreeOneStripM j) (actualDegreeOneStripM (j+1))+actualDegreeOneSkewEdge f g (actualDegreeOneStripM (j+1)) (actualDegreeOneStripH (j+1))+actualDegreeOneSkewEdge f g (actualDegreeOneStripH (j+1)) (actualDegreeOneStripH j)+actualDegreeOneSkewEdge f g (actualDegreeOneStripH j) (actualDegreeOneStripM j))‖^2≤_
    simp_rw [actualDegreeOneSkewPlaquette]
    exact actualSkewPlaquetteStripEnergy (Finset.range N) u w (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripM (i+1)) (fun i=>actualDegreeOneStripH (i+1)) (fun i=>actualDegreeOneStripH i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hU hW
  have hD:‖D‖^2≤50*U*W:=by
    unfold D actualDegreeOneStripEndpoint
    change ‖actualDegreeOneSkewEdge f g (actualDegreeOneStripL 0) (actualDegreeOneStripM 0)+
      actualDegreeOneSkewEdge f g (actualDegreeOneStripM 0) (actualDegreeOneStripH 0)+
      actualDegreeOneSkewEdge f g (actualDegreeOneStripH 0) (actualDegreeOneStripL 0)‖^2≤_
    rw [show actualDegreeOneSkewEdge f g (actualDegreeOneStripL 0) (actualDegreeOneStripM 0)+
      actualDegreeOneSkewEdge f g (actualDegreeOneStripM 0) (actualDegreeOneStripH 0)+
      actualDegreeOneSkewEdge f g (actualDegreeOneStripH 0) (actualDegreeOneStripL 0)=
      -(actualDegreeOneSkewEdge f g (actualDegreeOneStripL 0) (actualDegreeOneStripH 0)+
      actualDegreeOneSkewEdge f g (actualDegreeOneStripH 0) (actualDegreeOneStripM 0)+
      actualDegreeOneSkewEdge f g (actualDegreeOneStripM 0) (actualDegreeOneStripL 0)) by
        rw [hE (actualDegreeOneStripL 0) (actualDegreeOneStripH 0),hE (actualDegreeOneStripM 0) (actualDegreeOneStripH 0),hE (actualDegreeOneStripL 0) (actualDegreeOneStripM 0)];ring,norm_neg,actualDegreeOneSkewTriangle]
    have hi (a:Site):Set.InjOn (fun _:ℕ=>a) ({0}:Finset ℕ):=by intro i hi j hj h;simp at hi hj;exact hi.trans hj.symm
    have h:=actualSkewTriangleStripEnergy ({0}:Finset ℕ) u w (fun _=>actualDegreeOneStripL 0) (fun _=>actualDegreeOneStripH 0) (fun _=>actualDegreeOneStripM 0)
      (hi _) (hi _) (by intros;norm_num [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH]) (by intros;norm_num [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH]) (by intros;norm_num [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH])
      (by intros;norm_num [neighbor,actualDegreeOneStripL,actualDegreeOneStripM]) (by intros;norm_num [neighbor,actualDegreeOneStripM,actualDegreeOneStripH]) hU hW
    simpa using h
  have ht:‖A+B-C-D‖≤‖A‖+‖B‖+‖C‖+‖D‖:=
    (norm_sub_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)) _)
  have ht2:‖A+B-C-D‖^2≤(‖A‖+‖B‖+‖C‖+‖D‖)^2:=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ht
  nlinarith [sq_nonneg (‖A‖-‖B‖),sq_nonneg (‖A‖-‖C‖),sq_nonneg (‖A‖-‖D‖),sq_nonneg (‖B‖-‖C‖),sq_nonneg (‖B‖-‖D‖),sq_nonneg (‖C‖-‖D‖)]

#print axioms actualDegreeOneCompletedNorthSkewDefect
end
end ASEPTwoPin
