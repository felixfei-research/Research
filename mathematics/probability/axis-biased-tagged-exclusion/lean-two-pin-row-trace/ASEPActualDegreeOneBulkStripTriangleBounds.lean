import ASEPActualDegreeOneBulkStripPathBounds
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option linter.unusedSimpArgs false

theorem actualDegreeOneStripLowerTriangleEnergy (I:Finset ℕ) (u:JointOrbitSeq) (g:Finset Site→ℂ)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤) (hG:complexExchangeEnergy 2 g≠⊤):
    ‖∑i∈I,actualDegreeOneBulkTriangleRaising (fun x=>u (actualPalmSiteIndex x)) g (actualDegreeOneStripL (i+1)) (actualDegreeOneStripM i) (actualDegreeOneStripM (i+1))‖^2≤
      90*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by
  let EU:=(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal
  let EG:=(complexExchangeEnergy 2 g).toReal
  have h1: (∑i∈I,‖u (actualPalmSiteIndex (actualDegreeOneStripL (i+1)))-u (actualPalmSiteIndex (actualDegreeOneStripM (i+1)))‖^2)≤EU:=actualStripSingletonGradientReal I u (fun i=>actualDegreeOneStripL (i+1)) (fun i=>actualDegreeOneStripM (i+1)) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) hU
  have h2: (∑i∈I,‖u (actualPalmSiteIndex (actualDegreeOneStripM (i+1)))-u (actualPalmSiteIndex (actualDegreeOneStripM i))‖^2)≤EU:=actualStripSingletonGradientReal I u (fun i=>actualDegreeOneStripM (i+1)) (fun i=>actualDegreeOneStripM i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) hU
  have h3: (∑i∈I,‖u (actualPalmSiteIndex (actualDegreeOneStripM i))-u (actualPalmSiteIndex (actualDegreeOneStripM (i+1)))‖^2)≤EU:=actualStripSingletonGradientReal I u (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripM (i+1)) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) hU
  have h4: (∑i∈I,‖g {actualDegreeOneStripL (i+1),actualDegreeOneStripM i}-g {actualDegreeOneStripL (i+1),actualDegreeOneStripM (i+1)}‖^2)≤EG:=actualStripPinnedGradientReal I g (fun i=>actualDegreeOneStripL (i+1)) (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripM (i+1)) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hG
  have h5: (∑i∈I,‖g {actualDegreeOneStripM (i+1),actualDegreeOneStripM i}-g {actualDegreeOneStripM (i+1),actualDegreeOneStripL i}‖^2)≤EG:=actualStripPinnedGradientReal I g (fun i=>actualDegreeOneStripM (i+1)) (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripL i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hG
  have h6: (∑i∈I,‖g {actualDegreeOneStripM (i+1),actualDegreeOneStripL i}-g {actualDegreeOneStripM (i+1),actualDegreeOneStripL (i+1)}‖^2)≤EG:=actualStripPinnedGradientReal I g (fun i=>actualDegreeOneStripM (i+1)) (fun i=>actualDegreeOneStripL i) (fun i=>actualDegreeOneStripL (i+1)) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hG
  have hp:=actualStripFiniteSquarePath I (fun i=>u (actualPalmSiteIndex (actualDegreeOneStripL (i+1)))) (fun i=>u (actualPalmSiteIndex (actualDegreeOneStripM (i+1)))) (fun i=>u (actualPalmSiteIndex (actualDegreeOneStripM i)))
  have hg:=actualStripFiniteSquarePath I (fun i=>g {actualDegreeOneStripM (i+1),actualDegreeOneStripM i}) (fun i=>g {actualDegreeOneStripM (i+1),actualDegreeOneStripL i}) (fun i=>g {actualDegreeOneStripM (i+1),actualDegreeOneStripL (i+1)})
  have h:=actualDegreeOneBulkTriangleFiniteCauchy I (fun x=>u (actualPalmSiteIndex x)) g (fun i=>actualDegreeOneStripL (i+1)) (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripM (i+1))
  simp only at h hp hg
  have hP: (∑i∈I,(‖u (actualPalmSiteIndex (actualDegreeOneStripM i))-u (actualPalmSiteIndex (actualDegreeOneStripL (i+1)))‖^2+‖u (actualPalmSiteIndex (actualDegreeOneStripM (i+1)))-u (actualPalmSiteIndex (actualDegreeOneStripM i))‖^2))≤5*EU:=by
    rw [Finset.sum_add_distrib]
    have hrev:(∑i∈I,‖(u (actualPalmSiteIndex (actualDegreeOneStripM i)))-(u (actualPalmSiteIndex (actualDegreeOneStripL (i+1))))‖^2)=(∑i∈I,‖(u (actualPalmSiteIndex (actualDegreeOneStripL (i+1))))-(u (actualPalmSiteIndex (actualDegreeOneStripM i)))‖^2):=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_sub_rev]
    rw [hrev]
    linarith
  have hG' : (∑i∈I,(‖g {actualDegreeOneStripL (i+1),actualDegreeOneStripM i}-g {actualDegreeOneStripL (i+1),actualDegreeOneStripM (i+1)}‖^2+‖g {actualDegreeOneStripM i,actualDegreeOneStripM (i+1)}-g {actualDegreeOneStripL (i+1),actualDegreeOneStripM (i+1)}‖^2))≤9*EG:=by
    rw [Finset.sum_add_distrib]
    have hh: (∑i∈I,‖g {actualDegreeOneStripM i,actualDegreeOneStripM (i+1)}-g {actualDegreeOneStripL (i+1),actualDegreeOneStripM (i+1)}‖^2)=(∑i∈I,‖g {actualDegreeOneStripM (i+1),actualDegreeOneStripM i}-g {actualDegreeOneStripM (i+1),actualDegreeOneStripL (i+1)}‖^2):=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [show ({actualDegreeOneStripM i,actualDegreeOneStripM (i+1)}:Finset Site)={actualDegreeOneStripM (i+1),actualDegreeOneStripM i} by ext x;simp [or_comm],show ({actualDegreeOneStripL (i+1),actualDegreeOneStripM (i+1)}:Finset Site)={actualDegreeOneStripM (i+1),actualDegreeOneStripL (i+1)} by ext x;simp [or_comm]]
    rw [hh]
    linarith [ENNReal.toReal_nonneg (a:=complexExchangeEnergy 2 g)]
  rw [mul_assoc] at h
  apply h.trans
  change _≤90*EU*EG
  calc
    _≤2*((5*EU)*(9*EG)):=mul_le_mul_of_nonneg_left (mul_le_mul hP hG' (Finset.sum_nonneg (fun _ _=>by positivity)) (by positivity)) (by norm_num)
    _=_:=by ring

#print axioms actualDegreeOneStripLowerTriangleEnergy
theorem actualDegreeOneStripUpperTriangleEnergy (I:Finset ℕ) (u:JointOrbitSeq) (g:Finset Site→ℂ)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤) (hG:complexExchangeEnergy 2 g≠⊤):
    ‖∑i∈I,actualDegreeOneBulkTriangleRaising (fun x=>u (actualPalmSiteIndex x)) g (actualDegreeOneStripM i) (actualDegreeOneStripH (i+1)) (actualDegreeOneStripH i)‖^2≤
      90*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by
  let EU:=(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal
  let EG:=(complexExchangeEnergy 2 g).toReal
  have h1: (∑i∈I,‖u (actualPalmSiteIndex (actualDegreeOneStripM i))-u (actualPalmSiteIndex (actualDegreeOneStripH i))‖^2)≤EU:=actualStripSingletonGradientReal I u (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripH i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) hU
  have h2: (∑i∈I,‖u (actualPalmSiteIndex (actualDegreeOneStripH i))-u (actualPalmSiteIndex (actualDegreeOneStripH (i+1)))‖^2)≤EU:=actualStripSingletonGradientReal I u (fun i=>actualDegreeOneStripH i) (fun i=>actualDegreeOneStripH (i+1)) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) hU
  have h3: (∑i∈I,‖u (actualPalmSiteIndex (actualDegreeOneStripH (i+1)))-u (actualPalmSiteIndex (actualDegreeOneStripH i))‖^2)≤EU:=actualStripSingletonGradientReal I u (fun i=>actualDegreeOneStripH (i+1)) (fun i=>actualDegreeOneStripH i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) hU
  have h4: (∑i∈I,‖g {actualDegreeOneStripM i,actualDegreeOneStripH (i+1)}-g {actualDegreeOneStripM i,actualDegreeOneStripH i}‖^2)≤EG:=actualStripPinnedGradientReal I g (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripH (i+1)) (fun i=>actualDegreeOneStripH i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hG
  have h5: (∑i∈I,‖g {actualDegreeOneStripH i,actualDegreeOneStripH (i+1)}-g {actualDegreeOneStripH i,actualDegreeOneStripM (i+1)}‖^2)≤EG:=actualStripPinnedGradientReal I g (fun i=>actualDegreeOneStripH i) (fun i=>actualDegreeOneStripH (i+1)) (fun i=>actualDegreeOneStripM (i+1)) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hG
  have h6: (∑i∈I,‖g {actualDegreeOneStripH i,actualDegreeOneStripM (i+1)}-g {actualDegreeOneStripH i,actualDegreeOneStripM i}‖^2)≤EG:=actualStripPinnedGradientReal I g (fun i=>actualDegreeOneStripH i) (fun i=>actualDegreeOneStripM (i+1)) (fun i=>actualDegreeOneStripM i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hG
  have hp:=actualStripFiniteSquarePath I (fun i=>u (actualPalmSiteIndex (actualDegreeOneStripM i))) (fun i=>u (actualPalmSiteIndex (actualDegreeOneStripH i))) (fun i=>u (actualPalmSiteIndex (actualDegreeOneStripH (i+1))))
  have hg:=actualStripFiniteSquarePath I (fun i=>g {actualDegreeOneStripH i,actualDegreeOneStripH (i+1)}) (fun i=>g {actualDegreeOneStripH i,actualDegreeOneStripM (i+1)}) (fun i=>g {actualDegreeOneStripH i,actualDegreeOneStripM i})
  have h:=actualDegreeOneBulkTriangleFiniteCauchy I (fun x=>u (actualPalmSiteIndex x)) g (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripH (i+1)) (fun i=>actualDegreeOneStripH i)
  simp only at h hp hg
  have hP: (∑i∈I,(‖u (actualPalmSiteIndex (actualDegreeOneStripH (i+1)))-u (actualPalmSiteIndex (actualDegreeOneStripM i))‖^2+‖u (actualPalmSiteIndex (actualDegreeOneStripH i))-u (actualPalmSiteIndex (actualDegreeOneStripH (i+1)))‖^2))≤5*EU:=by
    rw [Finset.sum_add_distrib]
    have hrev:(∑i∈I,‖(u (actualPalmSiteIndex (actualDegreeOneStripH (i+1))))-(u (actualPalmSiteIndex (actualDegreeOneStripM i)))‖^2)=(∑i∈I,‖(u (actualPalmSiteIndex (actualDegreeOneStripM i)))-(u (actualPalmSiteIndex (actualDegreeOneStripH (i+1))))‖^2):=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_sub_rev]
    rw [hrev]
    linarith
  have hG' : (∑i∈I,(‖g {actualDegreeOneStripM i,actualDegreeOneStripH (i+1)}-g {actualDegreeOneStripM i,actualDegreeOneStripH i}‖^2+‖g {actualDegreeOneStripH (i+1),actualDegreeOneStripH i}-g {actualDegreeOneStripM i,actualDegreeOneStripH i}‖^2))≤9*EG:=by
    rw [Finset.sum_add_distrib]
    have hh: (∑i∈I,‖g {actualDegreeOneStripH (i+1),actualDegreeOneStripH i}-g {actualDegreeOneStripM i,actualDegreeOneStripH i}‖^2)=(∑i∈I,‖g {actualDegreeOneStripH i,actualDegreeOneStripH (i+1)}-g {actualDegreeOneStripH i,actualDegreeOneStripM i}‖^2):=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [show ({actualDegreeOneStripH (i+1),actualDegreeOneStripH i}:Finset Site)={actualDegreeOneStripH i,actualDegreeOneStripH (i+1)} by ext x;simp [or_comm],show ({actualDegreeOneStripM i,actualDegreeOneStripH i}:Finset Site)={actualDegreeOneStripH i,actualDegreeOneStripM i} by ext x;simp [or_comm]]
    rw [hh]
    linarith [ENNReal.toReal_nonneg (a:=complexExchangeEnergy 2 g)]
  rw [mul_assoc] at h
  apply h.trans
  change _≤90*EU*EG
  calc
    _≤2*((5*EU)*(9*EG)):=mul_le_mul_of_nonneg_left (mul_le_mul hP hG' (Finset.sum_nonneg (fun _ _=>by positivity)) (by positivity)) (by norm_num)
    _=_:=by ring

#print axioms actualDegreeOneStripUpperTriangleEnergy
end
end ASEPTwoPin
