import ASEPActualDegreeOneBulkPlaquetteCauchy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem actualDegreeOneStripPlaquetteEnergy (I:Finset ℕ) (u:JointOrbitSeq) (g:Finset Site→ℂ)
    (hU:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)≠⊤) (hG:complexExchangeEnergy 2 g≠⊤):
    ‖∑i∈I,actualDegreeOneBulkPlaquetteRaising (fun x=>u (actualPalmSiteIndex x)) g (actualDegreeOneStripM i) (actualDegreeOneStripM (i+1)) (actualDegreeOneStripH (i+1)) (actualDegreeOneStripH i)‖^2≤
      108*(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal*(complexExchangeEnergy 2 g).toReal:=by
  let EU:=(complexExchangeEnergy 1 (actualDegreeOneCloudCoeff u)).toReal
  let EG:=(complexExchangeEnergy 2 g).toReal
  have hp0: (∑i∈I,‖u (actualPalmSiteIndex (actualDegreeOneStripM (i+1)))-u (actualPalmSiteIndex (actualDegreeOneStripM i))‖^2)≤EU:=actualStripSingletonGradientReal I u (fun i=>actualDegreeOneStripM (i+1)) (fun i=>actualDegreeOneStripM i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) hU
  have hp1: (∑i∈I,‖u (actualPalmSiteIndex (actualDegreeOneStripH (i+1)))-u (actualPalmSiteIndex (actualDegreeOneStripM (i+1)))‖^2)≤EU:=actualStripSingletonGradientReal I u (fun i=>actualDegreeOneStripH (i+1)) (fun i=>actualDegreeOneStripM (i+1)) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) hU
  have hp2: (∑i∈I,‖u (actualPalmSiteIndex (actualDegreeOneStripH i))-u (actualPalmSiteIndex (actualDegreeOneStripH (i+1)))‖^2)≤EU:=actualStripSingletonGradientReal I u (fun i=>actualDegreeOneStripH i) (fun i=>actualDegreeOneStripH (i+1)) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) hU
  have hg0: (∑i∈I,‖g {actualDegreeOneStripM i,actualDegreeOneStripM (i+1)}-g {actualDegreeOneStripM i,actualDegreeOneStripH (i+1)}‖^2)≤EG:=actualStripPinnedGradientReal I g (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripM (i+1)) (fun i=>actualDegreeOneStripH (i+1)) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hG
  have hg1: (∑i∈I,‖g {actualDegreeOneStripM i,actualDegreeOneStripH (i+1)}-g {actualDegreeOneStripM i,actualDegreeOneStripH i}‖^2)≤EG:=actualStripPinnedGradientReal I g (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripH (i+1)) (fun i=>actualDegreeOneStripH i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hG
  have hg2: (∑i∈I,‖g {actualDegreeOneStripH (i+1),actualDegreeOneStripM (i+1)}-g {actualDegreeOneStripH (i+1),actualDegreeOneStripM i}‖^2)≤EG:=actualStripPinnedGradientReal I g (fun i=>actualDegreeOneStripH (i+1)) (fun i=>actualDegreeOneStripM (i+1)) (fun i=>actualDegreeOneStripM i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hG
  have hg3: (∑i∈I,‖g {actualDegreeOneStripH i,actualDegreeOneStripH (i+1)}-g {actualDegreeOneStripH i,actualDegreeOneStripM (i+1)}‖^2)≤EG:=actualStripPinnedGradientReal I g (fun i=>actualDegreeOneStripH i) (fun i=>actualDegreeOneStripH (i+1)) (fun i=>actualDegreeOneStripM (i+1)) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hG
  have hg4: (∑i∈I,‖g {actualDegreeOneStripH i,actualDegreeOneStripM (i+1)}-g {actualDegreeOneStripH i,actualDegreeOneStripM i}‖^2)≤EG:=actualStripPinnedGradientReal I g (fun i=>actualDegreeOneStripH i) (fun i=>actualDegreeOneStripM (i+1)) (fun i=>actualDegreeOneStripM i) (by intro i hi j hj hh; have h:=congrArg Prod.fst hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at h; omega) (by intro i hi; simp [neighbor,actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH,abs_of_nonneg,abs_of_nonpos] <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) (by intro i hi hh; simp [actualDegreeOneStripL,actualDegreeOneStripM,actualDegreeOneStripH] at hh <;> omega) hG
  have ht0:=(actualStripFiniteSquarePath I (fun i=>g {actualDegreeOneStripM i,actualDegreeOneStripM (i+1)}) (fun i=>g {actualDegreeOneStripM i,actualDegreeOneStripH (i+1)}) (fun i=>g {actualDegreeOneStripM i,actualDegreeOneStripH i}))
  have ht1:=(actualStripFiniteSquarePath I (fun i=>g {actualDegreeOneStripM (i+1),actualDegreeOneStripH (i+1)}) (fun i=>g {actualDegreeOneStripM i,actualDegreeOneStripH (i+1)}) (fun i=>g {actualDegreeOneStripM i,actualDegreeOneStripH i}))
  have hswap10 (i:ℕ):({actualDegreeOneStripM (i+1),actualDegreeOneStripH (i+1)}:Finset Site)={actualDegreeOneStripH (i+1),actualDegreeOneStripM (i+1)}:=by ext t;simp [or_comm]
  have hswap11 (i:ℕ):({actualDegreeOneStripM i,actualDegreeOneStripH (i+1)}:Finset Site)={actualDegreeOneStripH (i+1),actualDegreeOneStripM i}:=by ext t;simp [or_comm]
  simp_rw [←hswap10,←hswap11] at hg2
  have ht2:=(actualStripFiniteSquarePath I (fun i=>g {actualDegreeOneStripH (i+1),actualDegreeOneStripH i}) (fun i=>g {actualDegreeOneStripM (i+1),actualDegreeOneStripH i}) (fun i=>g {actualDegreeOneStripM i,actualDegreeOneStripH i}))
  have hswap20 (i:ℕ):({actualDegreeOneStripH (i+1),actualDegreeOneStripH i}:Finset Site)={actualDegreeOneStripH i,actualDegreeOneStripH (i+1)}:=by ext t;simp [or_comm]
  have hswap21 (i:ℕ):({actualDegreeOneStripM (i+1),actualDegreeOneStripH i}:Finset Site)={actualDegreeOneStripH i,actualDegreeOneStripM (i+1)}:=by ext t;simp [or_comm]
  have hswap22 (i:ℕ):({actualDegreeOneStripM i,actualDegreeOneStripH i}:Finset Site)={actualDegreeOneStripH i,actualDegreeOneStripM i}:=by ext t;simp [or_comm]
  simp_rw [←hswap20,←hswap21] at hg3
  simp_rw [←hswap21,←hswap22] at hg4
  have h:=actualDegreeOneBulkPlaquetteFiniteCauchy I (fun x=>u (actualPalmSiteIndex x)) g (fun i=>actualDegreeOneStripM i) (fun i=>actualDegreeOneStripM (i+1)) (fun i=>actualDegreeOneStripH (i+1)) (fun i=>actualDegreeOneStripH i)
  simp only at h
  have hP: (∑i∈I,(‖u (actualPalmSiteIndex (actualDegreeOneStripM (i+1)))-u (actualPalmSiteIndex (actualDegreeOneStripM i))‖^2+‖u (actualPalmSiteIndex (actualDegreeOneStripH (i+1)))-u (actualPalmSiteIndex (actualDegreeOneStripM (i+1)))‖^2+‖u (actualPalmSiteIndex (actualDegreeOneStripH i))-u (actualPalmSiteIndex (actualDegreeOneStripH (i+1)))‖^2))≤3*EU:=by
    simp only [Finset.sum_add_distrib]
    linarith
  have hG' : (∑i∈I,(‖g {actualDegreeOneStripM i,actualDegreeOneStripM (i+1)}-g {actualDegreeOneStripM i,actualDegreeOneStripH i}‖^2+‖g {actualDegreeOneStripM (i+1),actualDegreeOneStripH (i+1)}-g {actualDegreeOneStripM i,actualDegreeOneStripH i}‖^2+‖g {actualDegreeOneStripH (i+1),actualDegreeOneStripH i}-g {actualDegreeOneStripM i,actualDegreeOneStripH i}‖^2))≤12*EG:=by
    simp only [Finset.sum_add_distrib]
    linarith
  rw [mul_assoc] at h
  apply h.trans
  change _≤108*EU*EG
  calc
    _≤3*((3*EU)*(12*EG)):=mul_le_mul_of_nonneg_left (mul_le_mul hP hG' (Finset.sum_nonneg (fun _ _=>by positivity)) (by positivity)) (by norm_num)
    _=_:=by ring

#print axioms actualDegreeOneStripPlaquetteEnergy
end
end ASEPTwoPin
