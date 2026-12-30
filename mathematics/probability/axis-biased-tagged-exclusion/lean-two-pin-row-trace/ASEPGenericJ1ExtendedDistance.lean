import ASEPGenericBrownianAllRealWeak
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
abbrev ASEPJ1TimeChange:=ASEPBrownianInterval≃o ASEPBrownianInterval
structure ASEPJ1Path where
  eval : ASEPVectorPathFunction
def asepJ1TimeCost (l:ASEPJ1TimeChange):ENNReal:=⨆t:ASEPBrownianInterval,ENNReal.ofReal |(l t:ℝ)-(t:ℝ)|
def asepJ1PathCost (x y:ASEPJ1Path)(l:ASEPJ1TimeChange):ENNReal:=⨆k:Fin 2,⨆t:ASEPBrownianInterval,ENNReal.ofReal |x.eval k t-y.eval k (l t)|
def asepJ1Cost (x y:ASEPJ1Path)(l:ASEPJ1TimeChange):ENNReal:=max (asepJ1TimeCost l) (asepJ1PathCost x y l)
def asepJ1RawDistance (x y:ASEPJ1Path):ENNReal:=⨅l:ASEPJ1TimeChange,asepJ1Cost x y l
set_option maxHeartbeats 10000000
theorem asepJ1CostControl (x y:ASEPJ1Path)(l:ASEPJ1TimeChange)(d:ℝ)(hd:0≤d)
    (ht:∀t:ASEPBrownianInterval,|(l t:ℝ)-(t:ℝ)|≤d)(hx:∀k t,|x.eval k t-y.eval k (l t)|≤d):
    asepJ1Cost x y l≤ENNReal.ofReal d:=by
  unfold asepJ1Cost asepJ1TimeCost asepJ1PathCost
  exact max_le (iSup_le fun t=>ENNReal.ofReal_le_ofReal (ht t)) (iSup_le fun k=>iSup_le fun t=>ENNReal.ofReal_le_ofReal (hx k t))
theorem asepJ1RawDistanceSelf (x:ASEPJ1Path):asepJ1RawDistance x x=0:=by
  apply le_antisymm _ bot_le
  exact (iInf_le _ (OrderIso.refl _)).trans (by simpa using asepJ1CostControl x x (OrderIso.refl _) 0 le_rfl (by simp) (by simp))
theorem asepJ1CostReverse (x y:ASEPJ1Path)(l:ASEPJ1TimeChange):asepJ1Cost y x l.symm=asepJ1Cost x y l:=by
  have ht:asepJ1TimeCost l.symm=asepJ1TimeCost l:=by
    unfold asepJ1TimeCost
    apply le_antisymm
    · apply iSup_le;intro t
      apply le_trans _ (le_iSup (fun u:ASEPBrownianInterval=>ENNReal.ofReal |(l u:ℝ)-(u:ℝ)|) (l.symm t))
      simp [abs_sub_comm]
    · apply iSup_le;intro t
      apply le_trans _ (le_iSup (fun u:ASEPBrownianInterval=>ENNReal.ofReal |(l.symm u:ℝ)-(u:ℝ)|) (l t))
      simp [abs_sub_comm]
  have hx:asepJ1PathCost y x l.symm=asepJ1PathCost x y l:=by
    unfold asepJ1PathCost
    apply le_antisymm
    · apply iSup_le;intro k
      apply iSup_le;intro t
      apply le_trans _ (le_iSup_of_le k (le_iSup (fun u:ASEPBrownianInterval=>ENNReal.ofReal |x.eval k u-y.eval k (l u)|) (l.symm t)))
      simp [abs_sub_comm]
    · apply iSup_le;intro k
      apply iSup_le;intro t
      apply le_trans _ (le_iSup_of_le k (le_iSup (fun u:ASEPBrownianInterval=>ENNReal.ofReal |y.eval k u-x.eval k (l.symm u)|) (l t)))
      simp [abs_sub_comm]
  simp [asepJ1Cost,ht,hx]
theorem asepJ1RawDistanceComm (x y:ASEPJ1Path):asepJ1RawDistance x y=asepJ1RawDistance y x:=by
  apply le_antisymm
  · apply le_iInf;intro l
    exact (iInf_le _ l.symm).trans_eq (asepJ1CostReverse y x l)
  · apply le_iInf;intro l
    exact (iInf_le _ l.symm).trans_eq (asepJ1CostReverse x y l)
theorem asepJ1CostCompose (x y z:ASEPJ1Path)(l m:ASEPJ1TimeChange):
    asepJ1Cost x z (l.trans m)≤asepJ1Cost x y l+asepJ1Cost y z m:=by
  have ht(l:ASEPJ1TimeChange)(t:ASEPBrownianInterval)(a b:ASEPJ1Path):
      ENNReal.ofReal |(l t:ℝ)-(t:ℝ)|≤asepJ1Cost a b l:=(le_iSup (fun t:ASEPBrownianInterval=>ENNReal.ofReal |(l t:ℝ)-(t:ℝ)|) t).trans (le_max_left _ _)
  have hx(l:ASEPJ1TimeChange)(k:Fin 2)(t:ASEPBrownianInterval)(a b:ASEPJ1Path):
      ENNReal.ofReal |a.eval k t-b.eval k (l t)|≤asepJ1Cost a b l:=(le_iSup_of_le k (le_iSup (fun t:ASEPBrownianInterval=>ENNReal.ofReal |a.eval k t-b.eval k (l t)|) t)).trans (le_max_right _ _)
  unfold asepJ1Cost asepJ1TimeCost asepJ1PathCost at ⊢
  apply max_le
  · apply iSup_le
    intro t
    change ENNReal.ofReal |(m (l t):ℝ)-(t:ℝ)|≤asepJ1Cost x y l+asepJ1Cost y z m
    calc
      _≤ENNReal.ofReal (|(l t:ℝ)-(t:ℝ)|+|(m (l t):ℝ)-(l t:ℝ)|):=ENNReal.ofReal_le_ofReal (by linarith [abs_sub_le (m (l t):ℝ) (l t:ℝ) (t:ℝ)])
      _=_:=ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _≤_:=add_le_add (ht l t x y) (ht m (l t) y z)
  · apply iSup_le;intro k
    apply iSup_le;intro t
    change ENNReal.ofReal |x.eval k t-z.eval k (m (l t))|≤asepJ1Cost x y l+asepJ1Cost y z m
    calc
      _≤ENNReal.ofReal (|x.eval k t-y.eval k (l t)|+|y.eval k (l t)-z.eval k (m (l t))|):=ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      _=_:=ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _≤_:=add_le_add (hx l k t x y) (hx m k (l t) y z)
theorem asepJ1RawDistanceTriangle (x y z:ASEPJ1Path):asepJ1RawDistance x z≤asepJ1RawDistance x y+asepJ1RawDistance y z:=by
  unfold asepJ1RawDistance
  rw [ENNReal.iInf_add]
  apply le_iInf;intro l
  rw [ENNReal.add_iInf]
  apply le_iInf;intro m
  exact (iInf_le _ (l.trans m)).trans (asepJ1CostCompose x y z l m)
#print axioms asepJ1CostControl
#print axioms asepJ1RawDistanceSelf
#print axioms asepJ1CostReverse
#print axioms asepJ1RawDistanceComm
#print axioms asepJ1CostCompose
#print axioms asepJ1RawDistanceTriangle
end
end ASEPTwoPin
