import MakCanonicalEq3
open MeasureTheory Filter Finset
open scoped Topology
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def finiteEnv (n : ℕ) (c : Ω→Sym2 (vertexAt n)→ℝ) (o : Ω→vertexAt n)
    (b : ℝ) (hb : 0≤b) (hX : ∀ ω e,0≤c ω e)
    (hc : ∀ e,Measurable (fun ω => c ω e))
    (ho : ∀ i,MeasurableSet {ω | o ω=i}) :
    CutEnv (Ω:=Ω) (V:=vertexAt n) (E:=Sym2 (vertexAt n)) where
  N ω := completeConductanceNetwork (c ω) b
  o := o
  lo R ω := completeLow (c ω) R
  inc R ω := completeInc (c ω) b R
  inc_exact R ω := complete_inc_mem (c ω) b R
  lowBound R ω e _ := Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hb (hX ω e)))
  mLo R e := (MeasurableSet.const _).inter (measurableSet_le (hc e) measurable_const)
  mH e i := MeasurableSet.const (e.out.1=i)
  mT e i := MeasurableSet.const (e.out.2=i)
  mO := ho
  mC e := Real.continuous_exp.measurable.comp (measurable_const.mul (hc e))

theorem pwCost_measurable (g : Ω→PWVertex→ℕ→ℝ)
    (hg : ∀ v k,Measurable (fun ω => g ω v k)) (e : PWEdge) :
    Measurable (fun ω => pwCost (g ω) e) :=
  Finset.measurable_sum _ fun k _ => hg _ k

noncomputable def pwitEnv (g : Ω→PWVertex→ℕ→ℝ) (b : ℝ)
    (arr : ∀ ω v,Tendsto (fun k => pwCost (g ω) (v,k)) atTop atTop)
    (hs : ∀ ω v,Summable (fun k => Real.exp (-b*pwCost (g ω) (v,k))))
    (hb : 0≤b) (hX : ∀ ω e,0≤pwCost (g ω) e)
    (hg : ∀ v k,Measurable (fun ω => g ω v k)) :
    CutEnv (Ω:=Ω) (V:=PWVertex) (E:=PWEdge) where
  N ω := pwNetwork (g ω) b (hs ω)
  o _ := []
  lo R ω f := pwCost (g ω) f≤R
  inc R ω := pwitInc (g ω) b R (hs ω) (arr ω)
  inc_exact R ω := pwit_inc_mem (g ω) b R (hs ω) (arr ω)
  lowBound R ω e _ := Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hb (hX ω e)))
  mLo R e := measurableSet_le (pwCost_measurable g hg e) measurable_const
  mH e i := MeasurableSet.const (pwHead e=i)
  mT e i := MeasurableSet.const (pwTail e=i)
  mO _ := MeasurableSet.const _
  mC e := Real.continuous_exp.measurable.comp (measurable_const.mul (pwCost_measurable g hg e))

end MakWindow
