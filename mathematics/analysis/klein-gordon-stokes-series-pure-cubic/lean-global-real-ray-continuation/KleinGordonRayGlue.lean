import KleinGordonRayParity

open scoped ENNReal NNReal
open MeasureTheory Set
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩

noncomputable def extendRay (g : ℝ→Wiener) (a b : ℝ) (hab : a≤b) (v : RayFunctions a b) : ℝ→Wiener :=
  g+(Ioc a b).indicator (fun s=>v (clampInterval a b hab s))

theorem extendRay_old (g : ℝ→Wiener) (a b : ℝ) (hab : a≤b) (v : RayFunctions a b) :
    AgreeThrough (extendRay g a b hab v) g a := by
  intro s hs
  change g s+(Ioc a b).indicator (fun s=>v (clampInterval a b hab s)) s=g s
  rw [indicator_of_notMem (show s∉Ioc a b from fun h=>not_lt_of_ge hs h.1),add_zero]

theorem extendRay_step (g : ℝ→Wiener) (a b : ℝ) (hab : a≤b) (v : RayFunctions a b)
    (hz : ∀ t>a,g t=0) (he : v ⟨a,le_rfl,hab⟩=g a) :
    ∀ t : Icc a b,extendRay g a b hab v t=v t := by
  intro t
  by_cases ht : (t:ℝ)=a
  · have hsub : t=(⟨a,le_rfl,hab⟩ : Icc a b) := Subtype.ext ht
    rw [hsub,extendRay_old g a b hab v a le_rfl,he]
  · have ht' : a<(t:ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    change g t+(Ioc a b).indicator (fun s=>v (clampInterval a b hab s)) t=v t
    rw [hz t ht',indicator_of_mem (show (t:ℝ)∈Ioc a b from ⟨ht',t.2.2⟩),zero_add]
    congr 1
    exact clampInterval_of_mem a b hab t t.2

theorem extendRay_causal (g : ℝ→Wiener) (a b : ℝ) (hab : a≤b) (ha : 0≤a)
    (v : RayFunctions a b) (hg : Causal g) : Causal (extendRay g a b hab v) := by
  intro t ht
  rw [extendRay_old g a b hab v t (ht.le.trans ha),hg t ht]

theorem extendRay_zero_after (g : ℝ→Wiener) (a b : ℝ) (hab : a≤b) (v : RayFunctions a b)
    (hz : ∀ t>a,g t=0) : ∀ t>b,extendRay g a b hab v t=0 := by
  intro t ht
  change g t+(Ioc a b).indicator (fun s=>v (clampInterval a b hab s)) t=0
  rw [hz t (hab.trans_lt ht),indicator_of_notMem (show t∉Ioc a b from fun h=>not_le_of_gt ht h.2),add_zero]

theorem extendRay_boundedIntegrable (g : ℝ→Wiener) (a b : ℝ) (hab : a≤b) (v : RayFunctions a b)
    (hg : BoundedIntegrable g) : BoundedIntegrable (extendRay g a b hab v) := by
  have hv : Continuous (fun s=>v (clampInterval a b hab s)) := v.continuous.comp (clampInterval_continuous a b hab)
  have hnew : BoundedIntegrable ((Ioc a b).indicator (fun s=>v (clampInterval a b hab s))) := by
    refine ⟨(integrable_indicator_iff measurableSet_Ioc).2
      (hv.integrableOn_Icc.mono_set Ioc_subset_Icc_self),‖v‖,norm_nonneg _,?_⟩
    intro t
    by_cases ht : t∈Ioc a b
    · rw [indicator_of_mem ht]
      exact v.norm_coe_le_norm _
    · rw [indicator_of_notMem ht,norm_zero]
      exact norm_nonneg _
  exact boundedIntegrable_add hg hnew

theorem extendRay_continuous (g : ℝ→Wiener) (a b : ℝ) (hab : a≤b) (v : RayFunctions a b)
    (hg : ContinuousOn g (Icc 0 a)) (hz : ∀ t>a,g t=0) (he : v ⟨a,le_rfl,hab⟩=g a) :
    ContinuousOn (extendRay g a b hab v) (Icc 0 b) := by
  have hleft : ContinuousOn (extendRay g a b hab v) (Icc 0 a) :=
    hg.congr (fun s hs=>extendRay_old g a b hab v s hs.2)
  have hright : ContinuousOn (extendRay g a b hab v) (Icc a b) := by
    have hv : Continuous (fun s=>v (clampInterval a b hab s)) := v.continuous.comp (clampInterval_continuous a b hab)
    apply hv.continuousOn.congr
    intro s hs
    change extendRay g a b hab v s=v (clampInterval a b hab s)
    rw [clampInterval_of_mem a b hab s hs]
    exact extendRay_step g a b hab v hz he ⟨s,hs⟩
  have h := hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  apply h.mono
  intro s hs
  by_cases hsa : s≤a
  · exact Or.inl ⟨hs.1,hsa⟩
  · exact Or.inr ⟨le_of_not_ge hsa,hs.2⟩

theorem extendRay_odd (g : ℝ→Wiener) (a b : ℝ) (hab : a≤b) (v : RayFunctions a b)
    (hg : RayOdd g) (hv : ∀ t,WienerParity (v t) 1) : RayOdd (extendRay g a b hab v) := by
  intro t n hn
  change (g t+(Ioc a b).indicator (fun s=>v (clampInterval a b hab s)) t) n=0
  rw [lp.coeFn_add,Pi.add_apply,hg t n hn,zero_add]
  by_cases ht : t∈Ioc a b
  · rw [indicator_of_mem ht,hv _ n hn]
  · rw [indicator_of_notMem ht]
    rfl

/-- The actual zero extension of the joined field through the old endpoint
is exactly the original stored history, as a function, including endpoints. -/
theorem extendRay_history_eq (g : ℝ→Wiener) (a b : ℝ) (hab : a≤b) (v : RayFunctions a b)
    (hz : ∀ t>a,g t=0) : rayHistory (extendRay g a b hab v) a=g := by
  funext t
  by_cases ht : t≤a
  · rw [rayHistory,indicator_of_mem (show t∈Iic a from ht),extendRay_old g a b hab v t ht]
  · rw [rayHistory,indicator_of_notMem (show t∉Iic a from ht),hz t (lt_of_not_ge ht)]

end KGActual

#print axioms KGActual.extendRay_continuous
#print axioms KGActual.extendRay_history_eq
