import EndoInfiniteArc
import EndoJordanSplice
import Mathlib.Topology.Algebra.Order.Field
noncomputable section
namespace EndoJordan
open Set Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X]

def rayTime (t : ℝ) := 1/(1-t)-1
def attachTip (r : ℝ → X) (p:X) (t:ℝ) := if t=1 then p else r (rayTime t)

theorem rayTime_nonneg {t : ℝ} (h0 : 0≤t) (h1 : t<1) : 0≤rayTime t := by
  unfold rayTime
  rw [sub_nonneg,le_div_iff₀ (sub_pos.mpr h1)]
  linarith

theorem rayTime_strictMono : StrictMonoOn rayTime (Iio 1) := by
  intro a ha b hb hab
  unfold rayTime
  apply sub_lt_sub_right
  rw [div_lt_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hb)]
  linarith

theorem rayTime_surj : SurjOn rayTime (Ico 0 1) (Ici 0) := by
  intro t ht
  have ht' : (0:ℝ)≤t := ht
  let s := 1-1/(t+1)
  have aux : 0<t+1 := by linarith
  refine ⟨s,⟨?_,?_⟩,?_⟩
  · dsimp [s]; rw [sub_nonneg,div_le_iff₀ aux]; linarith
  · dsimp [s]; linarith [one_div_pos.mpr aux]
  · unfold rayTime s
    have H : 1-(1-1/(t+1))=1/(t+1) := by ring
    rw [H,one_div_div]
    ring

theorem rayTime_tendsto : Tendsto rayTime (𝓝[<] 1) atTop := by
  have h : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (continuous_const.sub continuous_id : Continuous (fun t : ℝ => 1-t))
        |>.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<](1:ℝ) ≤ 𝓝 1)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t<1)
      exact sub_pos.mpr ht
  have H := tendsto_inv_nhdsGT_zero.comp h
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_atTop.1 H (b+1)] with t ht
  change b+1≤(1-t)⁻¹ at ht
  simpa only [rayTime,one_div,le_sub_iff_add_le] using ht

theorem attachTip_continuousOn {r : ℝ → X} {p : X}
    (hr : ContinuousOn r (Ici 0)) (ht : Tendsto r atTop (𝓝 p)) :
    ContinuousOn (attachTip r p) (Icc 0 1) := by
  intro t hm
  by_cases h₁ : t=1
  · subst t
    change Tendsto (attachTip r p) (𝓝[Icc 0 1] 1) (𝓝 (attachTip r p 1))
    rw [show attachTip r p 1=p by simp [attachTip]]
    have hleft := ht.comp rayTime_tendsto
    have h₀ : Tendsto (attachTip r p) (𝓝[<] 1) (𝓝 p) :=
      hleft.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht : t<1);
                       simp [attachTip,ht.ne])
    have hu : 𝓝[Icc (0:ℝ) 1] 1 ≤ 𝓝[<] 1 ⊔ pure 1 := by
      rw [← nhdsWithin_singleton,← nhdsWithin_union]
      exact nhdsWithin_mono _ (fun t ht => (lt_or_eq_of_le ht.2).elim Or.inl Or.inr)
    apply Tendsto.mono_left _ hu
    rw [tendsto_sup]
    exact ⟨h₀,by simpa only [attachTip,if_pos rfl] using tendsto_pure_nhds (attachTip r p) 1⟩
  · have hLt := lt_of_le_of_ne hm.2 h₁
    have hRt : ContinuousWithinAt rayTime (Icc 0 1) t := by
      apply ContinuousAt.continuousWithinAt
      unfold rayTime
      exact ((continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr (Ne.symm h₁))).sub continuousAt_const)
    have heV : ∀ᶠ z in 𝓝[Icc 0 1] t, z∈Icc 0 1 ∧ z < 1 := by
      have hmem : ∀ᶠ z in 𝓝[Icc 0 1] t, z∈Icc (0:ℝ) 1 := self_mem_nhdsWithin
      have hh : ∀ᶠ z in 𝓝[Icc 0 1] t, z<1 :=
        nhdsWithin_le_nhds ((isOpen_Iio : IsOpen (Iio (1:ℝ))).mem_nhds hLt)
      exact hmem.and hh
    have hR : Tendsto rayTime (𝓝[Icc 0 1] t) (𝓝[Ici 0] (rayTime t)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rayTime hRt
      exact heV.mono (fun z hz => rayTime_nonneg hz.1.1 hz.2)
    have hT : Tendsto r (𝓝[Ici 0] (rayTime t)) (𝓝 (r (rayTime t))) := hr _ (rayTime_nonneg hm.1 hLt)
    have hZ := hT.comp hR
    change Tendsto (attachTip r p) (𝓝[Icc 0 1] t) (𝓝 (attachTip r p t))
    rw [show attachTip r p t=r (rayTime t) by simp [attachTip,h₁]]
    exact hZ.congr' (heV.mono (fun z hz => by simp [attachTip,hz.2.ne]))

theorem attachTip_range {r : ℝ→X} {p : X} :
    attachTip r p '' Icc 0 1 = (r '' Ici 0) ∪ {p} := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases e : t=1
    · right; simp [attachTip,e]
    · left
      have lt : t<1 := lt_of_le_of_ne ht.2 e
      exact ⟨rayTime t,rayTime_nonneg ht.1 lt,by simp [attachTip,e]⟩
  · rintro (⟨t,ht,rfl⟩|hp)
    · obtain ⟨s,hs,eq⟩ := rayTime_surj ht
      exact ⟨s,⟨hs.1,hs.2.le⟩,by simp [attachTip,hs.2.ne,eq]⟩
    · obtain rfl : y=p := hp
      exact ⟨1,by norm_num,by simp [attachTip]⟩

theorem attachTip_inj {r : ℝ→X} {p : X}
    (hr : InjOn r (Ici 0)) (ht : p ∉ r '' Ici 0) :
    InjOn (attachTip r p) (Icc 0 1) := by
  intro a ha b hb e
  by_cases H₁ : a=1
  · subst a
    by_contra h
    have hb' := lt_of_le_of_ne hb.2 (Ne.symm h)
    exact ht ⟨_,rayTime_nonneg hb.1 hb',by simpa [attachTip,hb'.ne] using e.symm⟩
  · have ha' := lt_of_le_of_ne ha.2 H₁
    by_cases H₂ : b=1
    · subst b
      exact (ht ⟨_,rayTime_nonneg ha.1 ha',by simpa [attachTip,H₁] using e⟩).elim
    · have hb' := lt_of_le_of_ne hb.2 H₂
      apply rayTime_strictMono.injOn ha' hb'
      exact hr (rayTime_nonneg ha.1 ha') (rayTime_nonneg hb.1 hb')
        (by simpa [attachTip,H₁,H₂] using e)

#print axioms attachTip_continuousOn
#print axioms attachTip_inj
#print axioms rayTime_tendsto
end EndoJordan
