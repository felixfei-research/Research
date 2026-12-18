import SylvesterGlue
import SylvesterFrontier

open Set
namespace SylvesterTriangle

def openLeft (a : ℝ) : Set P2 := {p | p.1 < a*p.2}
def openRight (a z : ℝ) : Set P2 := {p | 1+(a-1/z)*p.2 < p.1}
def openMiddle (a z : ℝ) : Set P2 :=
  {p | 0 < p.2 ∧ p.2 < z ∧ a*p.2 < p.1 ∧ p.1 < 1+(a-1/z)*p.2}

theorem openLeft_isOpen (a : ℝ) : IsOpen (openLeft a) :=
  isOpen_lt continuous_fst (continuous_const.mul continuous_snd)
theorem openRight_isOpen (a z : ℝ) : IsOpen (openRight a z) :=
  isOpen_lt (continuous_const.add (continuous_const.mul continuous_snd)) continuous_fst
theorem openMiddle_subset_interior (a z : ℝ) : openMiddle a z ⊆ interior (middle a z) := by
  apply interior_maximal
  · intro p hp
    exact ⟨⟨⟨hp.1.le,hp.2.1.le⟩, by
      change 0 ≤ p.1-a*p.2
      exact sub_nonneg.mpr hp.2.2.1.le⟩,by
      change p.1-(a-1/z)*p.2 ≤ 1
      have h := hp.2.2.2
      linarith⟩
  · exact (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        ((isOpen_lt (continuous_const.mul continuous_snd) continuous_fst).inter
          (isOpen_lt continuous_fst (continuous_const.add (continuous_const.mul continuous_snd)))))
theorem allHull_local_left (a z : ℝ) (hz : 0 < z) (U V : Set P2)
    (hU : U ⊆ cylinder z ∩ halfLow 0 a) (hV : V ⊆ cylinder z ∩ halfHigh 1 (a-1/z)) :
    let H := convexHull ℝ ((U ∪ V) ∪ {(0,0),(1,0),(a*z,z)})
    H ∩ openLeft a = leftHull a z U ∩ openLeft a := by
  dsimp only
  rw [sample_hull_ap_bp a z hz _ _ hU hV]
  have hR : rightHull a z V ⊆ cylinder z ∩ halfHigh 1 (a-1/z) := by
    apply convexHull_min _ ((cylinder_convex z).inter (halfHigh_convex _ _))
    rintro p (hp|hp)
    · exact hV hp
    · rcases (show p=(1,0) ∨ p=(a*z,z) by simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl|rfl
      · exact ⟨⟨le_rfl,hz.le⟩, by change (1:ℝ) ≤ 1-(a-1/z)*0; simp⟩
      · exact ⟨⟨hz.le,le_rfl⟩,by
          change 1 ≤ a*z-(a-1/z)*z
          have ze : (1/z)*z=1 := by field_simp
          nlinarith⟩
  ext p
  constructor
  · rintro ⟨(hp|hp)|hp, hs⟩
    · exact ⟨hp,hs⟩
    · exfalso
      have hh : 0 ≤ p.1-a*p.2 := hp.1.2
      change p.1 < a*p.2 at hs
      linarith
    · exfalso
      change p.1 < a*p.2 at hs
      have hh : 1 ≤ p.1-(a-1/z)*p.2 := (hR hp).2
      have hq := mul_le_mul_of_nonneg_left (hR hp).1.2 (show 0 ≤ 1/z by positivity)
      have ze : (1/z)*z=1 := by field_simp
      nlinarith
  · exact fun ⟨hp,hs⟩ => ⟨Or.inl (Or.inl hp),hs⟩

theorem allHull_local_right (a z : ℝ) (hz : 0 < z) (U V : Set P2)
    (hU : U ⊆ cylinder z ∩ halfLow 0 a) (hV : V ⊆ cylinder z ∩ halfHigh 1 (a-1/z)) :
    let H := convexHull ℝ ((U ∪ V) ∪ {(0,0),(1,0),(a*z,z)})
    H ∩ openRight a z = rightHull a z V ∩ openRight a z := by
  dsimp only
  rw [sample_hull_ap_bp a z hz _ _ hU hV]
  have hL : leftHull a z U ⊆ cylinder z ∩ halfLow 0 a := by
    apply convexHull_min _ ((cylinder_convex z).inter (halfLow_convex _ _))
    rintro p (hp|hp)
    · exact hU hp
    · rcases (show p=(0,0) ∨ p=(a*z,z) by simpa only [mem_insert_iff,mem_singleton_iff] using hp) with rfl|rfl
      · exact ⟨⟨le_rfl,hz.le⟩, by change (0:ℝ)-a*0 ≤ 0; simp⟩
      · exact ⟨⟨hz.le,le_rfl⟩, by change a*z-a*z ≤ 0; simp⟩
  ext p
  constructor
  · rintro ⟨(hp|hp)|hp, hs⟩
    · exfalso
      change 1+(a-1/z)*p.2 < p.1 at hs
      have hh : p.1-a*p.2 ≤ 0 := (hL hp).2
      have hq := mul_le_mul_of_nonneg_left (hL hp).1.2 (show 0 ≤ 1/z by positivity)
      have ze : (1/z)*z=1 := by field_simp
      nlinarith
    · exfalso
      change 1+(a-1/z)*p.2 < p.1 at hs
      have hh : p.1-(a-1/z)*p.2 ≤ 1 := hp.2
      linarith
    · exact ⟨hp,hs⟩
  · exact fun ⟨hp,hs⟩ => ⟨Or.inr hp,hs⟩

theorem locally_interiors_iff {A B U : Set P2} (hu : IsOpen U)
    (he : A ∩ U = B ∩ U) {p : P2} (hp : p ∈ U) :
    p ∈ interior A ↔ p ∈ interior B := by
  have := congrArg interior he
  rw [interior_inter,interior_inter,hu.interior_eq] at this
  exact ⟨fun h => ((this ▸ And.intro h hp) : p ∈ interior B ∩ U).1,
    fun h => ((this.symm ▸ And.intro h hp) : p ∈ interior A ∩ U).1⟩

theorem highest_split_pointwise (a z : ℝ) (hz : 0 < z) (U V : Set P2)
    (hU : U ⊆ cylinder z ∩ openLeft a) (hV : V ⊆ cylinder z ∩ openRight a z) :
    let H := convexHull ℝ ((U ∪ V) ∪ {(0,0),(1,0),(a*z,z)})
    ((U ∪ V) ⊆ frontier H) ↔
      U ⊆ frontier (leftHull a z U) ∧ V ⊆ frontier (rightHull a z V) := by
  intro H
  have hUl : U ⊆ cylinder z ∩ halfLow 0 a := fun p hp =>
    ⟨(hU hp).1, sub_nonpos.mpr (show p.1 < a*p.2 from (hU hp).2).le⟩
  have hVr : V ⊆ cylinder z ∩ halfHigh 1 (a-1/z) := by
    intro p hp
    refine ⟨(hV hp).1,?_⟩
    change 1 ≤ p.1-(a-1/z)*p.2
    have h : 1+(a-1/z)*p.2 < p.1 := (hV hp).2
    linarith
  have hL (p : P2) (hp : p ∈ U) : p ∈ frontier H ↔ p ∈ frontier (leftHull a z U) := by
    change (p ∈ closure H ∧ p ∉ interior H) ↔
      (p ∈ closure (leftHull a z U) ∧ p ∉ interior (leftHull a z U))
    have c₁ : p ∈ closure H := subset_closure (subset_convexHull ℝ _ (Or.inl (Or.inl hp)))
    have c₂ : p ∈ closure (leftHull a z U) :=
      subset_closure (subset_convexHull ℝ _ (Or.inl hp))
    have hi := locally_interiors_iff (openLeft_isOpen a) (allHull_local_left a z hz U V hUl hVr) (hU hp).2
    simp only [c₁,c₂,true_and]
    exact not_congr hi
  have hR (p : P2) (hp : p ∈ V) : p ∈ frontier H ↔ p ∈ frontier (rightHull a z V) := by
    change (p ∈ closure H ∧ p ∉ interior H) ↔
      (p ∈ closure (rightHull a z V) ∧ p ∉ interior (rightHull a z V))
    have c₁ : p ∈ closure H := subset_closure (subset_convexHull ℝ _ (Or.inl (Or.inr hp)))
    have c₂ : p ∈ closure (rightHull a z V) :=
      subset_closure (subset_convexHull ℝ _ (Or.inl hp))
    have hi := locally_interiors_iff (openRight_isOpen a z) (allHull_local_right a z hz U V hUl hVr) (hV hp).2
    simp only [c₁,c₂,true_and]
    exact not_congr hi
  exact ⟨fun h => ⟨fun p hp => (hL p hp).mp (h (Or.inl hp)), fun p hp => (hR p hp).mp (h (Or.inr hp))⟩,
    fun h p hp => hp.elim (fun h' => (hL p h').mpr (h.1 h')) (fun h' => (hR p h').mpr (h.2 h'))⟩
end SylvesterTriangle
