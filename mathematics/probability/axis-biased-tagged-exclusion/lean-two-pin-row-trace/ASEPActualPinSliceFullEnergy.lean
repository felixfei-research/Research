import ASEPActualPinSliceBondEnergy
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

theorem neighbor_symm (x y:Site) : neighbor x y ↔ neighbor y x := by
  unfold neighbor; rw [abs_sub_comm x.2 y.2,abs_sub_comm x.1 y.1]; tauto

theorem bondEnergy_symm (n:ℕ) (h:Finset Site→ℂ) (x y:Site) : bondEnergy n h x y=bondEnergy n h y x:=by
  unfold bondEnergy; apply tsum_congr; intro A; simp [bondGrad,swapSet_symm x y A]

def neighborAt (z:Site) : Fin 4→Site := fun i=> if i=0 then (z.1+1,z.2) else if i=1 then (z.1-1,z.2) else if i=2 then (z.1,z.2+1) else (z.1,z.2-1)

def neighborSites (z:Site) := Finset.univ.image (neighborAt z)

theorem neighbor_mem (z y:Site) (h:neighbor z y) : y∈neighborSites z:=by
  unfold neighborSites
  rcases h with h|h
  · rcases (abs_eq (by norm_num : (0:ℤ)≤1)).mp h.2 with hh|hh
    · refine Finset.mem_image.mpr ⟨3,Finset.mem_univ _,?_⟩
      simp [neighborAt,Prod.ext_iff]; omega
    · refine Finset.mem_image.mpr ⟨2,Finset.mem_univ _,?_⟩
      simp [neighborAt,Prod.ext_iff]; omega
  · rcases (abs_eq (by norm_num : (0:ℤ)≤1)).mp h.2 with hh|hh
    · refine Finset.mem_image.mpr ⟨1,Finset.mem_univ _,?_⟩
      simp [neighborAt,Prod.ext_iff]; omega
    · refine Finset.mem_image.mpr ⟨0,Finset.mem_univ _,?_⟩
      simp [neighborAt,Prod.ext_iff]; omega

def incidentEdges (z:Site) : Finset (Site×Site) :=
  ((neighborSites z).image (fun y=>(z,y))) ∪ ((neighborSites z).image (fun y=>(y,z)))

theorem incidentEdges_card (z:Site) : (incidentEdges z).card≤8:=by
  have h:(neighborSites z).card≤4:=(Finset.card_image_le).trans (by simp)
  have h₁ : ((neighborSites z).image (fun y=>(z,y))).card≤4 := Finset.card_image_le.trans h
  have h₂ : ((neighborSites z).image (fun y=>(y,z))).card≤4 := Finset.card_image_le.trans h
  unfold incidentEdges
  exact (Finset.card_union_le _ _).trans (by omega)

theorem incidentEdges_mem (z:Site) (a:Site×Site) (h:neighbor a.1 a.2) (hz:a.1=z∨a.2=z) : a∈incidentEdges z := by
  rcases a with ⟨x,y⟩; rcases hz with hx|hy
  · change x=z at hx; subst x; exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨y,neighbor_mem z y h,rfl⟩))
  · change y=z at hy; subst y; exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x,neighbor_mem z x ((neighbor_symm x z).mp h),rfl⟩))

def weightedBond (n:ℕ) (h:Finset Site→ℂ) (a:Site×Site) : ℝ≥0∞ := by
  classical
  exact if neighbor a.1 a.2 then bondEnergy n h a.1 a.2 else 0

theorem global_eq_bonds (n:ℕ) (h:Finset Site→ℂ) : complexExchangeEnergy n h=∑' a, weightedBond n h a := by
  classical
  unfold complexExchangeEnergy
  trans (∑' a:Site×Site, ∑' B:Finset Site, if neighbor a.1 a.2 ∧ B.card=n then ENNReal.ofReal (‖h B-h (swapSet a.1 a.2 B)‖^2) else 0)
  · exact ENNReal.tsum_prod (f:=fun (a:Site×Site) (B:Finset Site)=>if neighbor a.1 a.2 ∧ B.card=n then ENNReal.ofReal (‖h B-h (swapSet a.1 a.2 B)‖^2) else 0)
  apply tsum_congr;intro a
  unfold weightedBond bondEnergy
  by_cases hn:neighbor a.1 a.2
  · simp [hn,bondGrad]
  · simp [hn]

theorem incident_uniform_bound (n:ℕ) (h:Finset Site→ℂ) (z:Site)
    (hcard:∀ B,B.card≠n+1→h B=0) (hl2:Summable (fun B=>‖h B‖^2)) (a:Site×Site)
    (ha:neighbor a.1 a.2) (hz:a.1=z∨a.2=z) :
    weightedBond n (pinSlice z h) a≤24*(n:ℝ≥0∞)*complexExchangeEnergy (n+1) h := by
  unfold weightedBond
  rw [if_pos ha]
  rcases a with ⟨x,y⟩;rcases hz with hx|hy
  · change x=z at hx; subst x
    have hh: z≠y:=neighbor_ne z y ha
    apply (incident_energy n h z y hh).trans
    have hp:=actualComplexTwoPinL2 (n+1) h hcard hl2 z y hh
    simp only [Nat.add_sub_cancel] at hp
    calc
      _ ≤ 2*(12*(n:ℝ≥0∞)*complexExchangeEnergy (n+1) h):=mul_le_mul_left' hp 2
      _ = _ := by ring
  · change y=z at hy; subst y
    rw [bondEnergy_symm]
    have hh:z≠x:=neighbor_ne z x ((neighbor_symm x z).mp ha)
    apply (incident_energy n h z x hh).trans
    have hp:=actualComplexTwoPinL2 (n+1) h hcard hl2 z x hh
    simp only [Nat.add_sub_cancel] at hp
    calc
      _ ≤ 2*(12*(n:ℝ≥0∞)*complexExchangeEnergy (n+1) h):=mul_le_mul_left' hp 2
      _ = _ := by ring

/-- Actual reference-energy bound for the fixed-pin annihilation slice in the manuscript. -/
theorem actualPinSliceEnergy (n:ℕ) (h:Finset Site→ℂ) (z:Site)
    (hcard:∀ B,B.card≠n+1→h B=0) (hl2:Summable (fun B=>‖h B‖^2)) :
    complexExchangeEnergy n (pinSlice z h)≤(1+192*(n:ℝ≥0∞))*complexExchangeEnergy (n+1) h := by
  classical
  let E:=complexExchangeEnergy (n+1) h
  rw [global_eq_bonds]
  have hpt : ∀ a,weightedBond n (pinSlice z h) a≤weightedBond (n+1) h a + if a∈incidentEdges z then 24*(n:ℝ≥0∞)*E else 0 := by
    intro a
    by_cases ha:neighbor a.1 a.2
    · by_cases hz:a.1=z∨a.2=z
      · rw [if_pos (incidentEdges_mem z a ha hz)]
        exact (incident_uniform_bound n h z hcard hl2 a ha hz).trans (le_add_self)
      · have hh: z≠a.1 ∧ z≠a.2 := by tauto
        apply le_trans _ (le_self_add)
        simp [weightedBond,ha,nonincident_energy n h a.1 a.2 z hh.1 hh.2]
    · simp [weightedBond,ha]
  apply (ENNReal.tsum_le_tsum hpt).trans
  rw [ENNReal.tsum_add,←global_eq_bonds]
  rw [tsum_eq_sum (s:=incidentEdges z) (fun a ha=>by simp [ha])]
  have he : (∑ b∈incidentEdges z, if b∈incidentEdges z then 24*(n:ℝ≥0∞)*E else 0)=((incidentEdges z).card:ℝ≥0∞)*(24*(n:ℝ≥0∞)*E):=by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_congr rfl;intro b hb; simp [hb]
  rw [he]
  have hcard' : ((incidentEdges z).card:ℝ≥0∞)≤8 := by exact_mod_cast incidentEdges_card z
  calc
    _ ≤ E+8*(24*(n:ℝ≥0∞)*E) := add_le_add_left (mul_le_mul_right' hcard' _) _
    _ = _ := by ring

#print axioms incidentEdges_card
#print axioms global_eq_bonds
#print axioms actualPinSliceEnergy
end
end ASEPTwoPin
