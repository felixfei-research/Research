import GibbsWidth
open scoped BigOperators
open Filter Set MeasureTheory
namespace GibbsFit.Binary
variable {k : ℕ}
local notation "A" => Block k → ℝ

theorem blockInteraction_density (f : A) (x : Configuration) :
    (blockInteraction f).density x = f (cut (k+1) x) := by
  classical
  unfold AbsInteraction.density
  rw [tsum_eq_single 0]
  · rfl
  · intro j hj
    have ht : (blockInteraction f).term j = blockOrbit (fun _ : Block k => 0) := by
      unfold blockInteraction
      dsimp only
      rw [if_neg hj]
    rw [ht]
    rfl

theorem blockInteraction_normB_zero : (blockInteraction (fun _ : Block k => 0)).normB = 0 := by
  rw [blockInteraction_norm]
  have hh : (blockOrbit (fun _ : Block k => 0)).cap ≤ 0 := by simpa using blockOrbit_cap_le (fun _ : Block k => 0)
  rw [le_antisymm hh (OrbitTerm.cap_nonneg _),mul_zero]

theorem quotientNorm_le (f : A) (D : AbsInteraction) (h : PhysicallyEquivalent (blockInteraction f) D) :
    quotientNorm (blockInteraction f) ≤ D.normB := by
  unfold quotientNorm
  apply csInf_le
  · exact ⟨0,fun x ⟨e,he,hx⟩ => hx ▸ tsum_nonneg (fun j => (e.term j).normB_nonneg)⟩
  · exact ⟨D,h,rfl⟩

theorem zero_quotient_of_constant_flow_mean (f : A) (c : ℝ)
    (h : ∀ q, Flow (@src k) (@dst k) q → mean q f=c) :
    quotientNorm (blockInteraction f) ≤ 0 := by
  rw [← blockInteraction_normB_zero (k:=k)]
  apply quotientNorm_le
  refine ⟨c,?_⟩
  intro ν i hν
  simp only [blockInteraction_density,integral_zero,sub_zero]
  rw [← mean_eq_stationary_expectation]
  exact h _ (cylinderMass_is_flow ν hν)

theorem bond_cost_localBlock_formula (r : Fin (k+1)) (hr : 0 < r.val) (x : Configuration) :
    GibbsFlip.cost (localBlockEnergy (bond r)) x = GibbsFlip.cost (GibbsFlip.X r.val) x := by
  classical
  unfold GibbsFlip.cost localBlockEnergy
  rw [← Finset.sum_sub_distrib]
  let F (j : Fin (k+1)) : ℝ :=
    bond r (fun i => GibbsFlip.put x true ((i.val:ℤ)-(j.val:ℤ))) -
      bond r (fun i => GibbsFlip.put x false ((i.val:ℤ)-(j.val:ℤ)))
  have hr0 : r ≠ 0 := by intro he; simp [he] at hr
  let s : Finset (Fin (k+1)) := {r,0}
  have hF (j : Fin (k+1)) (hj : j ∉ s) : F j=0 := by
    have hn₁ : (0:ℤ)-(j.val:ℤ) ≠ 0 := by
      intro he
      apply hj
      have h₀ : j=0 := Fin.ext (by rw [Fin.val_zero]; omega)
      simp [s,h₀]
    have hn₂ : (r.val:ℤ)-(j.val:ℤ) ≠ 0 := by
      intro he
      apply hj
      have h₀ : j=r := Fin.ext (by omega)
      simp [s,h₀]
    unfold F
    unfold bond
    simp only [Fin.val_zero,Nat.cast_zero,GibbsFlip.put,if_neg hn₁,if_neg hn₂,sub_self]
  change ∑ j, F j = _
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hF j hj)]
  have hs : ∑ j ∈ s, F j = F r + F 0 := by simp [s,hr0]
  rw [hs]
  have hrZ : (r.val:ℤ)≠0 := by omega
  have hnrZ : -(r.val:ℤ)≠0 := by omega
  simp [F,bond,GibbsFlip.X,GibbsFlip.put,hrZ,hnrZ,hr0]
  ring
noncomputable def bondCoefficient (r : Fin (k+1)) (f : A) : ℝ :=
  -(GibbsFlip.cost (localBlockEnergy f) GibbsFlip.allPlus -
      GibbsFlip.cost (localBlockEnergy f) (GibbsFlip.punched r.val))/4
theorem bondCoefficient_bond (r : Fin (k+1)) (hr : 0 < r.val) :
    bondCoefficient r (bond r)=1 := by
  unfold bondCoefficient
  rw [bond_cost_localBlock_formula _ hr,bond_cost_localBlock_formula _ hr,
    GibbsFlip.bond_cost_detect _ (by omega)]
  norm_num
theorem bondCoefficient_short (r : Fin (k+1)) (R : ℕ) (hR : R<r.val)
    (f : A) (hf : ShortBlock R f) : bondCoefficient r f=0 := by
  unfold bondCoefficient
  rw [short_localBlock_flip_cost_local R f hf GibbsFlip.allPlus (GibbsFlip.punched r.val)]
  · ring
  · intro i h₁ h₂
    simp [GibbsFlip.allPlus,GibbsFlip.punched,show i≠(r.val:ℤ) by omega]
theorem bondCoefficient_null (r : Fin (k+1)) (f : A) (c : ℝ)
    (h : ∀ q, Flow (@src k) (@dst k) q → mean q f=c) : bondCoefficient r f=0 := by
  have hh := zero_quotient_of_constant_flow_mean f c h
  have h₁ := localBlock_cost_quotient f GibbsFlip.allPlus
  have h₂ := localBlock_cost_quotient f (GibbsFlip.punched r.val)
  have he₁ : GibbsFlip.cost (localBlockEnergy f) GibbsFlip.allPlus = 0 := by
    linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2]
  have he₂ : GibbsFlip.cost (localBlockEnergy f) (GibbsFlip.punched r.val) = 0 := by
    linarith [(abs_le.mp h₂).1,(abs_le.mp h₂).2]
  simp [bondCoefficient,he₁,he₂]

noncomputable def coefficientLM (r : Fin (k+1)) : A →ₗ[ℝ] ℝ where
  toFun := bondCoefficient r
  map_add' f g := by
    unfold bondCoefficient GibbsFlip.cost localBlockEnergy
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    ring
  map_smul' a f := by
    unfold bondCoefficient GibbsFlip.cost localBlockEnergy
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,RingHom.id_apply]
    ring
#print axioms bondCoefficient_null
end GibbsFit.Binary
