import KlingerPhysicalUnitFlow

noncomputable section
open Set Classical
open scoped BigOperators
namespace PushyBethe

def walkChildren (b : ℕ) (W : Set Address) (a : Address) : Finset Address :=
  (physicalChildren b a).filter (fun x=>x∈W)

theorem walkChildren_mem {b : ℕ} {W : Set Address} {a x : Address} :
    x∈walkChildren b W a ↔ x∈physicalChildren b a ∧ x∈W := Finset.mem_filter

theorem physicalChildren_eq (b : ℕ) (a : Address) :
    physicalChildren b a=childAddress (if a=[] then b+1 else b) a := rfl

def branchConductance (b : ℕ) (W : Set Address) : ℕ→Address→ℝ
  | 0,_ => 1
  | n+1,x => let g := ∑ y∈walkChildren b W x,branchConductance b W n y
             g/(1+g)

theorem branchConductance_bounds (b : ℕ) (W : Set Address) (n : ℕ) (x : Address) :
    branchConductance b W n x∈Icc 0 1 := by
  induction n generalizing x with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih =>
    let g := ∑ y∈walkChildren b W x,branchConductance b W n y
    have hg : 0≤g := Finset.sum_nonneg fun y _=>(ih y).1
    change g/(1+g)∈Icc 0 1
    exact ⟨div_nonneg hg (by linarith),(div_le_iff₀ (by linarith)).mpr (by linarith)⟩

def branchEnergy (b : ℕ) (W : Set Address) (J : Address→ℝ) : ℕ→Address→ℝ
  | 0,x => (J x)^2
  | n+1,x => (J x)^2+∑ y∈walkChildren b W x,branchEnergy b W J n y

theorem branchEnergy_nonneg (b : ℕ) (W : Set Address) (J : Address→ℝ) (n : ℕ) (x : Address) :
    0≤branchEnergy b W J n x := by
  induction n generalizing x with
  | zero => exact sq_nonneg _
  | succ n ih =>
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun y _=>ih y)

theorem flow_child_sum (b : ℕ) (W : Set Address) (J : Address→ℝ)
    (hdiv : ∀ a,physicalDivergence b J a=if a=[] then 1 else 0)
    (hs : ∀ a∉W,J a=0) (a : Address) :
    (∑ x∈walkChildren b W a,J x)=J a+(if a=[] then 1 else 0) := by
  have hh:=hdiv a
  unfold physicalDivergence at hh
  have he : (∑ x∈walkChildren b W a,J x)=∑ x∈physicalChildren b a,J x := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hn
    exact hs x (fun h=>hn (Finset.mem_filter.mpr ⟨hx,h⟩))
  rw [he]
  linarith

theorem walkChildren_nonroot {b : ℕ} {W : Set Address} {a x : Address}
    (hx : x∈walkChildren b W a) : x≠[] := by
  have hh:=childAddress_length (by simpa only [physicalChildren_eq] using (walkChildren_mem.mp hx).1)
  intro he; rw [he] at hh; simp at hh

theorem sum_sq_le_weighted {α : Type*} (S : Finset α) (a c e : α→ℝ)
    (hc : ∀ x∈S,0≤c x) (he : ∀ x∈S,0≤e x) (h : ∀ x∈S,(a x)^2≤c x*e x) :
    (∑ x∈S,a x)^2≤(∑ x∈S,c x)*(∑ x∈S,e x) := by
  have h1 : |∑ x∈S,a x|≤∑ x∈S,Real.sqrt (c x)*Real.sqrt (e x) := by
    calc
      _≤∑ x∈S,|a x| := Finset.abs_sum_le_sum_abs _ _
      _≤_ := by
        apply Finset.sum_le_sum
        intro x hx
        have heq : (Real.sqrt (c x)*Real.sqrt (e x))^2=c x*e x := by
          rw [mul_pow,Real.sq_sqrt (hc x hx),Real.sq_sqrt (he x hx)]
        have h2 := h x hx
        rw [←heq,←sq_abs (a x)] at h2
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp h2
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq S (fun x=>Real.sqrt (c x)) (fun x=>Real.sqrt (e x))
  have hg : 0≤∑ x∈S,Real.sqrt (c x)*Real.sqrt (e x) := Finset.sum_nonneg fun x _=>by positivity
  have hh := (sq_le_sq₀ (abs_nonneg _) hg).mpr h1
  rw [sq_abs] at hh
  exact hh.trans (by
    have hC : (∑ x∈S,Real.sqrt (c x)^2)=∑ x∈S,c x := Finset.sum_congr rfl (fun x hx=>Real.sq_sqrt (hc x hx))
    have hE : (∑ x∈S,Real.sqrt (e x)^2)=∑ x∈S,e x := Finset.sum_congr rfl (fun x hx=>Real.sq_sqrt (he x hx))
    rw [hC,hE] at h2
    exact h2) -- refined below

theorem branchEnergy_controls (b : ℕ) (W : Set Address) (J : Address→ℝ)
    (hdiv : ∀ a,physicalDivergence b J a=if a=[] then 1 else 0)
    (hs : ∀ a∉W,J a=0) (n : ℕ) (x : Address) (hx:x≠[]) :
    (J x)^2≤branchConductance b W n x*branchEnergy b W J n x := by
  induction n generalizing x with
  | zero => simp [branchConductance,branchEnergy]
  | succ n ih =>
    let S := walkChildren b W x
    let g := ∑ y∈S,branchConductance b W n y
    let E := ∑ y∈S,branchEnergy b W J n y
    have hg : 0≤g := Finset.sum_nonneg fun y _=>(branchConductance_bounds b W n y).1
    have hh := sum_sq_le_weighted S J (branchConductance b W n) (branchEnergy b W J n)
      (fun y _=>(branchConductance_bounds b W n y).1) (fun y _=>branchEnergy_nonneg b W J n y)
      (fun y hy=>ih y (walkChildren_nonroot hy))
    have he : (∑ y∈S,J y)=J x := by simp [S,flow_child_sum b W J hdiv hs x,if_neg hx]
    rw [he] at hh
    change (J x)^2≤g/(1+g)*((J x)^2+E)
    have hh' : (J x)^2≤g*E := hh
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by linarith : 0<1+g)).mpr
    nlinarith only [hh']

#print axioms branchEnergy_controls
end PushyBethe
