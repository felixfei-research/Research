import KlingerTreeNetwork

noncomputable section
open Set
open scoped BigOperators
namespace PushyBethe

def networkBall (b : ℕ) (W : Set Address) : ℕ→Address→Finset Address
  | 0,x => {x}
  | n+1,x => insert x ((walkChildren b W x).biUnion (networkBall b W n))

theorem networkBall_prefix (b : ℕ) (W : Set Address) (n : ℕ) (x a : Address)
    (h : a∈networkBall b W n x) : addressPrefix x a := by
  induction n generalizing x with
  | zero =>
    have he:a=x := Finset.mem_singleton.mp h
    rw [he]; exact addressPrefix_refl _
  | succ n ih =>
    rcases Finset.mem_insert.mp h with rfl|ha
    · exact addressPrefix_refl _
    · obtain ⟨y,hy,hay⟩:=Finset.mem_biUnion.mp ha
      exact addressPrefix_trans (childAddress_prefix (by simpa only [physicalChildren_eq] using (walkChildren_mem.mp hy).1)) (ih y hay)

theorem networkBall_children_disjoint {b : ℕ} {W : Set Address} {x y z : Address}
    (hy : y∈walkChildren b W x) (hz : z∈walkChildren b W x) (hne:y≠z) (n : ℕ) :
    Disjoint (networkBall b W n y) (networkBall b W n z) := by
  have hy' : y∈childAddress (if x=[] then b+1 else b) x := (walkChildren_mem.mp hy).1
  have hz' : z∈childAddress (if x=[] then b+1 else b) x := (walkChildren_mem.mp hz).1
  have hh:=childAddress_incomparable hy' hz' hne
  exact Finset.disjoint_left.mpr fun a ha ha'=>
    (addressPrefix_comparable (networkBall_prefix b W n y a ha) (networkBall_prefix b W n z a ha')).elim hh.1 hh.2

theorem branchEnergy_sum_ball (b : ℕ) (W : Set Address) (J : Address→ℝ) (n : ℕ) (x : Address) :
    branchEnergy b W J n x=∑ a∈networkBall b W n x,(J a)^2 := by
  induction n generalizing x with
  | zero => simp [branchEnergy,networkBall]
  | succ n ih =>
    rw [branchEnergy,networkBall,Finset.sum_insert]
    · rw [Finset.sum_biUnion]
      · simp_rw [ih]
      · exact fun y hy z hz hne=>networkBall_children_disjoint hy hz hne n
    · intro hx
      obtain ⟨y,hy,hx⟩:=Finset.mem_biUnion.mp hx
      have hh:=addressPrefix_length (networkBall_prefix b W n y x hx)
      have hl:=childAddress_length (show y∈childAddress (if x=[] then b+1 else b) x from (walkChildren_mem.mp hy).1)
      omega

def rootConductance (b : ℕ) (W : Set Address) (n : ℕ) : ℝ :=
  ∑ y∈walkChildren b W [],branchConductance b W n y

theorem rootConductance_flow_bound (b : ℕ) (W : Set Address) (J : Address→ℝ)
    (hdiv : ∀ a,physicalDivergence b J a=if a=[] then 1 else 0)
    (hs : ∀ a∉W,J a=0) (h0 : J []=0) (hE:Summable (fun a=>(J a)^2)) (n : ℕ) :
    1≤rootConductance b W n*(∑' a,(J a)^2) := by
  let S := walkChildren b W []
  have hh:=sum_sq_le_weighted S J (branchConductance b W n) (branchEnergy b W J n)
    (fun y _=>(branchConductance_bounds b W n y).1) (fun y _=>branchEnergy_nonneg b W J n y)
    (fun y hy=>branchEnergy_controls b W J hdiv hs n y (walkChildren_nonroot hy))
  have he : (∑ y∈S,J y)=1 := by simp [S,flow_child_sum b W J hdiv hs [],h0]
  rw [he,one_pow] at hh
  have hsum : ∑ y∈S,branchEnergy b W J n y≤∑' a,(J a)^2 := by
    simp_rw [branchEnergy_sum_ball]
    rw [←Finset.sum_biUnion]
    · exact hE.sum_le_tsum _ (fun _ _=>sq_nonneg _)
    · exact fun y hy z hz hne=>networkBall_children_disjoint hy hz hne n
  exact hh.trans (mul_le_mul_of_nonneg_left hsum (Finset.sum_nonneg fun y _=>(branchConductance_bounds b W n y).1))

theorem unitFlow_uniform_conductance (b : ℕ) (W : Set Address) (h : PhysicalUnitFlow b W) :
    ∃ c : ℝ,0<c ∧ ∀ n,c≤rootConductance b W n := by
  obtain ⟨J,hdiv,hs,h0,hE⟩:=h
  let E:=∑' a,(J a)^2
  have hEn : 0≤E := tsum_nonneg fun _=>sq_nonneg _
  have hE0 : 0<E := by
    by_contra! hn
    have he:E=0:=le_antisymm hn hEn
    have hh:=rootConductance_flow_bound b W J hdiv hs h0 hE 0
    change 1≤rootConductance b W 0*E at hh
    rw [he,mul_zero] at hh
    norm_num at hh
  exact ⟨1/E,by positivity,fun n=>(div_le_iff₀ hE0).mpr (by simpa [E,mul_comm] using rootConductance_flow_bound b W J hdiv hs h0 hE n)⟩

#print axioms rootConductance_flow_bound
#print axioms unitFlow_uniform_conductance
end PushyBethe
