import KlingerWalkerBalance
noncomputable section
open Set Classical
open scoped BigOperators
namespace PushyBethe

def treeVoltage (b : ℕ) (W : Set Address) (N : ℕ) (a : Address) : ℝ :=
  if h:a=[] then 1 else
    treeVoltage b W N a.dropLast*(1-branchConductance b W (N-a.length) a)
termination_by a.length
decreasing_by have := parent_length h; omega

theorem treeVoltage_root (b : ℕ) (W : Set Address) (N : ℕ) : treeVoltage b W N []=1 := by
  rw [treeVoltage]; simp

theorem treeVoltage_nonroot (b : ℕ) (W : Set Address) (N : ℕ) {a : Address} (ha:a≠[]) :
    treeVoltage b W N a=treeVoltage b W N a.dropLast*(1-branchConductance b W (N-a.length) a) := by
  rw [treeVoltage]; simp [ha]

theorem treeVoltage_boundary (b : ℕ) (W : Set Address) (N : ℕ) {a : Address} (ha:a≠[]) (hN:N≤a.length) :
    treeVoltage b W N a=0 := by
  rw [treeVoltage_nonroot b W N ha,show N-a.length=0 by omega,branchConductance]
  ring

theorem treeVoltage_child (b : ℕ) (W : Set Address) (N : ℕ) {a y : Address}
    (hy:y∈walkChildren b W a) :
    treeVoltage b W N y=treeVoltage b W N a*(1-branchConductance b W (N-(a.length+1)) y) := by
  obtain ⟨j,hj,rfl⟩:=childAddress_mem.mp (show y∈childAddress (if a=[] then b+1 else b) a from (walkChildren_mem.mp hy).1)
  rw [treeVoltage_nonroot b W N (by simp)]
  simp

theorem treeVoltage_defect (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    (N : ℕ) {a : Address} (ha:a∈W) (hn:a≠[]) (hl:a.length<N) :
    (∑ y∈feasibleNeighbors b W a,(treeVoltage b W N y-treeVoltage b W N a))=0 := by
  let g := ∑ y∈walkChildren b W a,branchConductance b W (N-(a.length+1)) y
  have hg:0≤g := Finset.sum_nonneg fun y _=>(branchConductance_bounds b W _ y).1
  have hc : branchConductance b W (N-a.length) a=g/(1+g) := by
    rw [show N-a.length=(N-(a.length+1))+1 by omega,branchConductance]
  have hp : treeVoltage b W N a.dropLast=(1+g)*treeVoltage b W N a := by
    rw [treeVoltage_nonroot b W N hn,hc]
    field_simp [show 1+g≠0 by linarith]
    ring
  rw [feasibleNeighbors_parent b W hW ha hn,Finset.sum_insert]
  · have hs : (∑ y∈walkChildren b W a,(treeVoltage b W N y-treeVoltage b W N a)) =
      -(treeVoltage b W N a)*g := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      rw [treeVoltage_child b W N hy]
      ring
    rw [hs,hp]
    ring
  · exact fun h=>parent_not_child b hn (walkChildren_mem.mp h).1

theorem treeVoltage_harmonic (b : ℕ) (W : Set Address) (hW:RootedWalkTree b W)
    (c : WalkConvention) (N : ℕ) {a : Address} (ha:a∈W) (hn:a≠[]) (hl:a.length<N) :
    (∑ u : WalkerSeed b,(1-treeVoltage b W N (walkNext b W c a u)))/((b+1).factorial:ℝ) =
       1-treeVoltage b W N a := by
  rw [walker_defect_mean b W c a (fun x=>1-treeVoltage b W N x)]
  have he : (∑ y∈feasibleNeighbors b W a,((1-treeVoltage b W N y)-(1-treeVoltage b W N a))) =
      -(∑ y∈feasibleNeighbors b W a,(treeVoltage b W N y-treeVoltage b W N a)) := by
    rw [←Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro y hy; ring
  rw [he,treeVoltage_defect b W hW N ha hn hl]; simp

#print axioms treeVoltage_defect
#print axioms treeVoltage_harmonic
end PushyBethe
