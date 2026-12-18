import GraftSeparation
import Mathlib.Topology.MetricSpace.Basic

open Set Filter Topology
noncomputable section
namespace CompactTreeLocalTimes

/-- The rooted arc and common-initial-segment geometry of a real-tree graft.
Each arc parameter is continuously extended outside its arc interval. -/
structure RootArcs (X : Type*) [MetricSpace X] where
  root : X
  arc : X→ℝ→X
  start : ∀ y,arc y 0=root
  finish : ∀ y,arc y (dist root y)=y
  continuous_arc : ∀ y,Continuous (arc y)
  split : ∀ y z, ∃ m : ℝ, 0≤m ∧ m≤dist root y ∧ m≤dist root z ∧
    dist y z=dist root y+dist root z-2*m ∧
    ∀ s∈Icc 0 m,arc y s=arc z s

def HasZeroBall {X : Type*} [MetricSpace X] (R : X→ℝ) :=
  ∃ y:X,∃ δ>0,∀ x∈Metric.ball y δ,R x=0

structure CommonDriver {X : Type*} [MetricSpace X] (A : RootArcs X) (W : X→ℝ)
    (R : ℝ→X→ℝ) : Prop where
  start : ∀ b>0,R b A.root=b
  continuous : ∀ b>0,Continuous (R b)
  nonnegative : ∀ b>0,∀ x,0≤R b x
  equation : ∀ b>0,∀ y t, t∈Icc 0 (dist A.root y) → 0<R b (A.arc y t) →
    R b (A.arc y t) = b+W (A.arc y t)-∫ s in 0..t,GraftSeparation.drift (R b ∘ A.arc y) s
  absorbs : ∀ b>0,∀ y s,s∈Icc 0 (dist A.root y) → R b (A.arc y s)=0 → R b y=0

theorem balls_beyond_ancestor {X : Type*} [MetricSpace X] (A : RootArcs X)
    {y z : X} {s : ℝ} (hs0 : 0≤s) (hz : dist z y < dist A.root y-s) :
    s∈Icc 0 (dist A.root z) ∧ A.arc y s=A.arc z s := by
  obtain ⟨m,hm0,hmy,hmz,hm,hArc⟩ := A.split y z
  rw [dist_comm] at hz
  have hsm : s≤m := by linarith
  exact ⟨⟨hs0,hsm.trans hmz⟩,hArc s ⟨hs0,hsm⟩⟩

theorem earlier_zero_gives_zero_ball {X : Type*} [MetricSpace X] (A : RootArcs X)
    (W : X→ℝ) (R : ℝ→X→ℝ) (hD : CommonDriver A W R)
    {b1 b2 : ℝ} (hb1 : 0<b1) (hb : b1<b2) {y : X} (hy : R b2 y=0) :
    ∃ δ>0,∀ z∈Metric.ball y δ,R b1 z=0 := by
  let t := dist A.root y
  let R1 := R b1 ∘ A.arc y
  let R2 := R b2 ∘ A.arc y
  have hb2 := hb1.trans hb
  have hx1 : R1 0=b1 := by simp [R1,A.start,hD.start b1 hb1]
  have hx2 : R2 0=b2 := by simp [R2,A.start,hD.start b2 hb2]
  have hzero : R2 t=0 := by simp [R2,t,A.finish,hy]
  obtain ⟨s,hs,hz⟩ := GraftSeparation.zero_strictly_before R1 R2 (W ∘ A.arc y) b1 b2 t
    dist_nonneg hb1 hb hx1 hx2 hzero ((hD.continuous b1 hb1).comp (A.continuous_arc y))
    ((hD.continuous b2 hb2).comp (A.continuous_arc y)) (fun x _=>hD.nonnegative b1 hb1 _)
    (fun x hx hh=>hD.equation b1 hb1 y x hx hh) (fun x hx hh=>hD.equation b2 hb2 y x hx hh)
  refine ⟨t-s,sub_pos.mpr hs.2,?_⟩
  intro z hz'
  obtain ⟨hInt,hArc⟩ := balls_beyond_ancestor A hs.1 hz'
  exact hD.absorbs b1 hb1 z s hInt (by rwa [←hArc])

theorem graft_exception_unique {X : Type*} [MetricSpace X] (A : RootArcs X)
    (W : X→ℝ) (R : ℝ→X→ℝ) (h : CommonDriver A W R)
    {b1 b2 : ℝ} (h1 : 0<b1 ∧ (∃ y,R b1 y=0) ∧ ¬HasZeroBall (R b1))
    (h2 : 0<b2 ∧ (∃ y,R b2 y=0) ∧ ¬HasZeroBall (R b2)) : b1=b2 := by
  rcases lt_trichotomy b1 b2 with hb|hb|hb
  · obtain ⟨y,hy⟩ := h2.2.1
    exact False.elim (h1.2.2 ⟨y,earlier_zero_gives_zero_ball A W R h h1.1 hb hy⟩)
  · exact hb
  · obtain ⟨y,hy⟩ := h1.2.1
    exact False.elim (h2.2.2 ⟨y,earlier_zero_gives_zero_ball A W R h h2.1 hb hy⟩)

#print axioms earlier_zero_gives_zero_ball
#print axioms graft_exception_unique
end CompactTreeLocalTimes
