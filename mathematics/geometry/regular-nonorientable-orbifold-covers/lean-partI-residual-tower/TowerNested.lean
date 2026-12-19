import TowerPhysical
noncomputable section
open Function
namespace OrbifoldResidual
open Classical
variable {G C X : Type*} [Group G] [Group C] [PseudoMetricSpace X] [MulAction G X]
variable {χ : G→*C}

def bound {n : ℕ} (s : Stage (X:=X) χ n) := max (s.primes.sum) (Nat.card (Deck s.primes))

/-- Each single-prime cover is the credited input; the family can be chosen
with arbitrarily large prime and simple deck group order. -/
def OnePrimeInput (χ : G→*C) : Prop :=
  ∀ (D : ℝ) (N : ℕ), ∃ p>N, ∃ W : GoodPrime (X:=X) χ D p, N<Nat.card (PS p)

def stageChoice {n : ℕ} (I : OnePrimeInput (X:=X) χ) (s : Stage (X:=X) χ n) :=
  Classical.choose (I ((n:ℝ)+1) (bound s))

theorem stageChoice_bound {n : ℕ} (I : OnePrimeInput (X:=X) χ) (s : Stage (X:=X) χ n) :
    bound s<stageChoice I s := (Classical.choose_spec (I ((n:ℝ)+1) (bound s))).1

def goodChoice {n : ℕ} (I : OnePrimeInput (X:=X) χ) (s : Stage (X:=X) χ n) :
    GoodPrime (X:=X) χ ((n:ℝ)+1) (stageChoice I s) :=
  Classical.choose (Classical.choose_spec (I ((n:ℝ)+1) (bound s))).2

theorem stageOrder {n : ℕ} (I : OnePrimeInput (X:=X) χ) (s : Stage (X:=X) χ n) :
    Nat.card (Deck s.primes)<Nat.card (PS (stageChoice I s)) :=
  (le_max_right _ _).trans_lt (Classical.choose_spec (Classical.choose_spec (I ((n:ℝ)+1) (bound s))).2)

def stageNext {n : ℕ} (I : OnePrimeInput (X:=X) χ) (s : Stage (X:=X) χ n) :
    Stage (X:=X) χ (n+1) := by
  let p := stageChoice I s
  let g := goodChoice I s
  letI : IsSimpleGroup (PS p) := g.simple
  refine ⟨p::s.primes, ?_, s.map.prod g.map, ?_, ?_, ?_⟩
  · simp [s.length_exact]
  · exact tower_product_surjective _ _ s.ontoPositive g.positiveOnto (stageOrder I s)
  · intro _ x hx hne y
    have h1 : g.map x=1 := congrArg Prod.snd (show (s.map x,g.map x)=(1,1) from hx)
    simpa using g.avoid x h1 hne y
  · apply List.nodup_cons.mpr
    refine ⟨?_,s.nodup⟩
    intro hmem
    have hl := List.le_sum_of_mem hmem
    exact (stageChoice_bound I s).not_ge (hl.trans (le_max_left _ _))

def stage (I : OnePrimeInput (X:=X) χ) (n : ℕ) : Stage (X:=X) χ n :=
  Nat.rec (stageZero χ) (fun _ s=>stageNext I s) n

def towerSubgroup (I : OnePrimeInput (X:=X) χ) (n : ℕ) : Subgroup G := (stage I n).map.ker

theorem tower_step_inclusion (I : OnePrimeInput (X:=X) χ) (n : ℕ) :
    towerSubgroup I (n+1)≤towerSubgroup I n := by
  intro x hx
  exact congrArg Prod.fst (show ((stage I n).map x,(goodChoice I (stage I n)).map x)=(1,1) from hx)

theorem tower_step_strict (I : OnePrimeInput (X:=X) χ) (n : ℕ) :
    towerSubgroup I (n+1)<towerSubgroup I n := by
  refine lt_of_le_of_ne (tower_step_inclusion I n) ?_
  intro hEq
  let p := stageChoice I (stage I n)
  let good := goodChoice I (stage I n)
  letI : IsSimpleGroup (PS p) := good.simple
  obtain ⟨b,hb⟩ := exists_ne (1:PS p)
  let q : Deck (stage I (n+1)).primes := ((1 : Deck (stage I n).primes),b)
  obtain ⟨x,hx⟩ := (stage I (n+1)).ontoPositive q
  have hx0 : (x:G)∈towerSubgroup I n :=
    congrArg Prod.fst (show ((stage I n).map x,good.map x)=((1:Deck (stage I n).primes),b) from hx)
  have hx1 : (x:G)∈towerSubgroup I (n+1) := hEq ▸ hx0
  have hg : good.map x=1 := congrArg Prod.snd
    (show ((stage I n).map x,good.map x)=((1:Deck (stage I n).primes),1) from hx1)
  have hg' : good.map x=b := congrArg Prod.snd
    (show ((stage I n).map x,good.map x)=((1:Deck (stage I n).primes),b) from hx)
  exact hb (hg'.symm.trans hg)

theorem tower_orientation_reverser (I : OnePrimeInput (X:=X) χ) (n : ℕ) (r : G) (hr : χ r≠1) :
    ∃ x∈towerSubgroup I n,χ x≠1 := by
  obtain ⟨v,hv⟩ := (stage I n).ontoPositive ((stage I n).map r)
  have hv0 : χ (v:G)=1 := v.property
  refine ⟨r*(v:G)⁻¹,?_,?_⟩
  · change (stage I n).map (r*(v:G)⁻¹)=1
    rw [map_mul,map_inv,show (stage I n).map (v:G)=(stage I n).map r from hv,mul_inv_cancel]
  · simpa [map_mul,map_inv,hv0] using hr

end OrbifoldResidual
