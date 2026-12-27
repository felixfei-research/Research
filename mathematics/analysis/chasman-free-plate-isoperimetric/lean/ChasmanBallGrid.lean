import ChasmanWeakConvexCell

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 3500000

/-- Half-open cubical cells of side 1/n intersected with the actual
unit ball. They preserve the convexity needed for the diameter estimate. -/
def plateGridCell {d n:ℕ}(z:Fin d→Fin (2*n)):Set (Fin d→ℝ):=
  actualOriginBall d∩{x|∀j, (z j:ℝ)≤(n:ℝ)*(x j+1) ∧
    (n:ℝ)*(x j+1)<(z j:ℝ)+1}

lemma plate_gridCell_measurable {d n:ℕ}(z:Fin d→Fin (2*n)):MeasurableSet (plateGridCell z):=by
  unfold plateGridCell
  apply MeasurableSet.inter
  · rw [actual_originBall_eq_radiusBall];exact actual_radiusBall_measurable _ _
  · have E:{x:Fin d→ℝ|∀ j, (z j:ℝ)≤(n:ℝ)*(x j+1) ∧
        (n:ℝ)*(x j+1)<(z j:ℝ)+1}=
        ⋂j:Fin d,{x|(z j:ℝ)≤(n:ℝ)*(x j+1) ∧ (n:ℝ)*(x j+1)<(z j:ℝ)+1}:=by
      ext x;simp
    rw [E];apply MeasurableSet.iInter;intro j
    exact (measurableSet_le measurable_const (measurable_const.mul ((measurable_pi_apply j).add measurable_const))).inter
      (measurableSet_lt (measurable_const.mul ((measurable_pi_apply j).add measurable_const)) measurable_const)

lemma plate_gridCell_convex {d n:ℕ}(z:Fin d→Fin (2*n)):Convex ℝ (plateGridCell z):=by
  intro x hx y hy a b ha hb hab
  refine ⟨?_,?_⟩
  · have hx0:x∈actualRadiusBall d 1:=by simpa only [actual_originBall_eq_radiusBall] using hx.1
    have hy0:y∈actualRadiusBall d 1:=by simpa only [actual_originBall_eq_radiusBall] using hy.1
    rw [actual_originBall_eq_radiusBall]
    exact actual_radiusBall_convex d 1 hx0 hy0 ha hb hab
  · intro j
    have hx':=(hx.2 j);have hy':=(hy.2 j)
    have E:(n:ℝ)*((a•x+b•y) j+1)=a*((n:ℝ)*(x j+1))+b*((n:ℝ)*(y j+1)):=by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring_nf
      nlinarith only [congrArg (fun z:ℝ=>(n:ℝ)*z) hab]
    rw [E]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hx'.1 ha,mul_le_mul_of_nonneg_left hy'.1 hb,hab]
    · rcases eq_or_lt_of_le ha with hza|hpa
      · have hb':b=1:=by linarith
        simp [←hza,hb'];exact hy'.2
      · nlinarith only [mul_lt_mul_of_pos_left hx'.2 hpa,mul_le_mul_of_nonneg_left hy'.2.le hb,hab]

lemma plate_gridCell_disjoint {d n:ℕ}:Pairwise (fun z w : Fin d→Fin (2*n)=>Disjoint (plateGridCell z) (plateGridCell w)):=by
  intro z w hzw
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply hzw
  funext j
  apply Fin.ext
  have hz:=hx.2 j;have hw:=hy.2 j
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have H:((z j).val:ℝ)+1≤((w j).val:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · have H:((w j).val:ℝ)+1≤((z j).val:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
    linarith

lemma plate_gridCell_union {d n:ℕ}(hn:0<n):
    (⋃z:Fin d→Fin (2*n),plateGridCell z)=actualOriginBall d:=by
  apply subset_antisymm
  · exact iUnion_subset (fun z=>inter_subset_left)
  · intro x hx
    have hR:actualRadius x<1:=by simpa only [actual_originBall_eq_radiusBall] using hx
    have hxN:‖x‖<1:=(actual_radius_dominates_norm x).trans_lt hR
    have hxI(j:Fin d):|x j|<1:=by rw [←Real.norm_eq_abs];exact (norm_le_pi_norm x j).trans_lt hxN
    have ht(j:Fin d):0≤(n:ℝ)*(x j+1):=mul_nonneg (by positivity) (by have h:=abs_lt.mp (hxI j);linarith)
    have ht'(j:Fin d):(n:ℝ)*(x j+1)<(2*n:ℕ):=by
      push_cast
      have h:=abs_lt.mp (hxI j)
      nlinarith only [mul_lt_mul_of_pos_left h.2 (show 0<(n:ℝ) by exact_mod_cast hn)]
    let z:Fin d→Fin (2*n):=fun j=>⟨⌊(n:ℝ)*(x j+1)⌋₊,(Nat.floor_lt (ht j)).2 (ht' j)⟩
    refine mem_iUnion.mpr ⟨z,hx,?_⟩
    intro j
    exact ⟨Nat.floor_le (ht j),Nat.lt_floor_add_one _⟩

lemma plate_gridCell_diameter {d n:ℕ}(hd:0<d)(hn:0<n)(z:Fin d→Fin (2*n))
    {x y:Fin d→ℝ}(hx:x∈plateGridCell z)(hy:y∈plateGridCell z):
    actualRadius (y-x)≤(d:ℝ)/(n:ℝ):=by
  have hn':0<(n:ℝ):=by exact_mod_cast hn
  have hcoord(j:Fin d):|(y-x) j|≤1/(n:ℝ):=by
    rw [abs_le,Pi.sub_apply]
    have h1:=hx.2 j;have h2:=hy.2 j
    constructor
    · rw [←neg_div]
      apply (div_le_iff₀ hn').mpr
      nlinarith only [h1.2,h2.1]
    · apply (le_div_iff₀ hn').mpr
      nlinarith only [h1.1,h2.2]
  have hs:(∑j:Fin d,((y-x) j)^2)≤(d:ℝ)*(1/(n:ℝ))^2:=by
    calc
      _≤∑j:Fin d,(1/(n:ℝ))^2:=Finset.sum_le_sum (fun j _=>by
        rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2)
      _=_:=by simp
  rw [←actual_radius_sq] at hs
  have hd':(1:ℝ)≤d:=by exact_mod_cast hd
  have HH:(d:ℝ)*(1/(n:ℝ))^2≤((d:ℝ)/(n:ℝ))^2:=by
    simp only [div_eq_mul_inv,mul_pow,one_pow,one_mul]
    have H:(d:ℝ)≤(d:ℝ)^2:=by
      have hh:=mul_le_mul_of_nonneg_left hd' (show 0≤(d:ℝ) by positivity)
      simpa only [mul_one,pow_two] using hh
    exact mul_le_mul_of_nonneg_right H (sq_nonneg _)
  exact le_of_sq_le_sq (hs.trans HH) (by positivity)

#print axioms plate_gridCell_union
#print axioms plate_gridCell_disjoint
#print axioms plate_gridCell_convex
#print axioms plate_gridCell_diameter
end
end ChasmanFreePlate
