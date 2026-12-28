import LuRowlettActualCircleWindingCells
open Set Filter Metric Real Complex
open scoped Topology InnerProductSpace BigOperators
namespace LuRowlettLogPotential
noncomputable section

def unitWindingCircle (t:ℝ):ℂ:=Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

theorem unitWindingCircleNorm (t:ℝ):‖unitWindingCircle t‖=1:=by
  unfold unitWindingCircle
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem unitWindingCircleEdge (n:ℕ) (hn:2≤n) (j:ℕ):
    windingEdge (unitWindingCircle ((j:ℝ)/n)) (unitWindingCircle (((j+1:ℕ):ℝ)/n))=2*Real.pi/n:=by
  have hnp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hnn:2≤(n:ℝ):=by exact_mod_cast hn
  unfold windingEdge unitWindingCircle
  rw [←Complex.exp_sub]
  have he:(((2*Real.pi*((((j+1:ℕ):ℝ)/n)):ℝ):ℂ)*Complex.I)-
    (((2*Real.pi*((j:ℝ)/n):ℝ):ℂ)*Complex.I)=((2*Real.pi/n:ℝ):ℂ)*Complex.I:=by push_cast; ring
  rw [he,Complex.arg_exp_mul_I]
  apply (toIocMod_eq_self _).2
  constructor
  · have hp:0<2*Real.pi/(n:ℝ):=by positivity
    linarith [Real.pi_pos]
  · have hle:(2*Real.pi)/(n:ℝ)≤Real.pi:=(div_le_iff₀ hnp).2 (by nlinarith [mul_le_mul_of_nonneg_left hnn Real.pi_pos.le])
    linarith

theorem windingGridContradiction (g:ℕ→ℕ→ℂ) (n:ℕ) (hn:2≤n)
    (hu:∀ i≤n,∀ j≤n,‖g i j‖=1)
    (hH:∀ i≤n,∀ j<n,‖g i (j+1)-g i j‖<1)
    (hV:∀ i<n,∀ j≤n,‖g (i+1) j-g i j‖<1)
    (hbase:∀ j≤n,g 0 j=1)
    (hloop:∀ j≤n,g n j=unitWindingCircle ((j:ℝ)/n))
    (hleft:∀ i≤n,g i 0=1) (hright:∀ i≤n,g i n=1):False:=by
  let H:=fun i j=>windingEdge (g i j) (g i (j+1))
  let V:=fun i j=>windingEdge (g i j) (g (i+1) j)
  let W:=fun i=>∑ j∈Finset.range n,H i j
  have hflat:∀ i<n,∀ j<n,H i j+V i (j+1)=V i j+H (i+1) j:=by
    intro i hi j hj
    exact windingCellFlat _ _ _ _ (hu i hi.le j hj.le) (hu i hi.le _ hj) (hu _ hi j hj.le) (hu _ hi _ hj)
      (hH i hi.le j hj) (hV i hi _ hj) (hV i hi j hj.le) (hH _ hi j hj)
  have hW:∀ i<n,W (i+1)=W i:=by
    intro i hi
    have hp:∀ j∈Finset.range n,H (i+1) j-H i j=V i (j+1)-V i j:=by
      intro j hj;linarith [hflat i hi j (Finset.mem_range.mp hj)]
    have he:W (i+1)-W i=V i n-V i 0:=by
      unfold W
      rw [←Finset.sum_sub_distrib,Finset.sum_congr rfl hp,Finset.sum_range_sub]
    have hv0:V i 0=0:=by unfold V windingEdge;rw [hleft i hi.le,hleft _ hi,one_div_one,Complex.arg_one]
    have hvn:V i n=0:=by unfold V windingEdge;rw [hright i hi.le,hright _ hi,one_div_one,Complex.arg_one]
    linarith
  have hzero:W 0=0:=by
    unfold W
    apply Finset.sum_eq_zero
    intro j hj
    unfold H windingEdge
    rw [hbase j (Finset.mem_range.mp hj).le,hbase _ (Finset.mem_range.mp hj),one_div_one,Complex.arg_one]
  have hall:∀ i≤n,W i=0:=by
    intro i hi
    induction i with
    | zero=>exact hzero
    | succ i ih=>rw [hW i hi,ih (by omega)]
  have hfinal:W n=2*Real.pi:=by
    unfold W
    have hterm:∀ j∈Finset.range n,H n j=2*Real.pi/(n:ℝ):=by
      intro j hj
      unfold H
      rw [hloop j (Finset.mem_range.mp hj).le,hloop _ (Finset.mem_range.mp hj)]
      exact unitWindingCircleEdge n hn j
    rw [Finset.sum_congr rfl hterm,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hnp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    field_simp
  linarith [hall n le_rfl,Real.pi_pos]

#print axioms unitWindingCircleEdge
#print axioms windingGridContradiction
end
end LuRowlettLogPotential
