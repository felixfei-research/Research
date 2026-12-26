import NativeFockR147
noncomputable section
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem quadratic_norm_add_le {V:Type*}[NormedAddCommGroup V](a b:V):
    ‖a+b‖^2≤2*(‖a‖^2+‖b‖^2) := by
  have h:=pow_le_pow_left₀ (norm_nonneg (a+b)) (norm_add_le a b) 2
  nlinarith only [h,sq_nonneg (‖a‖-‖b‖)]

theorem physical_sector_graph_add_le {q n:ℕ}(g h:PhysicalSectorGraph ι q n):
    physicalSectorGraphNormSq (g+h)≤2*(physicalSectorGraphNormSq g+physicalSectorGraphNormSq h) := by
  unfold physicalSectorGraphNormSq
  have hA:=mul_le_mul_of_nonneg_left (quadratic_norm_add_le g.1 h.1) (show 0≤(n+1:ℝ) by positivity)
  have hB:=Finset.sum_le_sum (s:=Finset.univ) (fun (j:ι×Fin 3) _=>quadratic_norm_add_le (g.2 j) (h.2 j))
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hB
  change (n+1:ℝ)*‖g.1+h.1‖^2+(∑ j:ι×Fin 3,‖g.2 j+h.2 j‖^2)≤_
  linarith only [hA,hB]

theorem physical_sector_graph_sub_le {q n:ℕ}(g h:PhysicalSectorGraph ι q n):
    physicalSectorGraphNormSq (g-h)≤2*(physicalSectorGraphNormSq g+physicalSectorGraphNormSq h) := by
  rw [sub_eq_add_neg,←physical_sector_graph_normSq_neg h]
  exact physical_sector_graph_add_le g (-h)

theorem physical_fock_graph_add_summable {q:ℕ}(g h:∀ n,PhysicalSectorGraph ι q n)
    (hg:Summable (fun n=>physicalSectorGraphNormSq (g n)))(hh:Summable (fun n=>physicalSectorGraphNormSq (h n))):
    Summable (fun n=>physicalSectorGraphNormSq (g n+h n)) :=
  Summable.of_nonneg_of_le (fun n=>physical_sector_graph_normSq_nonneg _) (fun n=>physical_sector_graph_add_le _ _) ((hg.add hh).mul_left 2)

theorem physical_fock_graph_sub_summable {q:ℕ}(g h:∀ n,PhysicalSectorGraph ι q n)
    (hg:Summable (fun n=>physicalSectorGraphNormSq (g n)))(hh:Summable (fun n=>physicalSectorGraphNormSq (h n))):
    Summable (fun n=>physicalSectorGraphNormSq (g n-h n)) :=
  Summable.of_nonneg_of_le (fun n=>physical_sector_graph_normSq_nonneg _) (fun n=>physical_sector_graph_sub_le _ _) ((hg.add hh).mul_left 2)

theorem physical_fock_graph_add_le {q:ℕ}(g h:∀ n,PhysicalSectorGraph ι q n)
    (hg:Summable (fun n=>physicalSectorGraphNormSq (g n)))(hh:Summable (fun n=>physicalSectorGraphNormSq (h n))):
    physicalFockFormNormSq (fun n=>g n+h n)≤2*(physicalFockFormNormSq g+physicalFockFormNormSq h) := by
  unfold physicalFockFormNormSq
  apply (Summable.tsum_le_tsum (fun n=>physical_sector_graph_add_le (g n) (h n))
    (physical_fock_graph_add_summable g h hg hh) ((hg.add hh).mul_left 2)).trans
  rw [tsum_mul_left,hg.tsum_add hh]

theorem physical_fock_graph_sub_le {q:ℕ}(g h:∀ n,PhysicalSectorGraph ι q n)
    (hg:Summable (fun n=>physicalSectorGraphNormSq (g n)))(hh:Summable (fun n=>physicalSectorGraphNormSq (h n))):
    physicalFockFormNormSq (fun n=>g n-h n)≤2*(physicalFockFormNormSq g+physicalFockFormNormSq h) := by
  unfold physicalFockFormNormSq
  apply (Summable.tsum_le_tsum (fun n=>physical_sector_graph_sub_le (g n) (h n))
    (physical_fock_graph_sub_summable g h hg hh) ((hg.add hh).mul_left 2)).trans
  rw [tsum_mul_left,hg.tsum_add hh]

theorem physical_fock_graph_normSq_nonneg {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n):
    0≤physicalFockFormNormSq g:=tsum_nonneg (fun n=>physical_sector_graph_normSq_nonneg _)

theorem quadratic_norm_difference_Young {V:Type*}[NormedAddCommGroup V](a b:V)(δ:ℝ)(hδ:0<δ):
    |‖a‖^2-‖b‖^2|≤δ*(‖a‖^2+‖b‖^2)+(1/(2*δ))*‖a-b‖^2 := by
  rw [show ‖a‖^2-‖b‖^2=(‖a‖-‖b‖)*(‖a‖+‖b‖) by ring,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  apply (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
  have h:0≤(√δ*(‖a‖+‖b‖)- ‖a-b‖/√δ)^2:=sq_nonneg _
  have hd:=Real.sq_sqrt hδ.le
  have hs:0<√δ:=Real.sqrt_pos.2 hδ
  have h1:0≤δ*(‖a‖+‖b‖)^2-2*‖a-b‖*(‖a‖+‖b‖)+‖a-b‖^2/δ:=by
    rw [sub_sq,mul_pow,hd,div_pow,hd] at h
    have he:2*(√δ*(‖a‖+‖b‖))*(‖a-b‖/√δ)=2*‖a-b‖*(‖a‖+‖b‖):=by field_simp
    rw [he] at h
    exact h
  have h2:δ*(‖a‖+‖b‖)^2≤2*δ*(‖a‖^2+‖b‖^2):=by
    nlinarith only [mul_nonneg hδ.le (sq_nonneg (‖a‖-‖b‖))]
  rw [show (1/(2*δ))*‖a-b‖^2=(‖a-b‖^2/δ)/2 by ring]
  linarith only [h1,h2]

end NeutralFrohlichFock
