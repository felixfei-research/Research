import NativeFockR149
noncomputable section
set_option maxHeartbeats 900000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal
namespace NeutralFrohlichFock
open NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def physicalSectorGraphMass {q n:ℕ}(g:PhysicalSectorGraph ι q n):ℝ:=‖g.1‖^2

def physicalSectorGraphKinetic {q n:ℕ}(g:PhysicalSectorGraph ι q n):ℝ:=∑ j:ι×Fin 3,‖g.2 j‖^2

def physicalFockGraphMass {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n):ℝ:=∑' n,physicalSectorGraphMass (g n)

def physicalFockGraphKinetic {q:ℕ}(g:∀ n,PhysicalSectorGraph ι q n):ℝ:=∑' n,physicalSectorGraphKinetic (g n)

theorem sector_graph_mass_bounds {q n:ℕ}(g:PhysicalSectorGraph ι q n):
    0≤physicalSectorGraphMass g ∧ physicalSectorGraphMass g≤physicalSectorGraphNormSq g := by
  unfold physicalSectorGraphMass physicalSectorGraphNormSq
  constructor
  · exact sq_nonneg _
  · have h1:0≤(n:ℝ)*‖g.1‖^2:=by positivity
    have h2:0≤∑ j:ι×Fin 3,‖g.2 j‖^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    nlinarith only [h1,h2]

theorem sector_graph_kinetic_bounds {q n:ℕ}(g:PhysicalSectorGraph ι q n):
    0≤physicalSectorGraphKinetic g ∧ physicalSectorGraphKinetic g≤physicalSectorGraphNormSq g := by
  unfold physicalSectorGraphKinetic physicalSectorGraphNormSq
  exact ⟨Finset.sum_nonneg (fun _ _=>sq_nonneg _),le_add_of_nonneg_left (by positivity)⟩

theorem sector_graph_mass_difference_Young {q n:ℕ}(g h:PhysicalSectorGraph ι q n)(δ:ℝ)(hδ:0<δ):
    |physicalSectorGraphMass g-physicalSectorGraphMass h|≤
      δ*(physicalSectorGraphNormSq g+physicalSectorGraphNormSq h)+(1/(2*δ))*physicalSectorGraphNormSq (g-h) := by
  unfold physicalSectorGraphMass
  apply (quadratic_norm_difference_Young g.1 h.1 δ hδ).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (sector_graph_mass_bounds g).2 (sector_graph_mass_bounds h).2) hδ.le)
    (mul_le_mul_of_nonneg_left (sector_graph_mass_bounds (g-h)).2 (by positivity))

theorem sector_graph_kinetic_difference_Young {q n:ℕ}(g h:PhysicalSectorGraph ι q n)(δ:ℝ)(hδ:0<δ):
    |physicalSectorGraphKinetic g-physicalSectorGraphKinetic h|≤
      δ*(physicalSectorGraphNormSq g+physicalSectorGraphNormSq h)+(1/(2*δ))*physicalSectorGraphNormSq (g-h) := by
  unfold physicalSectorGraphKinetic
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs (fun j:ι×Fin 3=>‖g.2 j‖^2-‖h.2 j‖^2) Finset.univ).trans
  have hsum: (∑ j:ι×Fin 3,|‖g.2 j‖^2-‖h.2 j‖^2|)≤
      ∑ j:ι×Fin 3,(δ*(‖g.2 j‖^2+‖h.2 j‖^2)+(1/(2*δ))*‖(g-h).2 j‖^2) :=
    Finset.sum_le_sum (fun j _=>quadratic_norm_difference_Young (g.2 j) (h.2 j) δ hδ)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib] at hsum
  apply hsum.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (sector_graph_kinetic_bounds g).2 (sector_graph_kinetic_bounds h).2) hδ.le)
    (mul_le_mul_of_nonneg_left (sector_graph_kinetic_bounds (g-h)).2 (by positivity))

theorem summed_graph_observable_difference {q:ℕ}
    (A:∀ n,PhysicalSectorGraph ι q n→ℝ)
    (hA:∀ n g,0≤A n g∧A n g≤physicalSectorGraphNormSq g)
    (hD:∀ n g h δ,0<δ→|A n g-A n h|≤δ*(physicalSectorGraphNormSq g+physicalSectorGraphNormSq h)+(1/(2*δ))*physicalSectorGraphNormSq (g-h))
    (g h:∀ n,PhysicalSectorGraph ι q n)(hg:Summable (fun n=>physicalSectorGraphNormSq (g n)))
    (hh:Summable (fun n=>physicalSectorGraphNormSq (h n)))(δ:ℝ)(hδ:0<δ):
    |(∑' n,A n (g n))-(∑' n,A n (h n))|≤
      δ*(physicalFockFormNormSq g+physicalFockFormNormSq h)+(1/(2*δ))*physicalFockFormNormSq (fun n=>g n-h n) := by
  let a:=fun n=>A n (g n)
  let b:=fun n=>A n (h n)
  let d:=fun n=>δ*(physicalSectorGraphNormSq (g n)+physicalSectorGraphNormSq (h n))+(1/(2*δ))*physicalSectorGraphNormSq (g n-h n)
  have ha:Summable a:=Summable.of_nonneg_of_le (fun n=>(hA n _).1) (fun n=>(hA n _).2) hg
  have hb:Summable b:=Summable.of_nonneg_of_le (fun n=>(hA n _).1) (fun n=>(hA n _).2) hh
  have hsub:=physical_fock_graph_sub_summable g h hg hh
  have hd:Summable d:=((hg.add hh).mul_left δ).add (hsub.mul_left _)
  have habs:Summable (fun n=>|a n-b n|):=Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun n=>hD n _ _ δ hδ) hd
  change |(∑' n,a n)-(∑' n,b n)|≤_
  rw [←ha.tsum_sub hb]
  have h1:=norm_tsum_le_tsum_norm (f:=fun n=>a n-b n) (by simpa [Real.norm_eq_abs] using habs)
  simp only [Real.norm_eq_abs] at h1
  apply h1.trans
  apply (Summable.tsum_le_tsum (fun n=>hD n _ _ δ hδ) habs hd).trans
  unfold physicalFockFormNormSq
  rw [Summable.tsum_add ((hg.add hh).mul_left δ) (hsub.mul_left _),tsum_mul_left,tsum_mul_left,hg.tsum_add hh]

theorem physical_approx_observable_tendsto {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}
    (P:PhysicalGraphApproximation g)(hg:Summable (fun n=>physicalSectorGraphNormSq (g n)))
    (A:∀ n,PhysicalSectorGraph ι q n→ℝ)
    (hA:∀ n g,0≤A n g∧A n g≤physicalSectorGraphNormSq g)
    (hD:∀ n g h δ,0<δ→|A n g-A n h|≤δ*(physicalSectorGraphNormSq g+physicalSectorGraphNormSq h)+(1/(2*δ))*physicalSectorGraphNormSq (g-h)):
    Tendsto (fun m=>∑' n,A n (P.graph m n)) atTop (𝓝 (∑' n,A n (g n))) := by
  let C:=2*(1+physicalFockFormNormSq g)+physicalFockFormNormSq g+1/2
  have he(m:ℕ):|(∑' n,A n (P.graph m n))-(∑' n,A n (g n))|≤C*√(physicalApproxTolerance m):=by
    let δ:=√(physicalApproxTolerance m)
    have hδ:0<δ:=Real.sqrt_pos.2 (physical_approx_tolerance_pos m)
    have h:=summed_graph_observable_difference A hA hD (P.graph m) g (physical_approx_graph_summable P m) hg δ hδ
    apply h.trans
    have hN:=physical_approx_graph_uniform_norm P hg m
    have hE:=P.error_le m
    change physicalFockFormNormSq (fun n=>P.graph m n-g n)≤_ at hE
    apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right hN _) hδ.le)
      (mul_le_mul_of_nonneg_left hE (show 0≤1/(2*δ) by positivity))).trans
    have hδ2:δ^2=physicalApproxTolerance m:=Real.sq_sqrt (physical_approx_tolerance_pos m).le
    rw [←hδ2,show (1/(2*δ))*δ^2=δ/2 by field_simp]
    unfold C
    rw [Real.sqrt_sq hδ.le]
    ring_nf
    exact le_rfl
  have hlim:Tendsto (fun m=>C*√(physicalApproxTolerance m)) atTop (𝓝 0):=by
    have hs:Tendsto (fun m=>√(physicalApproxTolerance m)) atTop (𝓝 0):=by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp physical_approx_tolerance_tendsto)
    simpa using (tendsto_const_nhds (x:=C)).mul hs
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hlim (gt_mem_nhds hε))
  exact ⟨N,fun m hm=>by rw [Real.dist_eq];exact (he m).trans_lt (hN m hm)⟩

theorem physical_approx_mass_tendsto {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}
    (A:PhysicalGraphApproximation g)(hg:Summable (fun n=>physicalSectorGraphNormSq (g n))):
    Tendsto (fun m=>physicalFockGraphMass (A.graph m)) atTop (𝓝 (physicalFockGraphMass g)):=
  physical_approx_observable_tendsto A hg (fun _=>physicalSectorGraphMass) (fun _=>sector_graph_mass_bounds)
    (fun _=>sector_graph_mass_difference_Young)

theorem physical_approx_kinetic_tendsto {q:ℕ}{g:∀ n,PhysicalSectorGraph ι q n}
    (A:PhysicalGraphApproximation g)(hg:Summable (fun n=>physicalSectorGraphNormSq (g n))):
    Tendsto (fun m=>physicalFockGraphKinetic (A.graph m)) atTop (𝓝 (physicalFockGraphKinetic g)):=
  physical_approx_observable_tendsto A hg (fun _=>physicalSectorGraphKinetic) (fun _=>sector_graph_kinetic_bounds)
    (fun _=>sector_graph_kinetic_difference_Young)

end NeutralFrohlichFock
