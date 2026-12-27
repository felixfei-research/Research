import FrohlichActualClusterPermJet
/-! The electron derivatives retain the exact orthogonality of the
physical partitions. Support closure (rather than only nonzero
wavefunction values) is essential for the kinetic norm. -/
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q a b:ℕ}

theorem cluster_jet_support_bound {I:Type*}[Fintype I][DecidableEq I]{q n:ℕ}
    (F:PhysicalSectorTest I q n)(R:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)
    (p:PhysicalJointSpace I n)(i:I)(l:Fin 3)(h:F.jet (i,l) p≠0):‖p‖≤R:=by
  have hp:p∈Function.support (fderiv ℝ F.value):=by
    intro hz;apply h;unfold PhysicalSectorTest.jet;rw [hz,ContinuousLinearMap.zero_apply]
  have hp':p∈tsupport F.value:=support_fderiv_subset ℝ hp
  exact (closure_minimal hR (isClosed_le continuous_norm continuous_const)) hp'

theorem cluster_labeled_jet_support (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(i:ι⊕κ)(l:Fin 3)
    (h:clusterLabeledJet F G z p s i l≠0):
    (∀i:ι,‖p.1 (Sum.inl i)‖≤R)∧(∀j:κ,‖p.1 (Sum.inr j)-z‖≤S)∧
    (∀i:Fin a,‖p.2 (Fin.castAdd b i)‖≤R)∧(∀j:Fin b,‖p.2 (Fin.natAdd a j)-z‖≤S):=by
  have hL:‖clusterLeftPoint p‖≤R:=by
    cases i with
    | inl i=>
      apply cluster_jet_support_bound F R hR _ i l
      intro hz;apply h;simp [clusterLabeledJet,hz]
    | inr i=>
      apply hR
      intro hz;apply h;simp [clusterLabeledJet,hz]
  have hR':‖clusterRightPoint z p‖≤S:=by
    cases i with
    | inl i=>
      apply hS
      intro hz;apply h;simp [clusterLabeledJet,hz]
    | inr i=>
      apply cluster_jet_support_bound G S hS _ i l
      intro hz;apply h;simp [clusterLabeledJet,hz]
  exact ⟨fun i=>(norm_le_pi_norm (clusterLeftPoint p).1 i).trans ((le_max_left _ _).trans hL),
    fun j=>(norm_le_pi_norm (clusterRightPoint z p).1 j).trans ((le_max_left _ _).trans hR'),
    fun i=>(norm_le_pi_norm (clusterLeftPoint p).2 i).trans ((le_max_right _ _).trans hL),
    fun j=>(norm_le_pi_norm (clusterRightPoint z p).2 j).trans ((le_max_right _ _).trans hR')⟩

theorem cluster_term_jet_different_block_zero (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)
    (g h:ClusterPermGroup ι κ a b)(i:ι⊕κ)(l:Fin 3)(hh:h∉clusterBlocks ι κ a b):
    clusterTermJet F G z p s g i l=0∨clusterTermJet F G z p s (g*h) i l=0:=by
  by_contra! hz
  let u:=physicalJointPerm g.1 g.2 p
  let t:=s∘g.1
  have H1:clusterLabeledJet F G z u t (g.1.symm i) l≠0:=by
    intro h0;apply hz.1;unfold clusterTermJet;rw [h0,mul_zero]
  have H2:clusterLabeledJet F G z (physicalJointPerm h.1 h.2 u) (t∘h.1) ((g*h).1.symm i) l≠0:=by
    intro h0;apply hz.2;unfold clusterTermJet
    change clusterSign (g.1*h.1)*clusterLabeledJet F G z (physicalJointPerm h.1 h.2 u) (t∘h.1) ((g*h).1.symm i) l=0
    rw [h0,mul_zero]
  obtain ⟨L,R',A,B⟩:=cluster_labeled_jet_support F G z R S hR hS _ _ _ _ H1
  obtain ⟨L',R'',A',B'⟩:=cluster_labeled_jet_support F G z R S hR hS _ _ _ _ H2
  have hD:=cluster_balls_disjoint z R S hd
  obtain ⟨σ,τ,hE⟩:=cluster_block_perm_of_disjoint _ _ hD u.1 h.1 L R' L' R''
  let e:Fin a⊕Fin b≃Fin (a+b):=finSumFinEquiv
  let π:Equiv.Perm (Fin a⊕Fin b):=e.trans (h.2.trans e.symm)
  let Y:Fin a⊕Fin b→PhysSpace:=u.2∘e
  have hA(i:Fin a):Y (Sum.inl i)∈{x:PhysSpace|‖x‖≤R}:=by
    simpa [Y,e,finSumFinEquiv_apply_left] using A i
  have hB(j:Fin b):Y (Sum.inr j)∈{x:PhysSpace|‖x-z‖≤S}:=by
    simpa [Y,e,finSumFinEquiv_apply_right] using B j
  have hA'(i:Fin a):Y (π (Sum.inl i))∈{x:PhysSpace|‖x‖≤R}:=by
    simpa [Y,π,e,physicalJointPerm,finSumFinEquiv_apply_left] using A' i
  have hB'(j:Fin b):Y (π (Sum.inr j))∈{x:PhysSpace|‖x-z‖≤S}:=by
    simpa [Y,π,e,physicalJointPerm,finSumFinEquiv_apply_right] using B' j
  obtain ⟨η,ξ,hP⟩:=cluster_block_perm_of_disjoint _ _ hD Y π hA hB hA' hB'
  have hP':h.2=clusterPhononBlock η ξ:=by
    apply Equiv.ext
    intro i
    have H:=congrArg (fun e' : Equiv.Perm (Fin a⊕Fin b)=>e (e' (e.symm i))) hP
    simpa [π,e,clusterPhononBlock] using H
  apply hh
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,σ,τ,η,ξ,Prod.ext hE hP'⟩

theorem actual_cluster_wave_jet_pointwise_mass (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(i:ι⊕κ)(l:Fin 3):
    ‖(actualClusterSectorTest F G z).jet (i,l) p s‖^2=((clusterBlocks ι κ a b).card:ℝ)*
      ∑g:ClusterPermGroup ι κ a b,‖clusterLabeledJet F G z (physicalJointPerm g.1 g.2 p) (s∘g.1) (g.1.symm i) l‖^2:=by
  have H:=cluster_orbit_normSq (clusterBlocks ι κ a b) (fun g=>clusterTermJet F G z p s g i l)
    (fun g h hh=>cluster_term_jet_same_block F G z p s g h i l hh)
    (fun g h hh=>cluster_term_jet_different_block_zero F G z R S hR hS hd p s g h i l hh)
  rw [actual_cluster_wave_jet_sum,H]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  change ‖clusterSign g.1*clusterLabeledJet F G z (physicalJointPerm g.1 g.2 p) (s∘g.1) (g.1.symm i) l‖^2=_
  rw [norm_mul,cluster_sign_norm,one_mul]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_wave_jet_pointwise_mass
