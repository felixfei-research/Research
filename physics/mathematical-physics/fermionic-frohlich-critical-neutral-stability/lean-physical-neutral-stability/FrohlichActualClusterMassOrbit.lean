import FrohlichActualClusterStabilizer
import FrohlichActualClusterCompact
import FrohlichActualClusterSeparation

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q a b:ℕ}

abbrev ClusterPermGroup (ι κ:Type*)[Fintype ι][Fintype κ](a b:ℕ):=
  Equiv.Perm (ι⊕κ) × Equiv.Perm (Fin (a+b))

def clusterPhononBlock (η:Equiv.Perm (Fin a))(ξ:Equiv.Perm (Fin b)):Equiv.Perm (Fin (a+b)):=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr η ξ).trans finSumFinEquiv)

theorem cluster_phonon_left (η:Equiv.Perm (Fin a))(ξ:Equiv.Perm (Fin b))(i:Fin a):
    clusterPhononBlock η ξ (Fin.castAdd b i)=Fin.castAdd b (η i):=by
  simp [clusterPhononBlock,finSumFinEquiv_apply_left]

theorem cluster_phonon_right (η:Equiv.Perm (Fin a))(ξ:Equiv.Perm (Fin b))(j:Fin b):
    clusterPhononBlock η ξ (Fin.natAdd a j)=Fin.natAdd a (ξ j):=by
  simp [clusterPhononBlock,finSumFinEquiv_apply_right]

def clusterBlocks (ι κ:Type*)[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ](a b:ℕ):Finset (ClusterPermGroup ι κ a b):=
  Finset.univ.filter (fun g=>∃σ:Equiv.Perm ι,∃τ:Equiv.Perm κ,∃η:Equiv.Perm (Fin a),∃ξ:Equiv.Perm (Fin b),
    g=(Equiv.sumCongr σ τ,clusterPhononBlock η ξ))

theorem cluster_blocks_pos:0<(clusterBlocks ι κ a b).card:=by
  apply Finset.card_pos.mpr
  refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,1,1,1,1,?_⟩⟩
  ext i <;> simp [clusterPhononBlock]

theorem cluster_sign_sq {I:Type*}[Fintype I][DecidableEq I](π:Equiv.Perm I):clusterSign π*clusterSign π=1:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with H|H <;> simp [clusterSign,H]

theorem cluster_sign_norm {I:Type*}[Fintype I][DecidableEq I](π:Equiv.Perm I):‖clusterSign π‖=1:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with H|H <;> simp [clusterSign,H]

theorem actual_cluster_labeled_block
    (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)
    (σ:Equiv.Perm ι)(τ:Equiv.Perm κ)(η:Equiv.Perm (Fin a))(ξ:Equiv.Perm (Fin b)):
    actualClusterLabeled F G z (physicalJointPerm (Equiv.sumCongr σ τ) (clusterPhononBlock η ξ) p)
      (s∘Equiv.sumCongr σ τ)=clusterSign (Equiv.sumCongr σ τ)*actualClusterLabeled F G z p s:=by
  have hL:clusterLeftPoint (physicalJointPerm (Equiv.sumCongr σ τ) (clusterPhononBlock η ξ) p)=
      ((clusterLeftPoint p).1∘σ,(clusterLeftPoint p).2∘η):=by
    apply Prod.ext
    · rfl
    · funext i;change p.2 (clusterPhononBlock η ξ (Fin.castAdd b i))=_
      rw [cluster_phonon_left]
      rfl
  have hR:clusterRightPoint z (physicalJointPerm (Equiv.sumCongr σ τ) (clusterPhononBlock η ξ) p)=
      ((clusterRightPoint z p).1∘τ,(clusterRightPoint z p).2∘ξ):=by
    apply Prod.ext
    · rfl
    · funext i;change p.2 (clusterPhononBlock η ξ (Fin.natAdd a i))-z=_
      rw [cluster_phonon_right]
      rfl
  have hFL:=congrArg (fun v:ComplexSpinTensor ι q=>v ((s∘Sum.inl)∘σ))
    (F.bosonic ((clusterLeftPoint p).1∘σ) η (clusterLeftPoint p).2)
  have hGR:=congrArg (fun v:ComplexSpinTensor κ q=>v ((s∘Sum.inr)∘τ))
    (G.bosonic ((clusterRightPoint z p).1∘τ) ξ (clusterRightPoint z p).2)
  change F.value ((clusterLeftPoint p).1∘σ,(clusterLeftPoint p).2∘η) ((s∘Sum.inl)∘σ)=_ at hFL
  change G.value ((clusterRightPoint z p).1∘τ,(clusterRightPoint z p).2∘ξ) ((s∘Sum.inr)∘τ)=_ at hGR
  dsimp only at hFL hGR
  unfold actualClusterLabeled
  rw [hL,hR]
  change (F.value _ ((s∘Sum.inl)∘σ))*(G.value _ ((s∘Sum.inr)∘τ))=_
  rw [hFL,hGR,actual_fermion_all_perm F.value F.fermionic,actual_fermion_all_perm G.value G.fermionic,cluster_sign_block]
  ring

def clusterTerm (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(g:ClusterPermGroup ι κ a b):ℂ:=
  clusterSign g.1*actualClusterLabeled F G z (physicalJointPerm g.1 g.2 p) (s∘g.1)

theorem cluster_term_same_block (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)(g h:ClusterPermGroup ι κ a b)
    (hh:h∈clusterBlocks ι κ a b):
    clusterTerm F G z p s (g*h)=clusterTerm F G z p s g:=by
  obtain ⟨_,σ,τ,η,ξ,rfl⟩:=Finset.mem_filter.mp hh
  unfold clusterTerm
  change clusterSign (g.1*Equiv.sumCongr σ τ)*
    actualClusterLabeled F G z (physicalJointPerm (Equiv.sumCongr σ τ) (clusterPhononBlock η ξ) (physicalJointPerm g.1 g.2 p))
      ((s∘g.1)∘Equiv.sumCongr σ τ)=_
  rw [actual_cluster_labeled_block,cluster_sign_mul]
  rw [mul_assoc,←mul_assoc (clusterSign (Equiv.sumCongr σ τ)),cluster_sign_sq,one_mul]

theorem cluster_labeled_support (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)
    (h:actualClusterLabeled F G z p s≠0):
    (∀i:ι,‖p.1 (Sum.inl i)‖≤R)∧(∀j:κ,‖p.1 (Sum.inr j)-z‖≤S)∧
    (∀i:Fin a,‖p.2 (Fin.castAdd b i)‖≤R)∧(∀j:Fin b,‖p.2 (Fin.natAdd a j)-z‖≤S):=by
  have hF:clusterLeftPoint p∈Function.support F.value:=by
    intro he;apply h;simp [actualClusterLabeled,he]
  have hG:clusterRightPoint z p∈Function.support G.value:=by
    intro he;apply h;simp [actualClusterLabeled,he]
  have hL:=hR _ hF
  have hR':=hS _ hG
  exact ⟨fun i=>(norm_le_pi_norm (clusterLeftPoint p).1 i).trans ((le_max_left _ _).trans hL),
    fun j=>(norm_le_pi_norm (clusterRightPoint z p).1 j).trans ((le_max_left _ _).trans hR'),
    fun i=>(norm_le_pi_norm (clusterLeftPoint p).2 i).trans ((le_max_right _ _).trans hL),
    fun j=>(norm_le_pi_norm (clusterRightPoint z p).2 j).trans ((le_max_right _ _).trans hR')⟩

theorem cluster_balls_disjoint (z:PhysSpace)(R S:ℝ)(hd:0<‖z‖-R-S):
    Disjoint {x:PhysSpace|‖x‖≤R} {x:PhysSpace|‖x-z‖≤S}:=by
  rw [Set.disjoint_left]
  intro x hx hy
  have H:‖z‖≤‖x‖+‖x-z‖:=by
    calc
      ‖z‖=‖x-(x-z)‖:=by rw [sub_sub_cancel]
      _≤_:=norm_sub_le _ _
  change ‖x‖≤R at hx
  change ‖x-z‖≤S at hy
  linarith

theorem cluster_term_different_block_zero (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q)
    (g h:ClusterPermGroup ι κ a b)(hh:h∉clusterBlocks ι κ a b):
    clusterTerm F G z p s g=0∨clusterTerm F G z p s (g*h)=0:=by
  by_contra! hz
  let u:=physicalJointPerm g.1 g.2 p
  let t:=s∘g.1
  have H1:actualClusterLabeled F G z u t≠0:=by
    intro h0;apply hz.1;unfold clusterTerm;rw [h0,mul_zero]
  have H2:actualClusterLabeled F G z (physicalJointPerm h.1 h.2 u) (t∘h.1)≠0:=by
    intro h0;apply hz.2;unfold clusterTerm
    change clusterSign (g.1*h.1)*actualClusterLabeled F G z (physicalJointPerm h.1 h.2 u) (t∘h.1)=0
    rw [h0,mul_zero]
  obtain ⟨L,R',A,B⟩:=cluster_labeled_support F G z R S hR hS _ _ H1
  obtain ⟨L',R'',A',B'⟩:=cluster_labeled_support F G z R S hR hS _ _ H2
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

theorem actual_cluster_wave_pointwise_mass (F:PhysicalSectorTest ι q a)(G:PhysicalSectorTest κ q b)(z:PhysSpace)
    (R S:ℝ)(hR:∀p∈Function.support F.value,‖p‖≤R)(hS:∀p∈Function.support G.value,‖p‖≤S)
    (hd:0<‖z‖-R-S)(p:PhysicalJointSpace (ι⊕κ) (a+b))(s:(ι⊕κ)→Fin q):
    ‖actualClusterWave F G z p s‖^2=((clusterBlocks ι κ a b).card:ℝ)*
      ∑g:ClusterPermGroup ι κ a b,‖actualClusterLabeled F G z (physicalJointPerm g.1 g.2 p) (s∘g.1)‖^2:=by
  have H:=cluster_orbit_normSq (clusterBlocks ι κ a b) (clusterTerm F G z p s)
    (cluster_term_same_block F G z p s) (cluster_term_different_block_zero F G z R S hR hS hd p s)
  rw [actual_cluster_wave_apply]
  change ‖∑π:Equiv.Perm (ι⊕κ),∑τ:Equiv.Perm (Fin (a+b)),clusterTerm F G z p s (π,τ)‖^2=_
  rw [←Fintype.sum_prod_type (fun g:ClusterPermGroup ι κ a b=>clusterTerm F G z p s g)]
  rw [H]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [clusterTerm,norm_mul,cluster_sign_norm,one_mul]

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.actual_cluster_labeled_block
#print axioms NeutralFrohlichFock.cluster_term_different_block_zero
#print axioms NeutralFrohlichFock.actual_cluster_wave_pointwise_mass
