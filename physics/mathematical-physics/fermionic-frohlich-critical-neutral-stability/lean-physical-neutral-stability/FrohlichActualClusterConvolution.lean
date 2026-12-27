import FrohlichActualClusterFockSector
/-! Exact finite convolution of arbitrary compact localized Fock
inputs. The total mass and phonon number are obtained by a full
bijection of the partitions with the two original cutoffs. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

theorem cluster_finite_convolution_weighted (K L:ℕ)(f g:ℕ→ℝ)(w:ℕ→ℕ→ℝ)
    (hf:∀n,K≤n→f n=0)(hg:∀n,L≤n→g n=0):
    (∑k∈Finset.range (K+L),∑t:Fin (k+1),w t.val (k-t.val)*f t.val*g (k-t.val))=
      ∑a∈Finset.range K,∑b∈Finset.range L,w a b*f a*g b:=by
  let P:Finset (Σk:ℕ,Fin (k+1)):=(Finset.range (K+L)).sigma (fun k=>Finset.univ)
  let Q:=P.filter (fun t=>t.2.val<K∧t.1-t.2.val<L)
  let R:Finset (ℕ×ℕ):=(Finset.range K) ×ˢ (Finset.range L)
  let W:((k:ℕ)× Fin (k+1))→ℝ:=fun t=>w t.2.val (t.1-t.2.val)*f t.2.val*g (t.1-t.2.val)
  have hQ:(∑t∈Q,W t)=∑t∈P,W t:=by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht hnot
    have h:¬(t.2.val<K∧t.1-t.2.val<L):=fun h=>hnot (Finset.mem_filter.mpr ⟨ht,h⟩)
    by_cases h₁:K≤t.2.val
    · simp [W,hf _ h₁]
    · have h₂:L≤t.1-t.2.val:=by omega
      simp [W,hg _ h₂]
  have hB:(∑t∈Q,W t)=∑u∈R,w u.1 u.2*f u.1*g u.2:=by
    let φ:((k:ℕ)× Fin (k+1))→ℕ×ℕ:=fun t=>(t.2.val,t.1-t.2.val)
    let ψ:ℕ×ℕ→((k:ℕ)× Fin (k+1)):=fun u=>⟨u.1+u.2,⟨u.1,by omega⟩⟩
    apply Finset.sum_bij' (fun t _=>φ t) (fun u _=>ψ u)
    · intro t ht
      obtain ⟨_,ha,hb⟩:=Finset.mem_filter.mp ht
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,Finset.mem_range.mpr hb⟩
    · intro u hu
      obtain ⟨ha,hb⟩:=Finset.mem_product.mp hu
      have ha':=Finset.mem_range.mp ha
      have hb':=Finset.mem_range.mp hb
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp [ψ];omega),Finset.mem_univ _⟩,?_⟩
      simp [ψ,ha',hb']
    · intro t ht
      rcases t with ⟨k,⟨a,ha⟩⟩
      have he:a+(k-a)=k:=by omega
      change (⟨a+(k-a),⟨a,_⟩⟩:(k:ℕ)× Fin (k+1))=⟨k,⟨a,ha⟩⟩
      apply Sigma.ext he
      exact (Fin.heq_ext_iff (congrArg (fun n=>n+1) he)).2 rfl
    · intro u hu
      rcases u with ⟨a,b⟩
      simp [φ,ψ]
    · intro t ht;rfl
  rw [Finset.sum_sigma' (Finset.range (K+L)) (fun k=>Finset.univ) (fun k (t:Fin (k+1))=>w t.val (k-t.val)*f t.val*g (k-t.val)),←Finset.sum_product' (Finset.range K) (Finset.range L)]
  change (∑t∈P,W t)=_
  exact hQ.symm.trans hB

variable {ι κ:Type*}[Fintype ι][DecidableEq ι][Fintype κ][DecidableEq κ]
variable {q:ℕ}

theorem cluster_truncate_support_bound (K:ℕ)(F:∀n,PhysicalSectorTest ι q n)
    (R:ℝ)(hR:∀n<K,∀p∈Function.support (F n).value,‖p‖≤R):
    ∀n,∀p∈Function.support (truncatePhysicalSectorTest K F n).value,‖p‖≤R:=by
  intro n p hp
  by_cases hn:n<K
  · exact hR n hn p (by simpa [truncatePhysicalSectorTest,hn] using hp)
  · exfalso
    simpa [truncatePhysicalSectorTest,hn,zeroPhysicalSectorTest] using hp

theorem cluster_truncate_test_mass_zero (K:ℕ)(F:∀n,PhysicalSectorTest ι q n)(n:ℕ)(hn:K≤n):
    ‖(truncatePhysicalSectorTest K F n).graph.1‖^2=0:=by
  rw [truncatePhysicalSectorTest,if_neg (not_lt.mpr hn),zero_physical_sector_test_graph]
  simp

def actualClusterFiniteFockTest (K L:ℕ)(F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(k:ℕ):PhysicalSectorTest (ι⊕κ) q k:=
  actualClusterFockSectorTest (truncatePhysicalSectorTest K F) (truncatePhysicalSectorTest L G) z k

theorem actual_cluster_finite_fock_mass_and_number (K L:ℕ)
    (F:∀n,PhysicalSectorTest ι q n)(G:∀n,PhysicalSectorTest κ q n)
    (z:PhysSpace)(R S:ℝ)(hR:∀n<K,∀p∈Function.support (F n).value,‖p‖≤R)
    (hS:∀n<L,∀p∈Function.support (G n).value,‖p‖≤S)(hd:0<‖z‖-R-S):
    let f:=fun n=>‖(F n).graph.1‖^2
    let g:=fun n=>‖(G n).graph.1‖^2
    let m:=fun k=>‖(actualClusterFiniteFockTest K L F G z k).graph.1‖^2
    (∑k∈Finset.range (K+L),m k)=(∑a∈Finset.range K,f a)*(∑b∈Finset.range L,g b)∧
    (∑k∈Finset.range (K+L),(k:ℝ)*m k)=
      (∑a∈Finset.range K,(a:ℝ)*f a)*(∑b∈Finset.range L,g b)+
      (∑a∈Finset.range K,f a)*(∑b∈Finset.range L,(b:ℝ)*g b):=by
  intro f g m
  let f':ℕ→ℝ:=fun n=>‖(truncatePhysicalSectorTest K F n).graph.1‖^2
  let g':ℕ→ℝ:=fun n=>‖(truncatePhysicalSectorTest L G n).graph.1‖^2
  have hm(k:ℕ):m k=∑t:Fin (k+1),f' t.val*g' (k-t.val):=
    actual_cluster_fock_sector_mass _ _ z R S (cluster_truncate_support_bound K F R hR) (cluster_truncate_support_bound L G S hS) hd k
  have hf(n:ℕ)(hn:n<K):f' n=f n:=by simp [f',f,truncatePhysicalSectorTest,hn]
  have hg(n:ℕ)(hn:n<L):g' n=g n:=by simp [g',g,truncatePhysicalSectorTest,hn]
  constructor
  · simp_rw [hm]
    have H:=cluster_finite_convolution_weighted K L f' g' (fun _ _=>1)
      (cluster_truncate_test_mass_zero K F) (cluster_truncate_test_mass_zero L G)
    simp only [one_mul] at H
    rw [H,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mul_sum,hf a (Finset.mem_range.mp ha)]
    apply Finset.sum_congr rfl
    intro b hb
    rw [hg b (Finset.mem_range.mp hb)]
  · have Hm:(∑k∈Finset.range (K+L),(k:ℝ)*m k)=∑k∈Finset.range (K+L),∑t:Fin (k+1),(k:ℝ)*(f' t.val*g' (k-t.val)):=by simp_rw [hm,Finset.mul_sum]
    rw [Hm]
    have H:=cluster_finite_convolution_weighted K L f' g' (fun a b=>(a:ℝ)+b)
      (cluster_truncate_test_mass_zero K F) (cluster_truncate_test_mass_zero L G)
    have H1:(∑k∈Finset.range (K+L),∑t:Fin (k+1),(k:ℝ)*(f' t.val*g' (k-t.val)))=
        ∑k∈Finset.range (K+L),∑t:Fin (k+1),((t.val:ℝ)+(↑(k-t.val):ℝ))*f' t.val*g' (k-t.val):=by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro t _
      have Hk:(t.val:ℝ)+(↑(k-t.val):ℝ)=(k:ℝ):=by exact_mod_cast (Nat.add_sub_of_le (Nat.le_of_lt_succ t.isLt))
      rw [Hk]
      ring
    rw [H1,H]
    simp_rw [add_mul,Finset.sum_add_distrib]
    simp_rw [Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum,hf a (Finset.mem_range.mp ha)]
      apply Finset.sum_congr rfl
      intro b hb
      rw [hg b (Finset.mem_range.mp hb)]
    · apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum,hf a (Finset.mem_range.mp ha)]
      apply Finset.sum_congr rfl
      intro b hb
      rw [hg b (Finset.mem_range.mp hb)]
      ring

end NeutralFrohlichFock
#print axioms NeutralFrohlichFock.cluster_finite_convolution_weighted
#print axioms NeutralFrohlichFock.actual_cluster_finite_fock_mass_and_number
