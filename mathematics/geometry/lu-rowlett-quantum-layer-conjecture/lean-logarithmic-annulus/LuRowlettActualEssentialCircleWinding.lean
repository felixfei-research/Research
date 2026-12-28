import LuRowlettActualWindingGrid
open Set Filter Metric Real Complex
open scoped Topology InnerProductSpace BigOperators
namespace LuRowlettLogPotential
noncomputable section

theorem unitCircleNoContinuousContraction (G:ℝ×ℝ→ℂ)
    (hG:ContinuousOn G (Icc (0:ℝ) 1×ˢ Icc (0:ℝ) 1))
    (hu:∀ p∈Icc (0:ℝ) 1×ˢ Icc (0:ℝ) 1,‖G p‖=1)
    (hbase:∀ t∈Icc (0:ℝ) 1,G (0,t)=1)
    (hloop:∀ t∈Icc (0:ℝ) 1,G (1,t)=unitWindingCircle t)
    (hleft:∀ s∈Icc (0:ℝ) 1,G (s,0)=1)
    (hright:∀ s∈Icc (0:ℝ) 1,G (s,1)=1):False:=by
  have hK:IsCompact (Icc (0:ℝ) 1×ˢ Icc (0:ℝ) 1):=isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ,hδ,hmod⟩:=Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hG) 1 zero_lt_one
  obtain ⟨n,hn⟩:=exists_nat_gt (max (2:ℝ) δ⁻¹)
  have hn2:2≤n:=by
    have h:2<(n:ℝ):=(le_max_left _ _).trans_lt hn
    have hn':2<n:=by exact_mod_cast h
    exact hn'.le
  have hnp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hinv:1/(n:ℝ)<δ:=by
    have h:= (le_max_right (2:ℝ) δ⁻¹).trans_lt hn
    have h1:1<(n:ℝ)*δ:=(div_lt_iff₀ hδ).mp (by simpa only [one_div] using h)
    exact (div_lt_iff₀ hnp).mpr (by linarith [mul_comm δ (n:ℝ)])
  let q:=fun i:ℕ=>(i:ℝ)/(n:ℝ)
  have hq:∀ i≤n,q i∈Icc (0:ℝ) 1:=by
    intro i hi
    refine ⟨by dsimp [q];positivity,?_⟩
    exact (div_le_iff₀ hnp).2 (by rw [one_mul];exact_mod_cast hi)
  have hq0:q 0=0:=by simp [q]
  have hqn:q n=1:=by dsimp [q];exact div_self hnp.ne'
  have hstep:∀ j,dist (q (j+1)) (q j)=1/(n:ℝ):=by
    intro j
    rw [Real.dist_eq]
    have he:q (j+1)-q j=1/(n:ℝ):=by unfold q;push_cast;ring
    rw [he,abs_of_nonneg (by positivity)]
  let g:=fun i j=>G (q i,q j)
  apply windingGridContradiction g n hn2
  · intro i hi j hj
    exact hu _ ⟨hq i hi,hq j hj⟩
  · intro i hi j hj
    have hdist:dist (q i,q (j+1)) (q i,q j)<δ:=by
      rw [Prod.dist_eq,dist_self,hstep,max_eq_right (by positivity)]
      exact hinv
    exact hmod _ ⟨hq i hi,hq _ hj⟩ _ ⟨hq i hi,hq _ hj.le⟩ hdist
  · intro i hi j hj
    have hdist:dist (q (i+1),q j) (q i,q j)<δ:=by
      rw [Prod.dist_eq,dist_self,hstep,max_eq_left (by positivity)]
      exact hinv
    exact hmod _ ⟨hq _ hi,hq j hj⟩ _ ⟨hq i hi.le,hq j hj⟩ hdist
  · intro j hj;change G (q 0,q j)=_;rw [hq0];exact hbase _ (hq j hj)
  · intro j hj;change G (q n,q j)=_;rw [hqn];exact hloop _ (hq j hj)
  · intro i hi;change G (q i,q 0)=_;rw [hq0];exact hleft _ (hq i hi)
  · intro i hi;change G (q i,q n)=_;rw [hqn];exact hright _ (hq i hi)

def normalizeCircle (z:ℂ):ℂ:=z/(‖z‖:ℂ)

theorem normalizeCircleNorm (z:ℂ) (hz:z≠0):‖normalizeCircle z‖=1:=by
  unfold normalizeCircle
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]

theorem normalizeCirclePositive (r:ℝ) (hr:0<r) (t:ℝ):
    normalizeCircle ((r:ℂ)*unitWindingCircle t)=unitWindingCircle t:=by
  unfold normalizeCircle
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,unitWindingCircleNorm,mul_one]
  have hr':(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp

/-- A punctured-coordinate circle cannot be contracted in any region admitting
its continuous nonzero complex coordinate. This proves the actual winding
obstruction directly by finite cell cancellation, not as an essentiality
premise. -/
theorem puncturedCircleNoContinuousContraction (r:ℝ) (hr:0<r) (G:ℝ×ℝ→ℂ)
    (hG:ContinuousOn G (Icc (0:ℝ) 1×ˢ Icc (0:ℝ) 1))
    (hne:∀ p∈Icc (0:ℝ) 1×ˢ Icc (0:ℝ) 1,G p≠0)
    (hbase:∀ t∈Icc (0:ℝ) 1,G (0,t)=(r:ℂ))
    (hloop:∀ t∈Icc (0:ℝ) 1,G (1,t)=(r:ℂ)*unitWindingCircle t)
    (hleft:∀ s∈Icc (0:ℝ) 1,G (s,0)=(r:ℂ))
    (hright:∀ s∈Icc (0:ℝ) 1,G (s,1)=(r:ℂ)):False:=by
  let U:=Icc (0:ℝ) 1×ˢ Icc (0:ℝ) 1
  have hC:ContinuousOn (normalizeCircle ∘ G) U:=by
    apply hG.div
    · exact Complex.continuous_ofReal.comp_continuousOn hG.norm
    · intro p hp;exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne p hp))
  have hnorm:normalizeCircle (r:ℂ)=1:=by
    unfold normalizeCircle
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_self (Complex.ofReal_ne_zero.mpr hr.ne')]
  apply unitCircleNoContinuousContraction (normalizeCircle ∘ G) hC
  · exact fun p hp=>normalizeCircleNorm _ (hne p hp)
  · intro t ht;change normalizeCircle (G (0,t))=_;rw [hbase t ht,hnorm]
  · intro t ht;change normalizeCircle (G (1,t))=_;rw [hloop t ht,normalizeCirclePositive r hr t]
  · intro s hs;change normalizeCircle (G (s,0))=_;rw [hleft s hs,hnorm]
  · intro s hs;change normalizeCircle (G (s,1))=_;rw [hright s hs,hnorm]

#print axioms unitCircleNoContinuousContraction
#print axioms puncturedCircleNoContinuousContraction
end
end LuRowlettLogPotential
