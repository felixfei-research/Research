import LondonActualCutoffDipoleReadout
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S]
variable {I:Type*} [Fintype I]

def londonSiteLine (x:S→E)(i:S)(v:E)(t:ℝ):S→E:=
  Function.update x i (x i+t•v)

def londonSiteSlope (F:(S→E)→ℝ)(x:S→E)(i:S)(v:E):ℝ:=
  deriv (fun t:ℝ=>F (londonSiteLine x i v t)) 0

lemma london_site_line_reflection (x:S→E)(i k:S)(v:E)(t:ℝ):
    londonSiteLine (londonSiteReflection k x) i v t=
      londonSiteReflection k (londonSiteLine x i v (if i=k then -t else t)):=by
  funext j
  by_cases hj:j=i
  · subst j
    unfold londonSiteLine
    rw [Function.update_self,actual_london_site_reflection_apply,actual_london_site_reflection_apply,Function.update_self]
    by_cases h:i=k
    · simp [h,add_comm]
    · simp [h]
  · unfold londonSiteLine
    rw [Function.update_of_ne hj,actual_london_site_reflection_apply,actual_london_site_reflection_apply,Function.update_of_ne hj]

/-- Actual derivative of the reflected physical site line. This is
unconditional on differentiability: Lean's true scalar derivative
transforms under the invertible sign reflection. -/
lemma london_site_slope_reflection (F:(S→E)→ℝ)(k:S)(ε:ℝ)
    (hF:∀x,F (londonSiteReflection k x)=ε*F x)
    (x:S→E)(i:S)(v:E):
    londonSiteSlope F (londonSiteReflection k x) i v=
      ε*(if i=k then (-1:ℝ) else 1)*londonSiteSlope F x i v:=by
  unfold londonSiteSlope
  simp_rw [london_site_line_reflection,hF]
  rw [deriv_const_mul_field]
  by_cases h:i=k
  · simp only [h,if_true]
    rw [deriv_comp_neg (fun t:ℝ=>F (londonSiteLine x k v t))]
    simp
  · simp [h]

def londonOneBodyBilinearDensity (b:I→E)(F H:(S→E)→ℝ)(x:S→E):ℝ:=
  (1/2:ℝ)*(∑i:S,((∑j:I,londonSiteSlope F x i (b j)*londonSiteSlope H x i (b j))+
    (1-2*‖x i‖⁻¹)*F x*H x))

def londonOneBodyForm (b:I→E)(F:(S→E)→ℝ):ℝ:=
  ∫x:S→E,londonOneBodyBilinearDensity b F F x ∂Measure.pi (fun _:S=>μ)

/-- Genuine kinetic and local Coulomb form cross terms are zero
between waves with opposite parity at one site. The Cartesian
directional slopes are actually differentiated along the physical
site lines, not supplied as separate abstract data. -/
theorem actual_london_opposite_parity_one_body_form (b:I→E)
    (F H:(S→E)→ℝ)(k:S)(ε δ:ℝ)(hεδ:ε*δ= -1)
    (hF:∀x,F (londonSiteReflection k x)=ε*F x)
    (hH:∀x,H (londonSiteReflection k x)=δ*H x):
    (∫x:S→E,londonOneBodyBilinearDensity b F H x ∂Measure.pi (fun _:S=>μ))=0:=by
  apply actual_london_site_odd_integral μ k
  intro x
  unfold londonOneBodyBilinearDensity
  have hSl:∀i:S,∀v:E,
      londonSiteSlope F (londonSiteReflection k x) i v*londonSiteSlope H (londonSiteReflection k x) i v=
        -(londonSiteSlope F x i v*londonSiteSlope H x i v):=by
    intro i v
    rw [london_site_slope_reflection F k ε hF,london_site_slope_reflection H k δ hH]
    by_cases h:i=k
    · subst i
      simp only [if_true]
      calc
        _=(ε*δ)*(londonSiteSlope F x k v*londonSiteSlope H x k v):=by ring
        _=_:=by rw [hεδ,neg_one_mul]
    · simp only [h,if_false,mul_one]
      calc
        _=(ε*δ)*(londonSiteSlope F x i v*londonSiteSlope H x i v):=by ring
        _=_:=by rw [hεδ,neg_one_mul]
  have hNorm:∀i:S,‖londonSiteReflection k x i‖=‖x i‖:=by intro i; rw [actual_london_site_reflection_apply]; split_ifs <;> simp
  simp_rw [hSl,hNorm,hF,hH,Finset.sum_neg_distrib]
  have hEq:∀i:S,(1-2*‖x i‖⁻¹)*(ε*F x)*(δ*H x)= -((1-2*‖x i‖⁻¹)*F x*H x):=by
    intro i
    calc
      _=(ε*δ)*((1-2*‖x i‖⁻¹)*F x*H x):=by ring
      _=_:=by rw [hεδ,neg_one_mul]
  simp_rw [hEq,←neg_add,Finset.sum_neg_distrib]
  ring

theorem actual_london_ground_pair_one_body_form_orthogonal (b:I→E)
    (φ:S→E→ℝ)(he:∀i x,φ i (-x)=φ i x)
    (ψ:E→E→ℝ)(hψL:∀x z,ψ (-x) z= -ψ x z)(hψR:∀x z,ψ x (-z)= -ψ x z)
    (i j:S)(hij:i≠j):
    (∫x:S→E,londonOneBodyBilinearDensity b (londonGroundProduct φ) (londonPairOrbitalProduct φ ψ i j) x ∂Measure.pi (fun _:S=>μ))=0:=by
  apply actual_london_opposite_parity_one_body_form μ b _ _ i 1 (-1) (by norm_num)
  · intro x; rw [actual_london_ground_reflection φ he,one_mul]
  · intro x; rw [actual_london_pair_reflection φ he ψ hψL hψR i j i hij,if_pos (Or.inl rfl),neg_one_mul]

theorem actual_london_distinct_pair_one_body_form_orthogonal (b:I→E)
    (φ:S→E→ℝ)(he:∀i x,φ i (-x)=φ i x)
    (ψ η:E→E→ℝ)(hψL:∀x z,ψ (-x) z= -ψ x z)(hψR:∀x z,ψ x (-z)= -ψ x z)
    (hηL:∀x z,η (-x) z= -η x z)(hηR:∀x z,η x (-z)= -η x z)
    (i j a d:S)(hij:i≠j)(had:a≠d)(hd:({i,j}:Finset S)≠{a,d}):
    (∫x:S→E,londonOneBodyBilinearDensity b (londonPairOrbitalProduct φ ψ i j) (londonPairOrbitalProduct φ η a d) x ∂Measure.pi (fun _:S=>μ))=0:=by
  classical
  have H:∃k:S,((i=k∨j=k)∧a≠k∧d≠k)∨((a=k∨d=k)∧i≠k∧j≠k):=by
    by_contra HH
    push_neg at HH
    apply hd
    ext k
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have h:=HH k
    tauto
  obtain ⟨k,Hk⟩:=H
  rcases Hk with ⟨h,ha,hb⟩|⟨h,hi,hj⟩
  · apply actual_london_opposite_parity_one_body_form μ b _ _ k (-1) 1 (by norm_num)
    · intro x; rw [actual_london_pair_reflection φ he ψ hψL hψR i j k hij,if_pos h,neg_one_mul]
    · intro x; rw [actual_london_pair_reflection φ he η hηL hηR a d k had,if_neg (not_or.mpr ⟨ha,hb⟩),one_mul]
  · apply actual_london_opposite_parity_one_body_form μ b _ _ k 1 (-1) (by norm_num)
    · intro x; rw [actual_london_pair_reflection φ he ψ hψL hψR i j k hij,if_neg (not_or.mpr ⟨hi,hj⟩),one_mul]
    · intro x; rw [actual_london_pair_reflection φ he η hηL hηR a d k had,if_pos h,neg_one_mul]

#print axioms actual_london_opposite_parity_one_body_form
#print axioms actual_london_ground_pair_one_body_form_orthogonal
#print axioms actual_london_distinct_pair_one_body_form_orthogonal
end
end LondonLower
