import ASEPFiniteRangeMarkedTruncateIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

theorem asepFiniteRangeMarkedSupNormDominated (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (F G:(asepFiniteRangeMarkedSupClosure D)) (h:∀z,‖F.1 z‖≤(G.1 z).re):
    ‖(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u‖≤2*((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht G).1 u).re:=by
  let P:=asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht
  have h1:((P F).1 u).re≤((P G).1 u).re:=
    asepFiniteRangeMarkedInfiniteMonotone D p hp t ht F G (fun z=>(Complex.re_le_norm _).trans (h z)) u
  have h2:((P (-F)).1 u).re≤((P G).1 u).re:=
    asepFiniteRangeMarkedInfiniteMonotone D p hp t ht (-F) G (fun z=>by
      change (-(F.1 z)).re≤_;rw [Complex.neg_re]
      exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (h z))) u
  rw [map_neg] at h2
  change (-(P F).1 u).re≤_ at h2
  rw [Complex.neg_re] at h2
  have h3:((P ((-Complex.I) • F)).1 u).re≤((P G).1 u).re:=
    asepFiniteRangeMarkedInfiniteMonotone D p hp t ht ((-Complex.I) • F) G (fun z=>by
      change ((-Complex.I)*(F.1 z)).re≤_
      simp [Complex.mul_re]
      exact (Complex.im_le_norm _).trans (h z)) u
  rw [map_smul] at h3
  change ((-Complex.I)*(P F).1 u).re≤_ at h3
  simp [Complex.mul_re] at h3
  have h4:((P (Complex.I • F)).1 u).re≤((P G).1 u).re:=
    asepFiniteRangeMarkedInfiniteMonotone D p hp t ht (Complex.I • F) G (fun z=>by
      change (Complex.I*(F.1 z)).re≤_
      simp [Complex.mul_re]
      exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (h z))) u
  rw [map_smul] at h4
  change (Complex.I*(P F).1 u).re≤_ at h4
  simp [Complex.mul_re] at h4
  have hr:|((P F).1 u).re|≤((P G).1 u).re:=abs_le.mpr ⟨by linarith,h1⟩
  have hi:|((P F).1 u).im|≤((P G).1 u).re:=abs_le.mpr ⟨by linarith,h3⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem asepFiniteRangeMarkedTruncateSemigroupLimit (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (F:(asepFiniteRangeMarkedSupClosure D)):
    Tendsto (fun N:ℕ=>(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedTruncate D (asepFiniteRangeCountBox D N) F)).1 u) atTop
      (𝓝 ((asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u)):=by
  let P:=asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht
  let B:=2*‖F.1‖*Real.exp ((∑i∈D,p i)*t)*(asepFiniteRangeMarkedCountExp D u).re
  have hlim:Tendsto (fun N:ℕ=>B*((2:ℝ)⁻¹)^N) atTop (𝓝 0):=by
    have h:= (tendsto_const_nhds (x:=B)).mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num:|(2:ℝ)⁻¹|<1))
    simpa using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _=>norm_nonneg _) _ hlim
  intro N
  let C:=asepFiniteRangeCountBox D N
  let H:=F-asepFiniteRangeMarkedTruncate D C F
  let G:=((‖F.1‖:ℝ):ℂ) • asepFiniteRangeMarkedCountIndicator D {c|N≤∑i:{z:Site // z∈D},c i}
  have hHG:∀z:ASEPFiniteRangeMarkedState D,‖H.1 z‖≤(G.1 z).re:=by
    intro z
    change ‖F.1 z-(asepFiniteRangeMarkedTruncate D C F).1 z‖≤((‖F.1‖:ℂ)*(asepFiniteRangeMarkedCountIndicator D {c|N≤∑i:{z:Site // z∈D},c i}).1 z).re
    rw [asepFiniteRangeMarkedTruncateApply,asepFiniteRangeMarkedCountIndicatorApply,Complex.re_ofReal_mul]
    by_cases h:z.2∈C
    · rw [if_pos h,sub_self,norm_zero]
      split_ifs <;> simp
    · rw [if_neg h,sub_zero,if_pos (show z.2∈{c:ASEPFiniteRangeCountRegister D|N≤∑i:{z:Site // z∈D},c i} from asepFiniteRangeCountBoxComplementTail D N z.2 h),Complex.one_re,mul_one]
      exact lp.norm_apply_le_norm (by simp) F.1 z
  have h:=asepFiniteRangeMarkedSupNormDominated D p hp t ht u H G hHG
  unfold G at h
  rw [map_smul] at h
  change ‖(P H).1 u‖≤2*((‖F.1‖:ℂ)*(P (asepFiniteRangeMarkedCountIndicator D {c|N≤∑i:{z:Site // z∈D},c i})).1 u).re at h
  rw [Complex.re_ofReal_mul] at h
  unfold H at h
  rw [map_sub] at h
  change ‖(P F).1 u-(P (asepFiniteRangeMarkedTruncate D C F)).1 u‖≤_ at h
  rw [norm_sub_rev] at h
  calc
    _≤2*(‖F.1‖*((P (asepFiniteRangeMarkedCountIndicator D {c|N≤∑i:{z:Site // z∈D},c i})).1 u).re):=h
    _≤2*(‖F.1‖*(Real.exp ((∑i∈D,p i)*t)*((2:ℝ)^N)⁻¹*(asepFiniteRangeMarkedCountExp D u).re)):=by
      gcongr
      exact asepFiniteRangeMarkedCountTailBound D p hp t ht u N
    _=_:=by unfold B;rw [inv_pow];ring

#print axioms asepFiniteRangeMarkedSupNormDominated
#print axioms asepFiniteRangeMarkedTruncateSemigroupLimit
end
end ASEPTwoPin
