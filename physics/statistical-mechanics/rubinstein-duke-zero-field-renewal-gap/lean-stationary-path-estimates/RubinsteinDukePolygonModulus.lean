import RubinsteinDukeNativePolygonal
open Finset
namespace RubinsteinDuke

theorem rd_polygon_near_blocks {m b c i j:ℕ}(hm:0<m)(hi:i<m)(hj:j<m)
    {s t:ℝ}(hs:0≤s)(hs1:s≤1)(ht:0≤t)(ht1:t≤1)
    (h:|((b*m+i:ℕ):ℝ)+s-(((c*m+j:ℕ):ℝ)+t)|<(m:ℝ)):
    b=c ∨ b+1=c ∨ c+1=b:=by
  have hm':0<(m:ℝ):=by exact_mod_cast hm
  have hi':(i:ℝ)+1≤(m:ℝ):=by exact_mod_cast hi
  have hj':(j:ℝ)+1≤(m:ℝ):=by exact_mod_cast hj
  rw [abs_lt] at h
  push_cast at h
  by_contra H
  push_neg at H
  have Hbc:b+2≤c ∨ c+2≤b:=by omega
  rcases Hbc with Hbc|Hcb
  · have HC:(b:ℝ)+2≤(c:ℝ):=by exact_mod_cast Hbc
    have HC':((b:ℝ)+2)*(m:ℝ)≤(c:ℝ)*(m:ℝ):=mul_le_mul_of_nonneg_right HC hm'.le
    nlinarith only [h.1,HC',hi',hs1,ht]
  · have HC:(c:ℝ)+2≤(b:ℝ):=by exact_mod_cast Hcb
    have HC':((c:ℝ)+2)*(m:ℝ)≤(b:ℝ)*(m:ℝ):=mul_le_mul_of_nonneg_right HC hm'.le
    nlinarith only [h.2,HC',hj',ht1,hs]

/-- Any two actual polygonal points less than one block length apart
lie in the same or neighboring blocks. Actual good-block event thus
controls the oscillation by 3η across this full-scale continuum of
fractional endpoint times. -/
theorem rd_native_polygon_good_modulus {n:ℕ}(d η:ℝ)(m r:ℕ)(hm:0<m)(hη:0≤η)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))(h:¬rdNativeBlockMaxHit d η m S as r)
    (b c i j:ℕ)(hb:b<r)(hc:c<r)(hi:i<m)(hj:j<m)
    (s t:ℝ)(hs:0≤s)(hs1:s≤1)(ht:0≤t)(ht1:t≤1)
    (hnear:|((b*m+i:ℕ):ℝ)+s-(((c*m+j:ℕ):ℝ)+t)|<(m:ℝ)):
    |rdScaledWordPolygon d S as (b*m+i) s-rdScaledWordPolygon d S as (c*m+j) t|≤3*η:=by
  rcases rd_polygon_near_blocks hm hi hj hs hs1 ht ht1 hnear with hbc|hbc|hcb
  · subst c
    exact (rd_native_same_block_polygon_oscillation d η m r S as h b i j hb hi hj s t hs hs1 ht ht1).trans (by linarith)
  · subst c
    exact rd_native_adjacent_block_polygon_oscillation d η m r S as h b i j hc hi hj s t hs hs1 ht ht1
  · subst b
    rw [abs_sub_comm]
    exact rd_native_adjacent_block_polygon_oscillation d η m r S as h c j i hb hj hi t s ht ht1 hs hs1

/-- Existence of any polygonal time pair less than one block length
apart whose oscillation exceeds 3η. Real interpolation fractions are
quantified exactly, not sampled numerically. -/
def rdNativePolygonModulusBad {n:ℕ}(d η:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n)):Prop:=
  ∃ b c i j:ℕ,∃ s t:ℝ,b<r ∧ c<r ∧ i<m ∧ j<m ∧ 0≤s ∧ s≤1 ∧ 0≤t ∧ t≤1 ∧
    |((b*m+i:ℕ):ℝ)+s-(((c*m+j:ℕ):ℝ)+t)|<(m:ℝ) ∧
    3*η < |rdScaledWordPolygon d S as (b*m+i) s-rdScaledWordPolygon d S as (c*m+j) t|

noncomputable instance rdNativePolygonModulusBadDecidable {n:ℕ}(d η:ℝ)(m r:ℕ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n)):Decidable (rdNativePolygonModulusBad d η m r S as):=Classical.propDecidable _

theorem rd_native_polygon_modulus_bad_implies_block_hit {n:ℕ}(d η:ℝ)(m r:ℕ)(hm:0<m)(hη:0≤η)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    rdNativePolygonModulusBad d η m r S as → rdNativeBlockMaxHit d η m S as r:=by
  rintro ⟨b,c,i,j,s,t,hb,hc,hi,hj,hs,hs1,ht,ht1,hnear,H⟩
  by_contra hbad
  exact (not_lt.mpr (rd_native_polygon_good_modulus d η m r hm hη S as hbad
    b c i j hb hc hi hj s t hs hs1 ht ht1 hnear)) H

/-- Finite actual polygonal modulus probability at block duration τ,
uniform in all initial occupations. -/
theorem rd_native_cubic_polygon_modulus_bound (n:ℕ)(hn:1≤n)(d τ η:ℝ)
    (hd:0≤d)(hτ:0≤τ)(hη:0<η)(m r:ℕ)(hm:0<m)
    (ht:(m:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ)
    (S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d (r*m)
      (fun as=>if rdNativePolygonModulusBad d η m r S as then 1 else 0)≤
      (r:ℝ)*(64*(1+2*(2*d+1))^2*τ^2/η^4):=by
  have H:∀ as:List (RDAttempt n),
    (if rdNativePolygonModulusBad d η m r S as then (1:ℝ) else 0)≤
      (if rdNativeBlockMaxHit d η m S as r then 1 else 0):=by
    intro as
    by_cases h:rdNativePolygonModulusBad d η m r S as
    · have H:=rd_native_polygon_modulus_bad_implies_block_hit d η m r hm hη.le S as h
      simp [h,H]
    · simp only [h,if_false];split_ifs <;> norm_num
  exact (rd_attempt_word_expectation_mono n d hd (r*m) _ _ H).trans
    (rd_native_cubic_block_max_union_bound n hn d τ η hd hτ hη m r ht S)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_polygon_good_modulus
#print axioms RubinsteinDuke.rd_native_cubic_polygon_modulus_bound
