import ASEPActualPalmRationalVariation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualBoolFiniteVariationAlternating (n:ℕ) (a:Fin (n+1)→Bool)
    (h:∀i:Fin n,a i.castSucc≠a i.succ):actualBoolFiniteVariation n a=n:=by
  induction n with
  | zero=>simp [actualBoolFiniteVariation]
  | succ n ih=>
    have h0:∀i:Fin n,(Fin.init a) i.castSucc≠(Fin.init a) i.succ:=by
      intro i
      simpa only [Fin.init,Fin.castSucc_succ] using h i.castSucc
    rw [actualBoolFiniteVariation,ih _ h0]
    have hlast:a (Fin.last n).castSucc≠a (Fin.last (n+1)):=h (Fin.last n)
    rw [actualBoolFlip,if_neg hlast,Nat.cast_succ]

theorem actualPalmRatVariationDominatesGrid (N:ℕ) (x:Site) (a:ActualPalmRealTimePath) (n:ℕ)
    (q:Fin (n+1)→ℚ) (hq:StrictMono q) (hN:∀i,-(N:ℝ)≤(q i:ℝ)∧(q i:ℝ)≤N):
    actualBoolFiniteVariation n (fun i=>a ((q i:ℝ),x))≤⨆S:Finset ℚ,actualPalmRatVariation N S x a:=by
  let S:=Finset.univ.image q
  let s:=actualPalmBoundedRatTimes N S
  let hs:=actualPalmBoundedRatTimesNonempty N S
  have hmem:∀i,(q i:ℝ)∈s:=by
    intro i
    unfold s actualPalmBoundedRatTimes
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q i,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hN i⟩,rfl⟩)
  let e:Fin (n+1)↪o Fin (actualPalmTimeSize s+1):=
    OrderEmbedding.ofStrictMono (fun i=>(actualPalmTimeIso s hs).symm ⟨(q i:ℝ),hmem i⟩) (by
      intro i j hij
      apply (actualPalmTimeIso s hs).symm.strictMono
      change (q i:ℝ)<(q j:ℝ)
      exact_mod_cast hq hij)
  let b:=fun i=>a (actualPalmTimeGrid s hs i,x)
  have he:(fun i=>a ((q i:ℝ),x))=b∘e:=by
    funext i
    change a ((q i:ℝ),x)=a (actualPalmTimeGrid s hs (e i),x)
    rw [actualPalmTimeGridIso]
    change a ((q i:ℝ),x)=a (((actualPalmTimeIso s hs) ((actualPalmTimeIso s hs).symm ⟨(q i:ℝ),hmem i⟩)).val,x)
    rw [OrderIso.apply_symm_apply]
  rw [he]
  exact (actualBoolFiniteVariationRestrict n _ b e).trans (le_iSup (fun S:Finset ℚ=>actualPalmRatVariation N S x a) S)

theorem actualPalmNoUnboundedAlternatingGrid (N:ℕ) (x:Site) (a:ActualPalmRealTimePath)
    (hfinite:(⨆S:Finset ℚ,actualPalmRatVariation N S x a)<⊤):
    ¬∀n:ℕ,∃q:Fin (n+1)→ℚ,StrictMono q∧(∀i,-(N:ℝ)≤(q i:ℝ)∧(q i:ℝ)≤N)∧
      (∀i:Fin n,a ((q i.castSucc:ℝ),x)≠a ((q i.succ:ℝ),x)):=by
  intro H
  have hN:∀n:ℕ,(n:ℝ≥0∞)≤⨆S:Finset ℚ,actualPalmRatVariation N S x a:=by
    intro n
    obtain ⟨q,hq,hB,hA⟩:=H n
    rw [←actualBoolFiniteVariationAlternating n (fun i=>a ((q i:ℝ),x)) hA]
    exact actualPalmRatVariationDominatesGrid N x a n q hq hB
  have htop: (⨆n:ℕ,(n:ℝ≥0∞))=⊤:=ENNReal.iSup_natCast
  have hle:=iSup_le hN
  rw [htop] at hle
  exact (not_le_of_gt hfinite) hle

#print axioms actualBoolFiniteVariationAlternating
#print axioms actualPalmRatVariationDominatesGrid
#print axioms actualPalmNoUnboundedAlternatingGrid
end
end ASEPTwoPin
