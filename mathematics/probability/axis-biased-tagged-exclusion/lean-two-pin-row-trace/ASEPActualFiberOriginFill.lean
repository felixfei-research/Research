import ASEPActualFiberPairGradient
import ASEPActualPinSliceFullEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualOriginFilled (r:Site→ℝ) (p:Site):ℝ:=
  if p=(0,0) then (r (1,0)+r (-1,0)+r (0,1)+r (0,-1))/4 else r p

def scalarDirectedEnergyTerm (r:Site→ℝ) (e:Site×Site):ℝ≥0∞:=by
  classical exact if neighbor e.1 e.2 then ENNReal.ofReal ((r e.1-r e.2)^2) else 0

def scalarDirectedEnergy (r:Site→ℝ):ℝ≥0∞:=∑' e,scalarDirectedEnergyTerm r e

theorem actualPuncturedEdge_le (r:Site→ℝ) (x y:Site)
    (h:neighbor x y) (hx:x≠(0,0)) (hy:y≠(0,0)):
    ENNReal.ofReal ((r x-r y)^2)≤actualFiberPuncturedEnergy r:=by
  classical
  unfold actualFiberPuncturedEnergy
  have H:=ENNReal.le_tsum (f:=fun p:Site×Site=>if neighbor p.1 p.2∧p.1≠(0,0)∧p.2≠(0,0) then ENNReal.ofReal ((r p.1-r p.2)^2) else 0) (x,y)
  simpa [h,hx,hy] using H

theorem actualOriginRing_near (r:Site→ℝ) (hE:actualFiberPuncturedEnergy r≠⊤):
    ∀ x:Site,neighbor (0,0) x→(r x-r (1,0))^2≤16*(actualFiberPuncturedEnergy r).toReal:=by
  let E:ℝ:=(actualFiberPuncturedEnergy r).toReal
  have hE0:0≤E:=ENNReal.toReal_nonneg
  have hb:∀ x y:Site,neighbor x y→x≠(0,0)→y≠(0,0)→(r x-r y)^2≤E:=by
    intro x y hn hx hy
    have h:=ENNReal.toReal_mono hE (actualPuncturedEdge_le r x y hn hx hy)
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
    exact h
  have ha:=hb (1,0) (1,1) (by norm_num [neighbor]) (by decide) (by decide)
  have hb1:=hb (1,1) (0,1) (by norm_num [neighbor]) (by decide) (by decide)
  have hc:=hb (0,1) (-1,1) (by norm_num [neighbor]) (by decide) (by decide)
  have hd:=hb (-1,1) (-1,0) (by norm_num [neighbor]) (by decide) (by decide)
  have he:=hb (1,0) (1,-1) (by norm_num [neighbor]) (by decide) (by decide)
  have hf:=hb (1,-1) (0,-1) (by norm_num [neighbor]) (by decide) (by decide)
  intro x hx
  have hm:=neighbor_mem (0,0) x hx
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hm
  subst x
  fin_cases i
  · norm_num [neighborAt]
  · change (r (-1,0)-r (1,0))^2≤16*E
    nlinarith [sq_nonneg (r (1,0)-r (1,1)-(r (1,1)-r (0,1))),sq_nonneg (r (1,0)-r (1,1)-(r (0,1)-r (-1,1))),sq_nonneg (r (1,0)-r (1,1)-(r (-1,1)-r (-1,0))),sq_nonneg (r (1,1)-r (0,1)-(r (0,1)-r (-1,1))),sq_nonneg (r (1,1)-r (0,1)-(r (-1,1)-r (-1,0))),sq_nonneg (r (0,1)-r (-1,1)-(r (-1,1)-r (-1,0)))]
  · change (r (0,1)-r (1,0))^2≤16*E
    nlinarith [sq_nonneg (r (1,0)-r (1,1)-(r (1,1)-r (0,1)))]
  · change (r (0,-1)-r (1,0))^2≤16*E
    nlinarith [sq_nonneg (r (1,0)-r (1,-1)-(r (1,-1)-r (0,-1)))]

#print axioms actualOriginRing_near
end
end ASEPTwoPin
