import SylvesterQuantR00
import SylvesterQuantR01
import SylvesterQuantR02
import SylvesterQuantR03
import SylvesterQuantR04
import SylvesterQuantR05
import SylvesterQuantR06
import SylvesterQuantR07
import SylvesterQuantR08
import SylvesterQuantR09
import SylvesterQuantR10
import SylvesterQuantR11
import SylvesterQuantR12
import SylvesterQuantR13
import SylvesterQuantR14
import SylvesterQuantR15
import SylvesterQuantR16
import SylvesterQuantR17
import SylvesterQuantR18
import SylvesterQuantR19
import SylvesterQuantR20
import SylvesterQuantR21
import SylvesterQuantR22
import SylvesterQuantR23
import SylvesterQuantR24

namespace Sylvester
set_option maxRecDepth 4000
set_option maxHeartbeats 7000000

def quantWitnesses : List Nat := ((((chunkR00 ++ (chunkR01 ++ chunkR02)) ++ (chunkR03 ++ (chunkR04 ++ chunkR05))) ++ ((chunkR06 ++ (chunkR07 ++ chunkR08)) ++ (chunkR09 ++ (chunkR10 ++ chunkR11)))) ++ (((chunkR12 ++ (chunkR13 ++ chunkR14)) ++ (chunkR15 ++ (chunkR16 ++ chunkR17))) ++ ((chunkR18 ++ (chunkR19 ++ chunkR20)) ++ ((chunkR21 ++ chunkR22) ++ (chunkR23 ++ chunkR24)))))
theorem quantWitnesses_sound : seen quantWitnesses = true :=
  (seen_append (seen_append (seen_append (seen_append chunkSoundR00 (seen_append chunkSoundR01 chunkSoundR02)) (seen_append chunkSoundR03 (seen_append chunkSoundR04 chunkSoundR05))) (seen_append (seen_append chunkSoundR06 (seen_append chunkSoundR07 chunkSoundR08)) (seen_append chunkSoundR09 (seen_append chunkSoundR10 chunkSoundR11)))) (seen_append (seen_append (seen_append chunkSoundR12 (seen_append chunkSoundR13 chunkSoundR14)) (seen_append chunkSoundR15 (seen_append chunkSoundR16 chunkSoundR17))) (seen_append (seen_append chunkSoundR18 (seen_append chunkSoundR19 chunkSoundR20)) (seen_append (seen_append chunkSoundR21 chunkSoundR22) (seen_append chunkSoundR23 chunkSoundR24)))))
theorem quantWitnesses_ord : certified 0 964194 quantWitnesses :=
  (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) chunkOrderR00 (certified_append (by decide) (by decide) chunkOrderR01 chunkOrderR02)) (certified_append (by decide) (by decide) chunkOrderR03 (certified_append (by decide) (by decide) chunkOrderR04 chunkOrderR05))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) chunkOrderR06 (certified_append (by decide) (by decide) chunkOrderR07 chunkOrderR08)) (certified_append (by decide) (by decide) chunkOrderR09 (certified_append (by decide) (by decide) chunkOrderR10 chunkOrderR11)))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) chunkOrderR12 (certified_append (by decide) (by decide) chunkOrderR13 chunkOrderR14)) (certified_append (by decide) (by decide) chunkOrderR15 (certified_append (by decide) (by decide) chunkOrderR16 chunkOrderR17))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) chunkOrderR18 (certified_append (by decide) (by decide) chunkOrderR19 chunkOrderR20)) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) chunkOrderR21 chunkOrderR22) (certified_append (by decide) (by decide) chunkOrderR23 chunkOrderR24)))))
theorem quantWitnesses_len : quantWitnesses.length=63478 := by
  simp only [quantWitnesses,List.length_append,chunkLenR00,chunkLenR01,chunkLenR02,chunkLenR03,chunkLenR04,chunkLenR05,chunkLenR06,chunkLenR07,chunkLenR08,chunkLenR09,chunkLenR10,chunkLenR11,chunkLenR12,chunkLenR13,chunkLenR14,chunkLenR15,chunkLenR16,chunkLenR17,chunkLenR18,chunkLenR19,chunkLenR20,chunkLenR21,chunkLenR22,chunkLenR23,chunkLenR24] <;> norm_num
theorem distinct_quant_cells : 63478 ≤ goodSet.card := by
  rw [← quantWitnesses_len]
  exact checked_count quantWitnesses_sound (certified_rising quantWitnesses_ord)
#print axioms distinct_quant_cells
end Sylvester
