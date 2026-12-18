import SylvesterQuantRuns

namespace Sylvester
set_option maxRecDepth 2200
set_option maxHeartbeats 8000000

def casesR24_000 : List Run := [(961488, 1), (961499, 1), (961510, 2), (961521, 2), (961532, 3), (961609, 1), (961620, 1), (961631, 2), (961642, 3), (961653, 3), (961730, 1), (961741, 2), (961752, 3), (961763, 3), (961774, 4), (961851, 1), (961862, 2), (961873, 3), (961884, 4), (961895, 5), (961906, 2), (961961, 1), (961972, 2), (961983, 3), (961994, 4), (962005, 5), (962016, 6), (962027, 4), (962038, 1), (962082, 1), (962093, 2), (962104, 3)]
theorem checkedR24_000 : seen (expandRuns casesR24_000) = true := runs_sound _ (by decide +kernel)
theorem orderR24_000 : certified 961412 962106 (expandRuns casesR24_000) := by unfold certified; decide +kernel
theorem lenR24_000 : (expandRuns casesR24_000).length = 81 := rfl

def casesR24_001 : List Run := [(962115, 4), (962126, 5), (962137, 6), (962148, 6), (962159, 4), (962170, 2), (962203, 1), (962214, 2), (962225, 3), (962236, 5), (962247, 6), (962258, 7), (962269, 8), (962280, 7), (962291, 6), (962302, 5), (962610, 1), (962621, 1), (962632, 1), (962709, 1), (962720, 1), (962731, 1), (962742, 2), (962753, 2), (962830, 1), (962841, 1), (962852, 2), (962863, 2), (962874, 3), (962940, 1), (962951, 1), (962962, 2)]
theorem checkedR24_001 : seen (expandRuns casesR24_001) = true := runs_sound _ (by decide +kernel)
theorem orderR24_001 : certified 962106 962963 (expandRuns casesR24_001) := by unfold certified; decide +kernel
theorem lenR24_001 : (expandRuns casesR24_001).length = 100 := rfl

def casesR24_002 : List Run := [(962973, 2), (962984, 3), (962995, 3), (963006, 1), (963061, 1), (963072, 2), (963083, 2), (963094, 3), (963105, 4), (963116, 4), (963127, 3), (963182, 1), (963193, 2), (963204, 3), (963215, 3), (963226, 4), (963237, 5), (963248, 4), (963259, 2), (963303, 1), (963314, 2), (963325, 3), (963336, 4), (963347, 5), (963358, 6), (963369, 6), (963380, 4), (963391, 3), (963413, 1), (963424, 2), (963435, 3), (963446, 4)]
theorem checkedR24_002 : seen (expandRuns casesR24_002) = true := runs_sound _ (by decide +kernel)
theorem orderR24_002 : certified 962963 963449 (expandRuns casesR24_002) := by unfold certified; decide +kernel
theorem lenR24_002 : (expandRuns casesR24_002).length = 96 := rfl

def casesR24_003 : List Run := [(963457, 5), (963468, 6), (963479, 7), (963490, 7), (963501, 6), (963512, 5), (963534, 1), (963545, 2), (963556, 3), (963567, 4), (963578, 5), (963589, 6), (963600, 7), (963611, 8), (963622, 8), (963633, 8), (963941, 1), (963952, 1), (963963, 1), (963974, 1), (964051, 1), (964062, 1), (964073, 1), (964084, 2), (964095, 2), (964161, 1), (964172, 1), (964183, 2), (964194, 1)]
theorem checkedR24_003 : seen (expandRuns casesR24_003) = true := runs_sound _ (by decide +kernel)
theorem orderR24_003 : certified 963449 964194 (expandRuns casesR24_003) := by unfold certified; decide +kernel
theorem lenR24_003 : (expandRuns casesR24_003).length = 104 := rfl

def chunkR24 : List Nat := ((expandRuns casesR24_000 ++ expandRuns casesR24_001) ++ (expandRuns casesR24_002 ++ expandRuns casesR24_003))
theorem chunkSoundR24 : seen chunkR24 = true :=
  (seen_append (seen_append checkedR24_000 checkedR24_001) (seen_append checkedR24_002 checkedR24_003))
theorem chunkOrderR24 : certified 961412 964194 chunkR24 :=
  (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR24_000 orderR24_001) (certified_append (by decide) (by decide) orderR24_002 orderR24_003))
theorem chunkLenR24 : chunkR24.length = 381 := by
  simp only [chunkR24,List.length_append,lenR24_000,lenR24_001,lenR24_002,lenR24_003]
end Sylvester
