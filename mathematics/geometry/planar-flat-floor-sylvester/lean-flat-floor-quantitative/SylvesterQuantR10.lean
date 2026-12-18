import SylvesterQuantRuns

namespace Sylvester
set_option maxRecDepth 2200
set_option maxHeartbeats 8000000

def casesR10_000 : List Run := [(271293, 1), (271304, 3), (271315, 4), (271326, 6), (271337, 7), (271348, 8), (271359, 9), (271370, 9), (271381, 9), (271392, 9), (271414, 1), (271425, 3), (271436, 5), (271447, 6), (271458, 8), (271469, 9), (271480, 10), (271491, 10), (271502, 11), (271513, 11), (271810, 1), (271821, 1), (271920, 1), (271931, 1), (271942, 2), (271953, 1), (272030, 1), (272041, 1), (272052, 2), (272063, 2), (272074, 2), (272085, 1)]
theorem checkedR10_000 : seen (expandRuns casesR10_000) = true := runs_sound _ (by decide +kernel)
theorem orderR10_000 : certified 271277 272085 (expandRuns casesR10_000) := by unfold certified; decide +kernel
theorem lenR10_000 : (expandRuns casesR10_000).length = 155 := rfl

def casesR10_001 : List Run := [(272151, 1), (272162, 2), (272173, 2), (272184, 3), (272195, 4), (272206, 3), (272217, 2), (272228, 1), (272239, 1), (272272, 1), (272283, 2), (272294, 3), (272305, 4), (272316, 5), (272327, 4), (272338, 4), (272349, 3), (272360, 3), (272382, 1), (272393, 2), (272404, 3), (272415, 4), (272426, 5), (272437, 6), (272448, 6), (272459, 6), (272470, 5), (272481, 5), (272503, 1), (272514, 2), (272525, 3), (272536, 4)]
theorem checkedR10_001 : seen (expandRuns casesR10_001) = true := runs_sound _ (by decide +kernel)
theorem orderR10_001 : certified 272085 272539 (expandRuns casesR10_001) := by unfold certified; decide +kernel
theorem lenR10_001 : (expandRuns casesR10_001).length = 101 := rfl

def casesR10_002 : List Run := [(272547, 5), (272558, 6), (272569, 7), (272580, 7), (272591, 7), (272602, 7), (272624, 1), (272635, 2), (272646, 3), (272657, 5), (272668, 6), (272679, 7), (272690, 8), (272701, 9), (272712, 9), (272723, 9), (272745, 1), (272756, 2), (272767, 4), (272778, 5), (272789, 7), (272800, 8), (272811, 9), (272822, 10), (272833, 10), (272844, 10), (273141, 1), (273152, 1), (273163, 1), (273251, 1), (273262, 1), (273273, 1)]
theorem checkedR10_002 : seen (expandRuns casesR10_002) = true := runs_sound _ (by decide +kernel)
theorem orderR10_002 : certified 272539 273273 (expandRuns casesR10_002) := by unfold certified; decide +kernel
theorem lenR10_002 : (expandRuns casesR10_002).length = 170 := rfl

def casesR10_003 : List Run := [(273284, 2), (273295, 1), (273361, 1), (273372, 1), (273383, 2), (273394, 2), (273405, 3), (273416, 3), (273427, 2), (273438, 1), (273482, 1), (273493, 1), (273504, 2), (273515, 3), (273526, 3), (273537, 4), (273548, 3), (273559, 3), (273570, 2), (273603, 1), (273614, 2), (273625, 3), (273636, 3), (273647, 4), (273658, 5), (273669, 5), (273680, 4), (273691, 4), (273724, 1), (273735, 2), (273746, 3), (273757, 4)]
theorem checkedR10_003 : seen (expandRuns casesR10_003) = true := runs_sound _ (by decide +kernel)
theorem orderR10_003 : certified 273273 273760 (expandRuns casesR10_003) := by unfold certified; decide +kernel
theorem lenR10_003 : (expandRuns casesR10_003).length = 81 := rfl

def casesR10_004 : List Run := [(273768, 5), (273779, 6), (273790, 6), (273801, 6), (273812, 6), (273834, 1), (273845, 2), (273856, 3), (273867, 4), (273878, 5), (273889, 6), (273900, 7), (273911, 7), (273922, 7), (273933, 7), (273955, 1), (273966, 2), (273977, 3), (273988, 4), (273999, 5), (274010, 6), (274021, 7), (274032, 8), (274043, 9), (274054, 9), (274076, 1), (274087, 2), (274098, 3), (274109, 5), (274120, 6), (274131, 7), (274142, 8)]
theorem checkedR10_004 : seen (expandRuns casesR10_004) = true := runs_sound _ (by decide +kernel)
theorem orderR10_004 : certified 273760 274149 (expandRuns casesR10_004) := by unfold certified; decide +kernel
theorem lenR10_004 : (expandRuns casesR10_004).length = 164 := rfl

def casesR10_005 : List Run := [(274153, 9), (274164, 10), (274175, 10), (274483, 1), (274494, 1), (274505, 1), (274582, 1), (274593, 1), (274604, 1), (274615, 2), (274626, 2), (274637, 2), (274648, 1), (274703, 1), (274714, 1), (274725, 2), (274736, 2), (274747, 3), (274758, 3), (274769, 2), (274780, 1), (274813, 1), (274824, 1), (274835, 2), (274846, 2), (274857, 3), (274868, 3), (274879, 4), (274890, 3), (274901, 3), (274934, 1), (274945, 2)]
theorem checkedR10_005 : seen (expandRuns casesR10_005) = true := runs_sound _ (by decide +kernel)
theorem orderR10_005 : certified 274149 274946 (expandRuns casesR10_005) := by unfold certified; decide +kernel
theorem lenR10_005 : (expandRuns casesR10_005).length = 82 := rfl

def casesR10_006 : List Run := [(274956, 2), (274967, 3), (274978, 4), (274989, 4), (275000, 5), (275011, 5), (275022, 4), (275055, 1), (275066, 2), (275077, 3), (275088, 3), (275099, 4), (275110, 5), (275121, 6), (275132, 6), (275143, 6), (275176, 1), (275187, 2), (275198, 3), (275209, 4), (275220, 5), (275231, 6), (275242, 7), (275253, 7), (275264, 7), (275286, 1), (275297, 2), (275308, 3), (275319, 4), (275330, 5), (275341, 6), (275352, 7)]
theorem checkedR10_006 : seen (expandRuns casesR10_006) = true := runs_sound _ (by decide +kernel)
theorem orderR10_006 : certified 274946 275358 (expandRuns casesR10_006) := by unfold certified; decide +kernel
theorem lenR10_006 : (expandRuns casesR10_006).length = 133 := rfl

def casesR10_007 : List Run := [(275363, 8), (275374, 8), (275385, 9), (275407, 1), (275418, 2), (275429, 3), (275440, 4), (275451, 5), (275462, 6), (275473, 7), (275484, 8), (275495, 9), (275506, 10), (275814, 1), (275825, 1), (275836, 1), (275847, 1), (275858, 1), (275924, 1), (275935, 1), (275946, 1), (275957, 2), (275968, 2), (275979, 2), (275990, 1), (276034, 1), (276045, 1), (276056, 2), (276067, 2), (276078, 2), (276089, 3), (276100, 3)]
theorem checkedR10_007 : seen (expandRuns casesR10_007) = true := runs_sound _ (by decide +kernel)
theorem orderR10_007 : certified 275358 276102 (expandRuns casesR10_007) := by unfold certified; decide +kernel
theorem lenR10_007 : (expandRuns casesR10_007).length = 109 := rfl

def casesR10_008 : List Run := [(276111, 2), (276144, 1), (276155, 1), (276166, 2), (276177, 2), (276188, 3), (276199, 3), (276210, 4), (276221, 4), (276232, 4), (276265, 1), (276276, 1), (276287, 2), (276298, 3), (276309, 3), (276320, 4), (276331, 4), (276342, 5), (276353, 5), (276386, 1), (276397, 2), (276408, 2), (276419, 3), (276430, 4), (276441, 4), (276452, 5), (276463, 6), (276474, 6), (276507, 1), (276518, 2), (276529, 3), (276540, 4)]
theorem checkedR10_008 : seen (expandRuns casesR10_008) = true := runs_sound _ (by decide +kernel)
theorem orderR10_008 : certified 276102 276543 (expandRuns casesR10_008) := by unfold certified; decide +kernel
theorem lenR10_008 : (expandRuns casesR10_008).length = 97 := rfl

def casesR10_009 : List Run := [(276551, 4), (276562, 5), (276573, 6), (276584, 7), (276595, 7), (276628, 1), (276639, 2), (276650, 3), (276661, 4), (276672, 5), (276683, 6), (276694, 7), (276705, 8), (276716, 8), (276738, 1), (276749, 2), (276760, 3), (276771, 4), (276782, 5), (276793, 6), (276804, 7), (276815, 8), (276826, 9), (276837, 9), (277156, 1), (277167, 1), (277178, 1), (277189, 1), (277200, 1), (277255, 1), (277266, 1), (277277, 1)]
theorem checkedR10_009 : seen (expandRuns casesR10_009) = true := runs_sound _ (by decide +kernel)
theorem orderR10_009 : certified 276543 277277 (expandRuns casesR10_009) := by unfold certified; decide +kernel
theorem lenR10_009 : (expandRuns casesR10_009).length = 135 := rfl

def casesR10_010 : List Run := [(277288, 1), (277299, 2), (277310, 2), (277321, 2), (277365, 1), (277376, 1), (277387, 1), (277398, 2), (277409, 2), (277420, 2), (277431, 3), (277442, 3), (277486, 1), (277497, 1), (277508, 2), (277519, 2), (277530, 3), (277541, 3), (277552, 4), (277563, 4), (277596, 1), (277607, 1), (277618, 2), (277629, 2), (277640, 3), (277651, 3), (277662, 4), (277673, 4), (277684, 5), (277717, 1), (277728, 1), (277739, 2)]
theorem checkedR10_010 : seen (expandRuns casesR10_010) = true := runs_sound _ (by decide +kernel)
theorem orderR10_010 : certified 277277 277740 (expandRuns casesR10_010) := by unfold certified; decide +kernel
theorem lenR10_010 : (expandRuns casesR10_010).length = 71 := rfl

def casesR10_011 : List Run := [(277750, 3), (277761, 3), (277772, 4), (277783, 5), (277794, 5), (277805, 6), (277838, 1), (277849, 2), (277860, 2), (277871, 3), (277882, 4), (277893, 5), (277904, 5), (277915, 6), (277926, 7), (277959, 1), (277970, 2), (277981, 3), (277992, 4), (278003, 4), (278014, 5), (278025, 6), (278036, 7), (278047, 8), (278080, 1), (278091, 2), (278102, 3), (278113, 4), (278124, 5), (278135, 6), (278146, 7), (278157, 8)]
theorem checkedR10_011 : seen (expandRuns casesR10_011) = true := runs_sound _ (by decide +kernel)
theorem orderR10_011 : certified 277740 278164 (expandRuns casesR10_011) := by unfold certified; decide +kernel
theorem lenR10_011 : (expandRuns casesR10_011).length = 137 := rfl

def casesR10_012 : List Run := [(278168, 9), (282436, 1), (282557, 1), (282667, 1), (282678, 2), (282788, 1), (282799, 2), (282909, 1), (282920, 3), (282931, 2), (283030, 1), (283041, 3), (283052, 4), (283063, 2), (283151, 2), (283162, 4), (283173, 6), (283184, 5), (283195, 4), (283206, 3), (283217, 2), (283228, 1), (283272, 2), (283283, 4), (283294, 6), (283305, 8), (283316, 8), (283327, 8), (283338, 8), (283349, 8), (283360, 8), (283371, 8)]
theorem checkedR10_012 : seen (expandRuns casesR10_012) = true := runs_sound _ (by decide +kernel)
theorem orderR10_012 : certified 278164 283378 (expandRuns casesR10_012) := by unfold certified; decide +kernel
theorem lenR10_012 : (expandRuns casesR10_012).length = 128 := rfl

def casesR10_013 : List Run := [(283393, 2), (283404, 5), (283415, 7), (283426, 9), (283437, 10), (283448, 10), (283459, 10), (283470, 11), (283481, 11), (283492, 11), (283778, 1), (283888, 1), (283899, 1), (284009, 1), (284020, 2), (284031, 1), (284119, 1), (284130, 2), (284141, 3), (284152, 2), (284240, 1), (284251, 2), (284262, 3), (284273, 4), (284284, 2), (284295, 1), (284361, 1), (284372, 2), (284383, 4), (284394, 5), (284405, 4), (284416, 3)]
theorem checkedR10_013 : seen (expandRuns casesR10_013) = true := runs_sound _ (by decide +kernel)
theorem orderR10_013 : certified 283378 284418 (expandRuns casesR10_013) := by unfold certified; decide +kernel
theorem lenR10_013 : (expandRuns casesR10_013).length = 133 := rfl

def casesR10_014 : List Run := [(284427, 2), (284438, 1), (284482, 1), (284493, 3), (284504, 4), (284515, 6), (284526, 6), (284537, 6), (284548, 5), (284559, 5), (284570, 4), (284581, 4), (284603, 1), (284614, 3), (284625, 5), (284636, 7), (284647, 8), (284658, 8), (284669, 8), (284680, 8), (284691, 8), (284702, 8), (284724, 2), (284735, 4), (284746, 6), (284757, 8), (284768, 9), (284779, 10), (284790, 10), (284801, 10), (284812, 10), (284823, 11)]
theorem checkedR10_014 : seen (expandRuns casesR10_014) = true := runs_sound _ (by decide +kernel)
theorem orderR10_014 : certified 284418 284833 (expandRuns casesR10_014) := by unfold certified; decide +kernel
theorem lenR10_014 : (expandRuns casesR10_014).length = 191 := rfl

def casesR10_015 : List Run := [(285109, 1), (285120, 1), (285219, 1), (285230, 1), (285241, 2), (285340, 1), (285351, 2), (285362, 2), (285373, 2), (285461, 1), (285472, 2), (285483, 3), (285494, 3), (285505, 2), (285571, 1), (285582, 2), (285593, 3), (285604, 4), (285615, 4), (285626, 3), (285637, 2), (285648, 1), (285692, 1), (285703, 2), (285714, 3), (285725, 4), (285736, 5), (285747, 5), (285758, 4), (285769, 4), (285780, 3), (285791, 2)]
theorem checkedR10_015 : seen (expandRuns casesR10_015) = true := runs_sound _ (by decide +kernel)
theorem orderR10_015 : certified 284833 285792 (expandRuns casesR10_015) := by unfold certified; decide +kernel
theorem lenR10_015 : (expandRuns casesR10_015).length = 77 := rfl

def casesR10_016 : List Run := [(285813, 1), (285824, 2), (285835, 4), (285846, 5), (285857, 6), (285868, 7), (285879, 6), (285890, 6), (285901, 6), (285912, 5), (285934, 1), (285945, 3), (285956, 4), (285967, 6), (285978, 7), (285989, 8), (286000, 8), (286011, 8), (286022, 8), (286033, 8), (286055, 1), (286066, 3), (286077, 5), (286088, 6), (286099, 8), (286110, 9), (286121, 10), (286132, 10), (286143, 10), (286154, 10), (286451, 1), (286462, 1)]
theorem checkedR10_016 : seen (expandRuns casesR10_016) = true := runs_sound _ (by decide +kernel)
theorem orderR10_016 : certified 285792 286462 (expandRuns casesR10_016) := by unfold certified; decide +kernel
theorem lenR10_016 : (expandRuns casesR10_016).length = 183 := rfl

def casesR10_017 : List Run := [(286561, 1), (286572, 1), (286583, 2), (286594, 1), (286671, 1), (286682, 1), (286693, 2), (286704, 2), (286715, 2), (286726, 1), (286792, 1), (286803, 2), (286814, 2), (286825, 3), (286836, 3), (286847, 2), (286858, 1), (286913, 1), (286924, 2), (286935, 3), (286946, 4), (286957, 5), (286968, 4), (286979, 3), (286990, 2), (287001, 2), (287023, 1), (287034, 2), (287045, 3), (287056, 4), (287067, 5), (287078, 6)]
theorem checkedR10_017 : seen (expandRuns casesR10_017) = true := runs_sound _ (by decide +kernel)
theorem orderR10_017 : certified 286462 287083 (expandRuns casesR10_017) := by unfold certified; decide +kernel
theorem lenR10_017 : (expandRuns casesR10_017).length = 75 := rfl

def casesR10_018 : List Run := [(287089, 5), (287100, 5), (287111, 4), (287122, 4), (287144, 1), (287155, 2), (287166, 3), (287177, 4), (287188, 5), (287199, 6), (287210, 7), (287221, 7), (287232, 6), (287243, 6), (287265, 1), (287276, 2), (287287, 3), (287298, 5), (287309, 6), (287320, 7), (287331, 8), (287342, 8), (287353, 8), (287364, 8), (287386, 1), (287397, 2), (287408, 4), (287419, 5), (287430, 7), (287441, 8), (287452, 9), (287463, 10)]
theorem checkedR10_018 : seen (expandRuns casesR10_018) = true := runs_sound _ (by decide +kernel)
theorem orderR10_018 : certified 287083 287472 (expandRuns casesR10_018) := by unfold certified; decide +kernel
theorem lenR10_018 : (expandRuns casesR10_018).length = 167 := rfl

def casesR10_019 : List Run := [(287474, 10), (287485, 10), (287782, 1), (287793, 1), (287804, 1), (287892, 1), (287903, 1), (287914, 1), (287925, 2), (287936, 1), (288002, 1), (288013, 1), (288024, 2), (288035, 2), (288046, 3), (288057, 2), (288068, 1), (288123, 1), (288134, 1), (288145, 2), (288156, 3), (288167, 3), (288178, 4), (288189, 3), (288200, 2), (288211, 1), (288244, 1), (288255, 2), (288266, 3), (288277, 3), (288288, 4), (288299, 5)]
theorem checkedR10_019 : seen (expandRuns casesR10_019) = true := runs_sound _ (by decide +kernel)
theorem orderR10_019 : certified 287472 288303 (expandRuns casesR10_019) := by unfold certified; decide +kernel
theorem lenR10_019 : (expandRuns casesR10_019).length = 79 := rfl

def casesR10_020 : List Run := [(288310, 4), (288321, 4), (288332, 3), (288365, 1), (288376, 2), (288387, 3), (288398, 4), (288409, 5), (288420, 6), (288431, 6), (288442, 5), (288453, 5), (288475, 1), (288486, 2), (288497, 3), (288508, 4), (288519, 5), (288530, 6), (288541, 7), (288552, 7), (288563, 7), (288574, 7), (288596, 1), (288607, 2), (288618, 3), (288629, 4), (288640, 5), (288651, 6), (288662, 7), (288673, 8), (288684, 8), (288695, 8)]
theorem checkedR10_020 : seen (expandRuns casesR10_020) = true := runs_sound _ (by decide +kernel)
theorem orderR10_020 : certified 288303 288702 (expandRuns casesR10_020) := by unfold certified; decide +kernel
theorem lenR10_020 : (expandRuns casesR10_020).length = 149 := rfl

def casesR10_021 : List Run := [(288717, 1), (288728, 2), (288739, 3), (288750, 5), (288761, 6), (288772, 7), (288783, 8), (288794, 9), (288805, 10), (288816, 10), (289124, 1), (289135, 1), (289146, 1), (289223, 1), (289234, 1), (289245, 1), (289256, 2), (289267, 2), (289278, 1), (289344, 1), (289355, 1), (289366, 2), (289377, 2), (289388, 3), (289399, 3), (289410, 2), (289421, 1), (289454, 1), (289465, 1), (289476, 2), (289487, 2), (289498, 3)]
theorem checkedR10_021 : seen (expandRuns casesR10_021) = true := runs_sound _ (by decide +kernel)
theorem orderR10_021 : certified 288702 289500 (expandRuns casesR10_021) := by unfold certified; decide +kernel
theorem lenR10_021 : (expandRuns casesR10_021).length = 96 := rfl

def casesR10_022 : List Run := [(289509, 3), (289520, 4), (289531, 3), (289542, 2), (289575, 1), (289586, 2), (289597, 2), (289608, 3), (289619, 4), (289630, 4), (289641, 5), (289652, 4), (289663, 4), (289696, 1), (289707, 2), (289718, 3), (289729, 3), (289740, 4), (289751, 5), (289762, 6), (289773, 6), (289784, 5), (289817, 1), (289828, 2), (289839, 3), (289850, 4), (289861, 5), (289872, 6), (289883, 7), (289894, 7), (289905, 7), (289927, 1)]
theorem checkedR10_022 : seen (expandRuns casesR10_022) = true := runs_sound _ (by decide +kernel)
theorem orderR10_022 : certified 289500 289927 (expandRuns casesR10_022) := by unfold certified; decide +kernel
theorem lenR10_022 : (expandRuns casesR10_022).length = 119 := rfl

def casesR10_023 : List Run := [(289938, 2), (289949, 3), (289960, 4), (289971, 5), (289982, 6), (289993, 7), (290004, 8), (290015, 8), (290026, 8), (290048, 1), (290059, 2), (290070, 3), (290081, 4), (290092, 5), (290103, 6), (290114, 7), (290125, 8), (290136, 9), (290147, 10), (290455, 1), (290466, 1), (290477, 1), (290488, 1), (290565, 1), (290576, 1), (290587, 1), (290598, 2), (290609, 2), (290620, 2), (290631, 1), (290675, 1), (290686, 1)]
theorem checkedR10_023 : seen (expandRuns casesR10_023) = true := runs_sound _ (by decide +kernel)
theorem orderR10_023 : certified 289927 290686 (expandRuns casesR10_023) := by unfold certified; decide +kernel
theorem lenR10_023 : (expandRuns casesR10_023).length = 122 := rfl

def chunkR10 : List Nat := ((((expandRuns casesR10_000 ++ (expandRuns casesR10_001 ++ expandRuns casesR10_002)) ++ (expandRuns casesR10_003 ++ (expandRuns casesR10_004 ++ expandRuns casesR10_005))) ++ ((expandRuns casesR10_006 ++ (expandRuns casesR10_007 ++ expandRuns casesR10_008)) ++ (expandRuns casesR10_009 ++ (expandRuns casesR10_010 ++ expandRuns casesR10_011)))) ++ (((expandRuns casesR10_012 ++ (expandRuns casesR10_013 ++ expandRuns casesR10_014)) ++ (expandRuns casesR10_015 ++ (expandRuns casesR10_016 ++ expandRuns casesR10_017))) ++ ((expandRuns casesR10_018 ++ (expandRuns casesR10_019 ++ expandRuns casesR10_020)) ++ (expandRuns casesR10_021 ++ (expandRuns casesR10_022 ++ expandRuns casesR10_023)))))
theorem chunkSoundR10 : seen chunkR10 = true :=
  (seen_append (seen_append (seen_append (seen_append checkedR10_000 (seen_append checkedR10_001 checkedR10_002)) (seen_append checkedR10_003 (seen_append checkedR10_004 checkedR10_005))) (seen_append (seen_append checkedR10_006 (seen_append checkedR10_007 checkedR10_008)) (seen_append checkedR10_009 (seen_append checkedR10_010 checkedR10_011)))) (seen_append (seen_append (seen_append checkedR10_012 (seen_append checkedR10_013 checkedR10_014)) (seen_append checkedR10_015 (seen_append checkedR10_016 checkedR10_017))) (seen_append (seen_append checkedR10_018 (seen_append checkedR10_019 checkedR10_020)) (seen_append checkedR10_021 (seen_append checkedR10_022 checkedR10_023)))))
theorem chunkOrderR10 : certified 271277 290686 chunkR10 :=
  (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR10_000 (certified_append (by decide) (by decide) orderR10_001 orderR10_002)) (certified_append (by decide) (by decide) orderR10_003 (certified_append (by decide) (by decide) orderR10_004 orderR10_005))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR10_006 (certified_append (by decide) (by decide) orderR10_007 orderR10_008)) (certified_append (by decide) (by decide) orderR10_009 (certified_append (by decide) (by decide) orderR10_010 orderR10_011)))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR10_012 (certified_append (by decide) (by decide) orderR10_013 orderR10_014)) (certified_append (by decide) (by decide) orderR10_015 (certified_append (by decide) (by decide) orderR10_016 orderR10_017))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR10_018 (certified_append (by decide) (by decide) orderR10_019 orderR10_020)) (certified_append (by decide) (by decide) orderR10_021 (certified_append (by decide) (by decide) orderR10_022 orderR10_023)))))
theorem chunkLenR10 : chunkR10.length = 2954 := by
  simp only [chunkR10,List.length_append,lenR10_000,lenR10_001,lenR10_002,lenR10_003,lenR10_004,lenR10_005,lenR10_006,lenR10_007,lenR10_008,lenR10_009,lenR10_010,lenR10_011,lenR10_012,lenR10_013,lenR10_014,lenR10_015,lenR10_016,lenR10_017,lenR10_018,lenR10_019,lenR10_020,lenR10_021,lenR10_022,lenR10_023]
end Sylvester
