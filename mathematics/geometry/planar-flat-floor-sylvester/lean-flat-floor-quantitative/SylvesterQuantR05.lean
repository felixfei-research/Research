import SylvesterQuantRuns

namespace Sylvester
set_option maxRecDepth 2200
set_option maxHeartbeats 8000000

def casesR05_000 : List Run := [(123222, 4), (123233, 3), (123244, 2), (123255, 1), (123310, 1), (123321, 2), (123332, 4), (123343, 5), (123354, 5), (123365, 4), (123376, 4), (123387, 3), (123398, 2), (123409, 2), (123431, 1), (123442, 3), (123453, 4), (123464, 6), (123475, 7), (123486, 6), (123497, 6), (123508, 6), (123519, 5), (123530, 5), (123552, 1), (123563, 3), (123574, 5), (123585, 7), (123596, 8), (123607, 8), (123618, 8), (123629, 8)]
theorem checkedR05_000 : seen (expandRuns casesR05_000) = true := runs_sound _ (by decide +kernel)
theorem orderR05_000 : certified 123213 123636 (expandRuns casesR05_000) := by unfold certified; decide +kernel
theorem lenR05_000 : (expandRuns casesR05_000).length = 139 := rfl

def casesR05_001 : List Run := [(123640, 8), (123651, 8), (123673, 2), (123684, 4), (123695, 6), (123706, 8), (123717, 9), (123728, 10), (123739, 10), (123750, 10), (123761, 10), (123772, 10), (124058, 1), (124069, 1), (124168, 1), (124179, 1), (124190, 2), (124201, 1), (124289, 1), (124300, 2), (124311, 2), (124322, 2), (124333, 1), (124410, 1), (124421, 2), (124432, 3), (124443, 3), (124454, 2), (124465, 1), (124520, 1), (124531, 2), (124542, 3)]
theorem checkedR05_001 : seen (expandRuns casesR05_001) = true := runs_sound _ (by decide +kernel)
theorem orderR05_001 : certified 123636 124544 (expandRuns casesR05_001) := by unfold certified; decide +kernel
theorem lenR05_001 : (expandRuns casesR05_001).length = 128 := rfl

def casesR05_002 : List Run := [(124553, 4), (124564, 5), (124575, 4), (124586, 3), (124597, 2), (124608, 2), (124619, 1), (124641, 1), (124652, 2), (124663, 3), (124674, 4), (124685, 5), (124696, 5), (124707, 5), (124718, 4), (124729, 4), (124740, 3), (124762, 1), (124773, 2), (124784, 4), (124795, 5), (124806, 6), (124817, 7), (124828, 7), (124839, 6), (124850, 6), (124861, 6), (124883, 1), (124894, 3), (124905, 4), (124916, 6), (124927, 7)]
theorem checkedR05_002 : seen (expandRuns casesR05_002) = true := runs_sound _ (by decide +kernel)
theorem orderR05_002 : certified 124544 124933 (expandRuns casesR05_002) := by unfold certified; decide +kernel
theorem lenR05_002 : (expandRuns casesR05_002).length = 128 := rfl

def casesR05_003 : List Run := [(124938, 8), (124949, 8), (124960, 8), (124971, 8), (124982, 8), (125004, 1), (125015, 3), (125026, 5), (125037, 6), (125048, 8), (125059, 9), (125070, 10), (125081, 10), (125092, 10), (125103, 10), (125400, 1), (125411, 1), (125510, 1), (125521, 1), (125532, 2), (125543, 1), (125620, 1), (125631, 1), (125642, 2), (125653, 2), (125664, 2), (125675, 1), (125741, 1), (125752, 2), (125763, 2), (125774, 3), (125785, 4)]
theorem checkedR05_003 : seen (expandRuns casesR05_003) = true := runs_sound _ (by decide +kernel)
theorem orderR05_003 : certified 124933 125788 (expandRuns casesR05_003) := by unfold certified; decide +kernel
theorem lenR05_003 : (expandRuns casesR05_003).length = 140 := rfl

def casesR05_004 : List Run := [(125796, 3), (125807, 2), (125818, 1), (125862, 1), (125873, 2), (125884, 3), (125895, 4), (125906, 5), (125917, 4), (125928, 4), (125939, 3), (125950, 2), (125972, 1), (125983, 2), (125994, 3), (126005, 4), (126016, 5), (126027, 6), (126038, 6), (126049, 5), (126060, 5), (126071, 4), (126093, 1), (126104, 2), (126115, 3), (126126, 4), (126137, 5), (126148, 6), (126159, 7), (126170, 7), (126181, 7), (126192, 6)]
theorem checkedR05_004 : seen (expandRuns casesR05_004) = true := runs_sound _ (by decide +kernel)
theorem orderR05_004 : certified 125788 126197 (expandRuns casesR05_004) := by unfold certified; decide +kernel
theorem lenR05_004 : (expandRuns casesR05_004).length = 123 := rfl

def casesR05_005 : List Run := [(126214, 1), (126225, 2), (126236, 3), (126247, 5), (126258, 6), (126269, 7), (126280, 8), (126291, 8), (126302, 8), (126313, 8), (126335, 1), (126346, 2), (126357, 4), (126368, 5), (126379, 7), (126390, 8), (126401, 9), (126412, 10), (126423, 10), (126434, 10), (126731, 1), (126742, 1), (126753, 1), (126841, 1), (126852, 1), (126863, 1), (126874, 2), (126885, 1), (126951, 1), (126962, 1), (126973, 2), (126984, 2)]
theorem checkedR05_005 : seen (expandRuns casesR05_005) = true := runs_sound _ (by decide +kernel)
theorem orderR05_005 : certified 126197 126985 (expandRuns casesR05_005) := by unfold certified; decide +kernel
theorem lenR05_005 : (expandRuns casesR05_005).length = 137 := rfl

def casesR05_006 : List Run := [(126995, 3), (127006, 3), (127017, 2), (127028, 1), (127072, 1), (127083, 1), (127094, 2), (127105, 3), (127116, 3), (127127, 4), (127138, 3), (127149, 2), (127160, 2), (127193, 1), (127204, 2), (127215, 3), (127226, 3), (127237, 4), (127248, 5), (127259, 4), (127270, 4), (127281, 3), (127314, 1), (127325, 2), (127336, 3), (127347, 4), (127358, 5), (127369, 6), (127380, 6), (127391, 5), (127402, 5), (127424, 1)]
theorem checkedR05_006 : seen (expandRuns casesR05_006) = true := runs_sound _ (by decide +kernel)
theorem orderR05_006 : certified 126985 127424 (expandRuns casesR05_006) := by unfold certified; decide +kernel
theorem lenR05_006 : (expandRuns casesR05_006).length = 97 := rfl

def casesR05_007 : List Run := [(127435, 2), (127446, 3), (127457, 4), (127468, 5), (127479, 6), (127490, 7), (127501, 7), (127512, 7), (127523, 7), (127545, 1), (127556, 2), (127567, 3), (127578, 4), (127589, 5), (127600, 6), (127611, 7), (127622, 8), (127633, 8), (127644, 8), (127666, 1), (127677, 2), (127688, 3), (127699, 5), (127710, 6), (127721, 7), (127732, 8), (127743, 9), (127754, 10), (127765, 10), (128073, 1), (128084, 1), (128095, 1)]
theorem checkedR05_007 : seen (expandRuns casesR05_007) = true := runs_sound _ (by decide +kernel)
theorem orderR05_007 : certified 127424 128095 (expandRuns casesR05_007) := by unfold certified; decide +kernel
theorem lenR05_007 : (expandRuns casesR05_007).length = 164 := rfl

def casesR05_008 : List Run := [(128172, 1), (128183, 1), (128194, 1), (128205, 2), (128216, 2), (128227, 2), (128238, 1), (128293, 1), (128304, 1), (128315, 2), (128326, 2), (128337, 3), (128348, 3), (128359, 2), (128370, 1), (128403, 1), (128414, 1), (128425, 2), (128436, 2), (128447, 3), (128458, 3), (128469, 4), (128480, 3), (128491, 3), (128524, 1), (128535, 2), (128546, 2), (128557, 3), (128568, 4), (128579, 4), (128590, 5), (128601, 5)]
theorem checkedR05_008 : seen (expandRuns casesR05_008) = true := runs_sound _ (by decide +kernel)
theorem orderR05_008 : certified 128095 128605 (expandRuns casesR05_008) := by unfold certified; decide +kernel
theorem lenR05_008 : (expandRuns casesR05_008).length = 73 := rfl

def casesR05_009 : List Run := [(128612, 4), (128645, 1), (128656, 2), (128667, 3), (128678, 3), (128689, 4), (128700, 5), (128711, 6), (128722, 6), (128733, 6), (128766, 1), (128777, 2), (128788, 3), (128799, 4), (128810, 5), (128821, 6), (128832, 7), (128843, 7), (128854, 7), (128876, 1), (128887, 2), (128898, 3), (128909, 4), (128920, 5), (128931, 6), (128942, 7), (128953, 8), (128964, 8), (128975, 8), (128997, 1), (129008, 2), (129019, 3)]
theorem checkedR05_009 : seen (expandRuns casesR05_009) = true := runs_sound _ (by decide +kernel)
theorem orderR05_009 : certified 128605 129021 (expandRuns casesR05_009) := by unfold certified; decide +kernel
theorem lenR05_009 : (expandRuns casesR05_009).length = 140 := rfl

def casesR05_010 : List Run := [(129030, 4), (129041, 5), (129052, 6), (129063, 7), (129074, 8), (129085, 9), (129096, 10), (129404, 1), (129415, 1), (129426, 1), (129437, 1), (129448, 1), (129514, 1), (129525, 1), (129536, 1), (129547, 2), (129558, 2), (129569, 2), (129580, 1), (129624, 1), (129635, 1), (129646, 2), (129657, 2), (129668, 2), (129679, 3), (129690, 3), (129701, 2), (129734, 1), (129745, 1), (129756, 2), (129767, 2), (129778, 3)]
theorem checkedR05_010 : seen (expandRuns casesR05_010) = true := runs_sound _ (by decide +kernel)
theorem orderR05_010 : certified 129021 129780 (expandRuns casesR05_010) := by unfold certified; decide +kernel
theorem lenR05_010 : (expandRuns casesR05_010).length = 89 := rfl

def casesR05_011 : List Run := [(129789, 3), (129800, 4), (129811, 4), (129822, 3), (129855, 1), (129866, 1), (129877, 2), (129888, 3), (129899, 3), (129910, 4), (129921, 4), (129932, 5), (129943, 5), (129976, 1), (129987, 2), (129998, 2), (130009, 3), (130020, 4), (130031, 4), (130042, 5), (130053, 6), (130064, 6), (130097, 1), (130108, 2), (130119, 3), (130130, 4), (130141, 4), (130152, 5), (130163, 6), (130174, 7), (130185, 7), (130218, 1)]
theorem checkedR05_011 : seen (expandRuns casesR05_011) = true := runs_sound _ (by decide +kernel)
theorem orderR05_011 : certified 129780 130218 (expandRuns casesR05_011) := by unfold certified; decide +kernel
theorem lenR05_011 : (expandRuns casesR05_011).length = 115 := rfl

def casesR05_012 : List Run := [(130229, 2), (130240, 3), (130251, 4), (130262, 5), (130273, 6), (130284, 7), (130295, 8), (130306, 8), (130328, 1), (130339, 2), (130350, 3), (130361, 4), (130372, 5), (130383, 6), (130394, 7), (130405, 8), (130416, 9), (130427, 9), (130746, 1), (130757, 1), (130768, 1), (130779, 1), (130790, 1), (130845, 1), (130856, 1), (130867, 1), (130878, 1), (130889, 2), (130900, 2), (130911, 2), (130955, 1), (130966, 1)]
theorem checkedR05_012 : seen (expandRuns casesR05_012) = true := runs_sound _ (by decide +kernel)
theorem orderR05_012 : certified 130218 130966 (expandRuns casesR05_012) := by unfold certified; decide +kernel
theorem lenR05_012 : (expandRuns casesR05_012).length = 114 := rfl

def casesR05_013 : List Run := [(130977, 1), (130988, 2), (130999, 2), (131010, 2), (131021, 3), (131032, 3), (131076, 1), (131087, 1), (131098, 2), (131109, 2), (131120, 3), (131131, 3), (131142, 4), (131153, 4), (131186, 1), (131197, 1), (131208, 2), (131219, 2), (131230, 3), (131241, 3), (131252, 4), (131263, 4), (131274, 5), (131307, 1), (131318, 1), (131329, 2), (131340, 3), (131351, 3), (131362, 4), (131373, 5), (131384, 5), (131395, 6)]
theorem checkedR05_013 : seen (expandRuns casesR05_013) = true := runs_sound _ (by decide +kernel)
theorem orderR05_013 : certified 130966 131400 (expandRuns casesR05_013) := by unfold certified; decide +kernel
theorem lenR05_013 : (expandRuns casesR05_013).length = 88 := rfl

def casesR05_014 : List Run := [(131428, 1), (131439, 2), (131450, 2), (131461, 3), (131472, 4), (131483, 5), (131494, 5), (131505, 6), (131516, 7), (131549, 1), (131560, 2), (131571, 3), (131582, 4), (131593, 4), (131604, 5), (131615, 6), (131626, 7), (131637, 8), (131670, 1), (131681, 2), (131692, 3), (131703, 4), (131714, 5), (131725, 6), (131736, 7), (131747, 8), (131758, 9), (134805, 1), (134926, 1), (135047, 1), (135168, 2), (135179, 1)]
theorem checkedR05_014 : seen (expandRuns casesR05_014) = true := runs_sound _ (by decide +kernel)
theorem orderR05_014 : certified 131400 135179 (expandRuns casesR05_014) := by unfold certified; decide +kernel
theorem lenR05_014 : (expandRuns casesR05_014).length = 126 := rfl

def casesR05_015 : List Run := [(135289, 2), (135300, 3), (135410, 2), (135421, 5), (135432, 3), (135443, 1), (135531, 3), (135542, 6), (135553, 6), (135564, 5), (135575, 4), (135586, 3), (135597, 2), (135608, 1), (135652, 3), (135663, 6), (135674, 9), (135685, 9), (135696, 9), (135707, 9), (135718, 9), (135729, 9), (135740, 9), (135751, 9), (136026, 1), (136147, 1), (136257, 1), (136268, 2), (136378, 1), (136389, 2), (136400, 2), (136499, 1)]
theorem checkedR05_015 : seen (expandRuns casesR05_015) = true := runs_sound _ (by decide +kernel)
theorem orderR05_015 : certified 135179 136499 (expandRuns casesR05_015) := by unfold certified; decide +kernel
theorem lenR05_015 : (expandRuns casesR05_015).length = 138 := rfl

def casesR05_016 : List Run := [(136510, 3), (136521, 3), (136532, 1), (136620, 1), (136631, 3), (136642, 5), (136653, 3), (136664, 2), (136741, 2), (136752, 4), (136763, 6), (136774, 5), (136785, 4), (136796, 3), (136807, 2), (136818, 1), (136862, 2), (136873, 4), (136884, 6), (136895, 7), (136906, 7), (136917, 6), (136928, 6), (136939, 5), (136950, 5), (136961, 4), (136983, 2), (136994, 5), (137005, 7), (137016, 9), (137027, 9), (137038, 9)]
theorem checkedR05_016 : seen (expandRuns casesR05_016) = true := runs_sound _ (by decide +kernel)
theorem orderR05_016 : certified 136499 137046 (expandRuns casesR05_016) := by unfold certified; decide +kernel
theorem lenR05_016 : (expandRuns casesR05_016).length = 141 := rfl

def casesR05_017 : List Run := [(137049, 9), (137060, 9), (137071, 9), (137082, 9), (137368, 1), (137478, 1), (137489, 1), (137599, 1), (137610, 2), (137621, 1), (137709, 1), (137720, 2), (137731, 3), (137742, 3), (137753, 1), (137830, 1), (137841, 2), (137852, 3), (137863, 4), (137874, 3), (137885, 1), (137951, 1), (137962, 2), (137973, 4), (137984, 5), (137995, 4), (138006, 3), (138017, 2), (138028, 1), (138072, 1), (138083, 3), (138094, 4)]
theorem checkedR05_017 : seen (expandRuns casesR05_017) = true := runs_sound _ (by decide +kernel)
theorem orderR05_017 : certified 137046 138097 (expandRuns casesR05_017) := by unfold certified; decide +kernel
theorem lenR05_017 : (expandRuns casesR05_017).length = 97 := rfl

def casesR05_018 : List Run := [(138105, 6), (138116, 6), (138127, 5), (138138, 5), (138149, 4), (138160, 3), (138171, 3), (138193, 1), (138204, 3), (138215, 5), (138226, 7), (138237, 8), (138248, 7), (138259, 7), (138270, 7), (138281, 6), (138292, 6), (138314, 2), (138325, 4), (138336, 6), (138347, 8), (138358, 9), (138369, 9), (138380, 9), (138391, 9), (138402, 9), (138413, 9), (138699, 1), (138710, 1), (138809, 1), (138820, 1), (138831, 2)]
theorem checkedR05_018 : seen (expandRuns casesR05_018) = true := runs_sound _ (by decide +kernel)
theorem orderR05_018 : certified 138097 138832 (expandRuns casesR05_018) := by unfold certified; decide +kernel
theorem lenR05_018 : (expandRuns casesR05_018).length = 169 := rfl

def casesR05_019 : List Run := [(138842, 1), (138930, 1), (138941, 2), (138952, 2), (138963, 2), (139051, 1), (139062, 2), (139073, 3), (139084, 3), (139095, 2), (139106, 1), (139161, 1), (139172, 2), (139183, 3), (139194, 4), (139205, 4), (139216, 3), (139227, 2), (139238, 1), (139282, 1), (139293, 2), (139304, 3), (139315, 4), (139326, 5), (139337, 5), (139348, 4), (139359, 3), (139370, 3), (139381, 2), (139403, 1), (139414, 2), (139425, 4)]
theorem checkedR05_019 : seen (expandRuns casesR05_019) = true := runs_sound _ (by decide +kernel)
theorem orderR05_019 : certified 138832 139428 (expandRuns casesR05_019) := by unfold certified; decide +kernel
theorem lenR05_019 : (expandRuns casesR05_019).length = 79 := rfl

def casesR05_020 : List Run := [(139436, 5), (139447, 6), (139458, 6), (139469, 6), (139480, 5), (139491, 5), (139502, 4), (139524, 1), (139535, 3), (139546, 4), (139557, 6), (139568, 7), (139579, 8), (139590, 8), (139601, 7), (139612, 7), (139623, 7), (139645, 1), (139656, 3), (139667, 5), (139678, 6), (139689, 8), (139700, 9), (139711, 9), (139722, 9), (139733, 9), (139744, 9), (140041, 1), (140052, 1), (140151, 1), (140162, 1), (140173, 2)]
theorem checkedR05_020 : seen (expandRuns casesR05_020) = true := runs_sound _ (by decide +kernel)
theorem orderR05_020 : certified 139428 140174 (expandRuns casesR05_020) := by unfold certified; decide +kernel
theorem lenR05_020 : (expandRuns casesR05_020).length = 169 := rfl

def casesR05_021 : List Run := [(140184, 1), (140261, 1), (140272, 1), (140283, 2), (140294, 2), (140305, 2), (140316, 1), (140382, 1), (140393, 2), (140404, 2), (140415, 3), (140426, 3), (140437, 2), (140448, 1), (140503, 1), (140514, 2), (140525, 3), (140536, 4), (140547, 5), (140558, 4), (140569, 3), (140580, 2), (140591, 1), (140613, 1), (140624, 2), (140635, 3), (140646, 4), (140657, 5), (140668, 6), (140679, 5), (140690, 5), (140701, 4)]
theorem checkedR05_021 : seen (expandRuns casesR05_021) = true := runs_sound _ (by decide +kernel)
theorem orderR05_021 : certified 140174 140704 (expandRuns casesR05_021) := by unfold certified; decide +kernel
theorem lenR05_021 : (expandRuns casesR05_021).length = 84 := rfl

def casesR05_022 : List Run := [(140712, 3), (140734, 1), (140745, 2), (140756, 3), (140767, 4), (140778, 5), (140789, 6), (140800, 7), (140811, 6), (140822, 6), (140833, 5), (140855, 1), (140866, 2), (140877, 3), (140888, 5), (140899, 6), (140910, 7), (140921, 8), (140932, 8), (140943, 8), (140954, 7), (140976, 1), (140987, 2), (140998, 4), (141009, 5), (141020, 7), (141031, 8), (141042, 9), (141053, 9), (141064, 9), (141075, 9), (141372, 1)]
theorem checkedR05_022 : seen (expandRuns casesR05_022) = true := runs_sound _ (by decide +kernel)
theorem orderR05_022 : certified 140704 141372 (expandRuns casesR05_022) := by unfold certified; decide +kernel
theorem lenR05_022 : (expandRuns casesR05_022).length = 167 := rfl

def casesR05_023 : List Run := [(141383, 1), (141394, 1), (141482, 1), (141493, 1), (141504, 1), (141515, 2), (141526, 1), (141592, 1), (141603, 1), (141614, 2), (141625, 2), (141636, 3), (141647, 2), (141658, 1), (141713, 1), (141724, 1), (141735, 2), (141746, 3), (141757, 3), (141768, 4), (141779, 3), (141790, 2), (141801, 1), (141834, 1), (141845, 2), (141856, 3), (141867, 3), (141878, 4), (141889, 5), (141900, 4), (141911, 3), (141922, 3)]
theorem checkedR05_023 : seen (expandRuns casesR05_023) = true := runs_sound _ (by decide +kernel)
theorem orderR05_023 : certified 141372 141924 (expandRuns casesR05_023) := by unfold certified; decide +kernel
theorem lenR05_023 : (expandRuns casesR05_023).length = 68 := rfl

def chunkR05 : List Nat := ((((expandRuns casesR05_000 ++ (expandRuns casesR05_001 ++ expandRuns casesR05_002)) ++ (expandRuns casesR05_003 ++ (expandRuns casesR05_004 ++ expandRuns casesR05_005))) ++ ((expandRuns casesR05_006 ++ (expandRuns casesR05_007 ++ expandRuns casesR05_008)) ++ (expandRuns casesR05_009 ++ (expandRuns casesR05_010 ++ expandRuns casesR05_011)))) ++ (((expandRuns casesR05_012 ++ (expandRuns casesR05_013 ++ expandRuns casesR05_014)) ++ (expandRuns casesR05_015 ++ (expandRuns casesR05_016 ++ expandRuns casesR05_017))) ++ ((expandRuns casesR05_018 ++ (expandRuns casesR05_019 ++ expandRuns casesR05_020)) ++ (expandRuns casesR05_021 ++ (expandRuns casesR05_022 ++ expandRuns casesR05_023)))))
theorem chunkSoundR05 : seen chunkR05 = true :=
  (seen_append (seen_append (seen_append (seen_append checkedR05_000 (seen_append checkedR05_001 checkedR05_002)) (seen_append checkedR05_003 (seen_append checkedR05_004 checkedR05_005))) (seen_append (seen_append checkedR05_006 (seen_append checkedR05_007 checkedR05_008)) (seen_append checkedR05_009 (seen_append checkedR05_010 checkedR05_011)))) (seen_append (seen_append (seen_append checkedR05_012 (seen_append checkedR05_013 checkedR05_014)) (seen_append checkedR05_015 (seen_append checkedR05_016 checkedR05_017))) (seen_append (seen_append checkedR05_018 (seen_append checkedR05_019 checkedR05_020)) (seen_append checkedR05_021 (seen_append checkedR05_022 checkedR05_023)))))
theorem chunkOrderR05 : certified 123213 141924 chunkR05 :=
  (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR05_000 (certified_append (by decide) (by decide) orderR05_001 orderR05_002)) (certified_append (by decide) (by decide) orderR05_003 (certified_append (by decide) (by decide) orderR05_004 orderR05_005))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR05_006 (certified_append (by decide) (by decide) orderR05_007 orderR05_008)) (certified_append (by decide) (by decide) orderR05_009 (certified_append (by decide) (by decide) orderR05_010 orderR05_011)))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR05_012 (certified_append (by decide) (by decide) orderR05_013 orderR05_014)) (certified_append (by decide) (by decide) orderR05_015 (certified_append (by decide) (by decide) orderR05_016 orderR05_017))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR05_018 (certified_append (by decide) (by decide) orderR05_019 orderR05_020)) (certified_append (by decide) (by decide) orderR05_021 (certified_append (by decide) (by decide) orderR05_022 orderR05_023)))))
theorem chunkLenR05 : chunkR05.length = 2913 := by
  simp only [chunkR05,List.length_append,lenR05_000,lenR05_001,lenR05_002,lenR05_003,lenR05_004,lenR05_005,lenR05_006,lenR05_007,lenR05_008,lenR05_009,lenR05_010,lenR05_011,lenR05_012,lenR05_013,lenR05_014,lenR05_015,lenR05_016,lenR05_017,lenR05_018,lenR05_019,lenR05_020,lenR05_021,lenR05_022,lenR05_023]
end Sylvester
