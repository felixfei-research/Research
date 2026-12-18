import SylvesterQuantRuns

namespace Sylvester
set_option maxRecDepth 2200
set_option maxHeartbeats 8000000

def casesR20_000 : List Run := [(699204, 2), (699215, 2), (699226, 2), (699237, 2), (699248, 1), (700403, 1), (700414, 1), (700425, 1), (700436, 1), (700447, 1), (700513, 1), (700524, 1), (700535, 1), (700546, 2), (700557, 2), (700568, 2), (700579, 2), (700623, 1), (700634, 1), (700645, 2), (700656, 2), (700667, 2), (700678, 3), (700689, 3), (700700, 3), (701745, 1), (701756, 1), (701767, 1), (701778, 1), (701789, 1), (701844, 1), (701855, 1)]
theorem checkedR20_000 : seen (expandRuns casesR20_000) = true := runs_sound _ (by decide +kernel)
theorem orderR20_000 : certified 699193 701855 (expandRuns casesR20_000) := by unfold certified; decide +kernel
theorem lenR20_000 : (expandRuns casesR20_000).length = 49 := rfl

def casesR20_001 : List Run := [(701866, 1), (701877, 1), (701888, 2), (701899, 2), (701910, 2), (701954, 1), (701965, 1), (701976, 1), (701987, 2), (701998, 2), (702009, 2), (702020, 3), (702031, 3), (709698, 1), (711040, 1), (711051, 1), (711150, 1), (711161, 1), (711172, 2), (712371, 1), (712382, 1), (712393, 1), (712481, 1), (712492, 1), (712503, 1), (712514, 2), (712525, 1), (712591, 1), (712602, 1), (712613, 2), (712624, 2), (712635, 3)]
theorem checkedR20_001 : seen (expandRuns casesR20_001) = true := runs_sound _ (by decide +kernel)
theorem orderR20_001 : certified 701855 712637 (expandRuns casesR20_001) := by unfold certified; decide +kernel
theorem lenR20_001 : (expandRuns casesR20_001).length = 48 := rfl

def casesR20_002 : List Run := [(712646, 3), (712657, 2), (712668, 2), (712679, 1), (713713, 1), (713724, 1), (713735, 1), (713812, 1), (713823, 1), (713834, 1), (713845, 2), (713856, 2), (713867, 2), (713878, 1), (713933, 1), (713944, 1), (713955, 2), (713966, 2), (713977, 3), (713988, 3), (713999, 3), (714010, 2), (714043, 1), (714054, 1), (714065, 2), (714076, 2), (714087, 3), (714098, 3), (714109, 4), (714120, 4), (714131, 4), (715044, 1)]
theorem checkedR20_002 : seen (expandRuns casesR20_002) = true := runs_sound _ (by decide +kernel)
theorem orderR20_002 : certified 712637 715044 (expandRuns casesR20_002) := by unfold certified; decide +kernel
theorem lenR20_002 : (expandRuns casesR20_002).length = 63 := rfl

def casesR20_003 : List Run := [(715055, 1), (715066, 1), (715077, 1), (715088, 1), (715154, 1), (715165, 1), (715176, 1), (715187, 2), (715198, 2), (715209, 2), (715220, 1), (715264, 1), (715275, 1), (715286, 2), (715297, 2), (715308, 2), (715319, 3), (715330, 3), (715341, 3), (715374, 1), (715385, 1), (715396, 2), (715407, 2), (715418, 3), (715429, 3), (715440, 4), (715451, 4), (715462, 4), (715495, 1), (715506, 1), (715517, 2), (715528, 3)]
theorem checkedR20_003 : seen (expandRuns casesR20_003) = true := runs_sound _ (by decide +kernel)
theorem orderR20_003 : certified 715044 715530 (expandRuns casesR20_003) := by unfold certified; decide +kernel
theorem lenR20_003 : (expandRuns casesR20_003).length = 62 := rfl

def casesR20_004 : List Run := [(715539, 3), (715550, 4), (715561, 4), (715572, 5), (715583, 5), (716386, 1), (716397, 1), (716408, 1), (716419, 1), (716430, 1), (716485, 1), (716496, 1), (716507, 1), (716518, 1), (716529, 2), (716540, 2), (716551, 2), (716595, 1), (716606, 1), (716617, 1), (716628, 2), (716639, 2), (716650, 2), (716661, 3), (716672, 3), (716716, 1), (716727, 1), (716738, 2), (716749, 2), (716760, 3), (716771, 3), (716782, 4)]
theorem checkedR20_004 : seen (expandRuns casesR20_004) = true := runs_sound _ (by decide +kernel)
theorem orderR20_004 : certified 715530 716785 (expandRuns casesR20_004) := by unfold certified; decide +kernel
theorem lenR20_004 : (expandRuns casesR20_004).length = 67 := rfl

def casesR20_005 : List Run := [(716793, 4), (716826, 1), (716837, 1), (716848, 2), (716859, 2), (716870, 3), (716881, 3), (716892, 4), (716903, 4), (716914, 5), (724339, 1), (724449, 1), (724460, 1), (725681, 1), (725692, 1), (725791, 1), (725802, 1), (725813, 2), (725901, 1), (725912, 1), (725923, 2), (725934, 2), (725945, 1), (727012, 1), (727023, 1), (727034, 1), (727122, 1), (727133, 1), (727144, 1), (727155, 2), (727166, 1), (727232, 1)]
theorem checkedR20_005 : seen (expandRuns casesR20_005) = true := runs_sound _ (by decide +kernel)
theorem orderR20_005 : certified 716785 727232 (expandRuns casesR20_005) := by unfold certified; decide +kernel
theorem lenR20_005 : (expandRuns casesR20_005).length = 55 := rfl

def casesR20_006 : List Run := [(727243, 1), (727254, 2), (727265, 2), (727276, 3), (727287, 2), (727298, 1), (727353, 1), (727364, 1), (727375, 2), (727386, 3), (727397, 3), (727408, 4), (727419, 3), (727430, 3), (727441, 2), (728354, 1), (728365, 1), (728376, 1), (728453, 1), (728464, 1), (728475, 1), (728486, 2), (728497, 2), (728508, 1), (728574, 1), (728585, 1), (728596, 2), (728607, 2), (728618, 3), (728629, 3), (728640, 2), (728651, 1)]
theorem checkedR20_006 : seen (expandRuns casesR20_006) = true := runs_sound _ (by decide +kernel)
theorem orderR20_006 : certified 727232 728651 (expandRuns casesR20_006) := by unfold certified; decide +kernel
theorem lenR20_006 : (expandRuns casesR20_006).length = 59 := rfl

def casesR20_007 : List Run := [(728684, 1), (728695, 1), (728706, 2), (728717, 2), (728728, 3), (728739, 3), (728750, 4), (728761, 4), (728772, 3), (728805, 1), (728816, 2), (728827, 2), (728838, 3), (728849, 4), (728860, 4), (728871, 5), (728882, 5), (728893, 5), (729685, 1), (729696, 1), (729707, 1), (729718, 1), (729795, 1), (729806, 1), (729817, 1), (729828, 2), (729839, 2), (729850, 2), (729861, 1), (729905, 1), (729916, 1), (729927, 2)]
theorem checkedR20_007 : seen (expandRuns casesR20_007) = true := runs_sound _ (by decide +kernel)
theorem orderR20_007 : certified 728651 729928 (expandRuns casesR20_007) := by unfold certified; decide +kernel
theorem lenR20_007 : (expandRuns casesR20_007).length = 72 := rfl

def casesR20_008 : List Run := [(729938, 2), (729949, 2), (729960, 3), (729971, 3), (729982, 2), (730015, 1), (730026, 1), (730037, 2), (730048, 2), (730059, 3), (730070, 3), (730081, 4), (730092, 4), (730103, 4), (730136, 1), (730147, 1), (730158, 2), (730169, 3), (730180, 3), (730191, 4), (730202, 4), (730213, 5), (730224, 5), (730257, 1), (730268, 2), (730279, 2), (730290, 3), (730301, 4), (730312, 4), (730323, 5), (730334, 6), (730345, 6)]
theorem checkedR20_008 : seen (expandRuns casesR20_008) = true := runs_sound _ (by decide +kernel)
theorem orderR20_008 : certified 729928 730350 (expandRuns casesR20_008) := by unfold certified; decide +kernel
theorem lenR20_008 : (expandRuns casesR20_008).length = 97 := rfl

def casesR20_009 : List Run := [(731027, 1), (731038, 1), (731049, 1), (731060, 1), (731071, 1), (731126, 1), (731137, 1), (731148, 1), (731159, 1), (731170, 2), (731181, 2), (731192, 2), (731236, 1), (731247, 1), (731258, 1), (731269, 2), (731280, 2), (731291, 2), (731302, 3), (731313, 3), (731357, 1), (731368, 1), (731379, 2), (731390, 2), (731401, 3), (731412, 3), (731423, 4), (731434, 4), (731467, 1), (731478, 1), (731489, 2), (731500, 2)]
theorem checkedR20_009 : seen (expandRuns casesR20_009) = true := runs_sound _ (by decide +kernel)
theorem orderR20_009 : certified 730350 731501 (expandRuns casesR20_009) := by unfold certified; decide +kernel
theorem lenR20_009 : (expandRuns casesR20_009).length = 56 := rfl

def casesR20_010 : List Run := [(731511, 3), (731522, 3), (731533, 4), (731544, 4), (731555, 5), (731588, 1), (731599, 1), (731610, 2), (731621, 3), (731632, 3), (731643, 4), (731654, 5), (731665, 5), (731676, 6), (731709, 1), (731720, 2), (731731, 2), (731742, 3), (731753, 4), (731764, 5), (731775, 5), (731786, 6), (731797, 7), (738980, 1), (739090, 1), (739101, 1), (739211, 1), (739222, 2), (740322, 1), (740333, 1), (740432, 1), (740443, 1)]
theorem checkedR20_010 : seen (expandRuns casesR20_010) = true := runs_sound _ (by decide +kernel)
theorem orderR20_010 : certified 731501 740443 (expandRuns casesR20_010) := by unfold certified; decide +kernel
theorem lenR20_010 : (expandRuns casesR20_010).length = 94 := rfl

def casesR20_011 : List Run := [(740454, 2), (740542, 1), (740553, 1), (740564, 2), (740575, 2), (740663, 1), (740674, 2), (740685, 2), (740696, 3), (740707, 2), (740784, 1), (740795, 2), (740806, 3), (740817, 4), (740828, 4), (740839, 3), (740850, 2), (740861, 1), (741653, 1), (741664, 1), (741675, 1), (741763, 1), (741774, 1), (741785, 1), (741796, 2), (741873, 1), (741884, 1), (741895, 2), (741906, 2), (741917, 3), (741928, 2), (741994, 1)]
theorem checkedR20_011 : seen (expandRuns casesR20_011) = true := runs_sound _ (by decide +kernel)
theorem orderR20_011 : certified 740443 741994 (expandRuns casesR20_011) := by unfold certified; decide +kernel
theorem lenR20_011 : (expandRuns casesR20_011).length = 58 := rfl

def casesR20_012 : List Run := [(742005, 1), (742016, 2), (742027, 3), (742038, 3), (742049, 3), (742060, 2), (742071, 1), (742115, 1), (742126, 2), (742137, 3), (742148, 3), (742159, 4), (742170, 5), (742181, 4), (742192, 4), (742203, 3), (742236, 1), (742247, 2), (742258, 3), (742269, 4), (742280, 5), (742291, 6), (742302, 6), (742313, 6), (742324, 6), (742995, 1), (743006, 1), (743017, 1), (743094, 1), (743105, 1), (743116, 1), (743127, 2)]
theorem checkedR20_012 : seen (expandRuns casesR20_012) = true := runs_sound _ (by decide +kernel)
theorem orderR20_012 : certified 741994 743128 (expandRuns casesR20_012) := by unfold certified; decide +kernel
theorem lenR20_012 : (expandRuns casesR20_012).length = 91 := rfl

def casesR20_013 : List Run := [(743138, 2), (743149, 1), (743215, 1), (743226, 1), (743237, 2), (743248, 2), (743259, 3), (743270, 2), (743281, 1), (743325, 1), (743336, 1), (743347, 2), (743358, 2), (743369, 3), (743380, 3), (743391, 4), (743402, 3), (743413, 2), (743446, 1), (743457, 2), (743468, 2), (743479, 3), (743490, 4), (743501, 4), (743512, 5), (743523, 5), (743534, 4), (743567, 1), (743578, 2), (743589, 3), (743600, 3), (743611, 4)]
theorem checkedR20_013 : seen (expandRuns casesR20_013) = true := runs_sound _ (by decide +kernel)
theorem orderR20_013 : certified 743128 743614 (expandRuns casesR20_013) := by unfold certified; decide +kernel
theorem lenR20_013 : (expandRuns casesR20_013).length = 79 := rfl

def casesR20_014 : List Run := [(743622, 5), (743633, 6), (743644, 6), (743655, 6), (743688, 1), (743699, 2), (743710, 3), (743721, 4), (743732, 5), (743743, 6), (743754, 7), (743765, 7), (743776, 8), (744326, 1), (744337, 1), (744348, 1), (744359, 1), (744436, 1), (744447, 1), (744458, 1), (744469, 2), (744480, 2), (744491, 1), (744546, 1), (744557, 1), (744568, 2), (744579, 2), (744590, 2), (744601, 3), (744612, 3), (744623, 2), (744656, 1)]
theorem checkedR20_014 : seen (expandRuns casesR20_014) = true := runs_sound _ (by decide +kernel)
theorem orderR20_014 : certified 743614 744656 (expandRuns casesR20_014) := by unfold certified; decide +kernel
theorem lenR20_014 : (expandRuns casesR20_014).length = 95 := rfl

def casesR20_015 : List Run := [(744667, 1), (744678, 2), (744689, 2), (744700, 3), (744711, 3), (744722, 4), (744733, 4), (744744, 3), (744777, 1), (744788, 1), (744799, 2), (744810, 3), (744821, 3), (744832, 4), (744843, 4), (744854, 5), (744865, 5), (744898, 1), (744909, 2), (744920, 2), (744931, 3), (744942, 4), (744953, 4), (744964, 5), (744975, 6), (744986, 6), (745019, 1), (745030, 2), (745041, 3), (745052, 4), (745063, 4), (745074, 5)]
theorem checkedR20_015 : seen (expandRuns casesR20_015) = true := runs_sound _ (by decide +kernel)
theorem orderR20_015 : certified 744656 745078 (expandRuns casesR20_015) := by unfold certified; decide +kernel
theorem lenR20_015 : (expandRuns casesR20_015).length = 102 := rfl

def casesR20_016 : List Run := [(745085, 6), (745096, 7), (745107, 7), (745140, 1), (745151, 2), (745162, 3), (745173, 4), (745184, 5), (745195, 6), (745206, 7), (745217, 8), (745228, 8), (745668, 1), (745679, 1), (745690, 1), (745701, 1), (745767, 1), (745778, 1), (745789, 1), (745800, 1), (745811, 2), (745822, 2), (745833, 2), (745877, 1), (745888, 1), (745899, 1), (745910, 2), (745921, 2), (745932, 2), (745943, 3), (745954, 3), (745998, 1)]
theorem checkedR20_016 : seen (expandRuns casesR20_016) = true := runs_sound _ (by decide +kernel)
theorem orderR20_016 : certified 745078 745998 (expandRuns casesR20_016) := by unfold certified; decide +kernel
theorem lenR20_016 : (expandRuns casesR20_016).length = 94 := rfl

def casesR20_017 : List Run := [(746009, 1), (746020, 2), (746031, 2), (746042, 3), (746053, 3), (746064, 4), (746075, 4), (746108, 1), (746119, 1), (746130, 2), (746141, 2), (746152, 3), (746163, 3), (746174, 4), (746185, 4), (746196, 5), (746229, 1), (746240, 1), (746251, 2), (746262, 3), (746273, 3), (746284, 4), (746295, 5), (746306, 5), (746317, 6), (746350, 1), (746361, 2), (746372, 2), (746383, 3), (746394, 4), (746405, 5), (746416, 5)]
theorem checkedR20_017 : seen (expandRuns casesR20_017) = true := runs_sound _ (by decide +kernel)
theorem orderR20_017 : certified 745998 746420 (expandRuns casesR20_017) := by unfold certified; decide +kernel
theorem lenR20_017 : (expandRuns casesR20_017).length = 96 := rfl

def casesR20_018 : List Run := [(746427, 6), (746438, 7), (746471, 1), (746482, 2), (746493, 3), (746504, 4), (746515, 4), (746526, 5), (746537, 6), (746548, 7), (746559, 8), (746592, 1), (746603, 2), (746614, 3), (746625, 4), (746636, 5), (746647, 6), (746658, 7), (746669, 8), (746680, 9), (753621, 1), (753731, 1), (753742, 1), (753852, 1), (753863, 2), (753973, 1), (753984, 2), (754963, 1), (754974, 1), (755073, 1), (755084, 1), (755095, 2)]
theorem checkedR20_018 : seen (expandRuns casesR20_018) = true := runs_sound _ (by decide +kernel)
theorem orderR20_018 : certified 746420 755096 (expandRuns casesR20_018) := by unfold certified; decide +kernel
theorem lenR20_018 : (expandRuns casesR20_018).length = 113 := rfl

def casesR20_019 : List Run := [(755183, 1), (755194, 1), (755205, 2), (755216, 2), (755304, 1), (755315, 2), (755326, 2), (755337, 3), (755348, 1), (755425, 1), (755436, 2), (755447, 3), (755458, 4), (755469, 3), (755480, 1), (755535, 1), (755546, 2), (755557, 3), (755568, 4), (755579, 5), (755590, 5), (755601, 4), (755612, 3), (755623, 2), (755634, 1), (756294, 1), (756305, 1), (756316, 1), (756404, 1), (756415, 1), (756426, 1), (756437, 2)]
theorem checkedR20_019 : seen (expandRuns casesR20_019) = true := runs_sound _ (by decide +kernel)
theorem orderR20_019 : certified 755096 756438 (expandRuns casesR20_019) := by unfold certified; decide +kernel
theorem lenR20_019 : (expandRuns casesR20_019).length = 67 := rfl

def casesR20_020 : List Run := [(756514, 1), (756525, 1), (756536, 2), (756547, 2), (756558, 3), (756569, 1), (756635, 1), (756646, 1), (756657, 2), (756668, 3), (756679, 3), (756690, 3), (756701, 1), (756756, 1), (756767, 2), (756778, 3), (756789, 3), (756800, 4), (756811, 4), (756822, 3), (756833, 2), (756844, 1), (756877, 1), (756888, 2), (756899, 3), (756910, 4), (756921, 5), (756932, 6), (756943, 5), (756954, 5), (756965, 4), (756987, 1)]
theorem checkedR20_020 : seen (expandRuns casesR20_020) = true := runs_sound _ (by decide +kernel)
theorem orderR20_020 : certified 756438 756987 (expandRuns casesR20_020) := by unfold certified; decide +kernel
theorem lenR20_020 : (expandRuns casesR20_020).length = 83 := rfl

def casesR20_021 : List Run := [(756998, 2), (757009, 3), (757020, 4), (757031, 5), (757042, 6), (757053, 7), (757064, 7), (757075, 7), (757086, 7), (757636, 1), (757647, 1), (757658, 1), (757735, 1), (757746, 1), (757757, 1), (757768, 2), (757779, 2), (757790, 1), (757856, 1), (757867, 1), (757878, 2), (757889, 2), (757900, 3), (757911, 2), (757922, 1), (757966, 1), (757977, 1), (757988, 2), (757999, 2), (758010, 3), (758021, 3), (758032, 3)]
theorem checkedR20_021 : seen (expandRuns casesR20_021) = true := runs_sound _ (by decide +kernel)
theorem orderR20_021 : certified 756987 758034 (expandRuns casesR20_021) := by unfold certified; decide +kernel
theorem lenR20_021 : (expandRuns casesR20_021).length = 86 := rfl

def casesR20_022 : List Run := [(758043, 2), (758054, 1), (758087, 1), (758098, 2), (758109, 2), (758120, 3), (758131, 4), (758142, 4), (758153, 5), (758164, 4), (758175, 3), (758208, 1), (758219, 2), (758230, 3), (758241, 3), (758252, 4), (758263, 5), (758274, 6), (758285, 6), (758296, 5), (758329, 1), (758340, 2), (758351, 3), (758362, 4), (758373, 5), (758384, 6), (758395, 7), (758406, 7), (758417, 7), (758439, 1), (758450, 2), (758461, 3)]
theorem checkedR20_022 : seen (expandRuns casesR20_022) = true := runs_sound _ (by decide +kernel)
theorem orderR20_022 : certified 758034 758463 (expandRuns casesR20_022) := by unfold certified; decide +kernel
theorem lenR20_022 : (expandRuns casesR20_022).length = 114 := rfl

def casesR20_023 : List Run := [(758472, 4), (758483, 5), (758494, 6), (758505, 7), (758516, 8), (758527, 8), (758538, 9), (758560, 1), (758571, 2), (758582, 3), (758593, 4), (758604, 5), (758615, 6), (758626, 7), (758637, 8), (758648, 9), (758659, 10), (758967, 1), (758978, 1), (758989, 1), (759000, 1), (759077, 1), (759088, 1), (759099, 1), (759110, 2), (759121, 2), (759132, 1), (759187, 1), (759198, 1), (759209, 2), (759220, 2), (759231, 2)]
theorem checkedR20_023 : seen (expandRuns casesR20_023) = true := runs_sound _ (by decide +kernel)
theorem orderR20_023 : certified 758463 759232 (expandRuns casesR20_023) := by unfold certified; decide +kernel
theorem lenR20_023 : (expandRuns casesR20_023).length = 122 := rfl

def chunkR20 : List Nat := ((((expandRuns casesR20_000 ++ (expandRuns casesR20_001 ++ expandRuns casesR20_002)) ++ (expandRuns casesR20_003 ++ (expandRuns casesR20_004 ++ expandRuns casesR20_005))) ++ ((expandRuns casesR20_006 ++ (expandRuns casesR20_007 ++ expandRuns casesR20_008)) ++ (expandRuns casesR20_009 ++ (expandRuns casesR20_010 ++ expandRuns casesR20_011)))) ++ (((expandRuns casesR20_012 ++ (expandRuns casesR20_013 ++ expandRuns casesR20_014)) ++ (expandRuns casesR20_015 ++ (expandRuns casesR20_016 ++ expandRuns casesR20_017))) ++ ((expandRuns casesR20_018 ++ (expandRuns casesR20_019 ++ expandRuns casesR20_020)) ++ (expandRuns casesR20_021 ++ (expandRuns casesR20_022 ++ expandRuns casesR20_023)))))
theorem chunkSoundR20 : seen chunkR20 = true :=
  (seen_append (seen_append (seen_append (seen_append checkedR20_000 (seen_append checkedR20_001 checkedR20_002)) (seen_append checkedR20_003 (seen_append checkedR20_004 checkedR20_005))) (seen_append (seen_append checkedR20_006 (seen_append checkedR20_007 checkedR20_008)) (seen_append checkedR20_009 (seen_append checkedR20_010 checkedR20_011)))) (seen_append (seen_append (seen_append checkedR20_012 (seen_append checkedR20_013 checkedR20_014)) (seen_append checkedR20_015 (seen_append checkedR20_016 checkedR20_017))) (seen_append (seen_append checkedR20_018 (seen_append checkedR20_019 checkedR20_020)) (seen_append checkedR20_021 (seen_append checkedR20_022 checkedR20_023)))))
theorem chunkOrderR20 : certified 699193 759232 chunkR20 :=
  (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR20_000 (certified_append (by decide) (by decide) orderR20_001 orderR20_002)) (certified_append (by decide) (by decide) orderR20_003 (certified_append (by decide) (by decide) orderR20_004 orderR20_005))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR20_006 (certified_append (by decide) (by decide) orderR20_007 orderR20_008)) (certified_append (by decide) (by decide) orderR20_009 (certified_append (by decide) (by decide) orderR20_010 orderR20_011)))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR20_012 (certified_append (by decide) (by decide) orderR20_013 orderR20_014)) (certified_append (by decide) (by decide) orderR20_015 (certified_append (by decide) (by decide) orderR20_016 orderR20_017))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR20_018 (certified_append (by decide) (by decide) orderR20_019 orderR20_020)) (certified_append (by decide) (by decide) orderR20_021 (certified_append (by decide) (by decide) orderR20_022 orderR20_023)))))
theorem chunkLenR20 : chunkR20.length = 1922 := by
  simp only [chunkR20,List.length_append,lenR20_000,lenR20_001,lenR20_002,lenR20_003,lenR20_004,lenR20_005,lenR20_006,lenR20_007,lenR20_008,lenR20_009,lenR20_010,lenR20_011,lenR20_012,lenR20_013,lenR20_014,lenR20_015,lenR20_016,lenR20_017,lenR20_018,lenR20_019,lenR20_020,lenR20_021,lenR20_022,lenR20_023]
end Sylvester
