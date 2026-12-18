import SylvesterQuantRuns

namespace Sylvester
set_option maxRecDepth 2200
set_option maxHeartbeats 8000000

def casesR18_000 : List Run := [(594253, 1), (594264, 2), (594275, 2), (594286, 3), (594297, 3), (594308, 1), (594374, 1), (594385, 2), (594396, 3), (594407, 4), (594418, 4), (594429, 3), (594440, 2), (594451, 1), (594484, 1), (594495, 2), (594506, 3), (594517, 4), (594528, 5), (594539, 6), (594550, 5), (594561, 5), (594572, 4), (594583, 4), (594605, 1), (594616, 2), (594627, 3), (594638, 4), (594649, 5), (594660, 6), (594671, 7), (594682, 7)]
theorem checkedR18_000 : seen (expandRuns casesR18_000) = true := runs_sound _ (by decide +kernel)
theorem orderR18_000 : certified 594176 594688 (expandRuns casesR18_000) := by unfold certified; decide +kernel
theorem lenR18_000 : (expandRuns casesR18_000).length = 106 := rfl

def casesR18_001 : List Run := [(594693, 7), (594704, 7), (594726, 1), (594737, 2), (594748, 3), (594759, 5), (594770, 6), (594781, 7), (594792, 8), (594803, 9), (594814, 9), (594825, 9), (595243, 1), (595254, 1), (595265, 1), (595353, 1), (595364, 1), (595375, 1), (595386, 2), (595397, 1), (595463, 1), (595474, 1), (595485, 2), (595496, 2), (595507, 3), (595518, 2), (595529, 1), (595584, 1), (595595, 1), (595606, 2), (595617, 3), (595628, 3)]
theorem checkedR18_001 : seen (expandRuns casesR18_001) = true := runs_sound _ (by decide +kernel)
theorem orderR18_001 : certified 594688 595630 (expandRuns casesR18_001) := by unfold certified; decide +kernel
theorem lenR18_001 : (expandRuns casesR18_001).length = 104 := rfl

def casesR18_002 : List Run := [(595639, 3), (595650, 2), (595661, 1), (595705, 1), (595716, 2), (595727, 3), (595738, 3), (595749, 4), (595760, 5), (595771, 4), (595782, 3), (595793, 3), (595826, 1), (595837, 2), (595848, 3), (595859, 4), (595870, 5), (595881, 6), (595892, 6), (595903, 5), (595914, 5), (595936, 1), (595947, 2), (595958, 3), (595969, 4), (595980, 5), (595991, 6), (596002, 7), (596013, 7), (596024, 7), (596035, 7), (596057, 1)]
theorem checkedR18_002 : seen (expandRuns casesR18_002) = true := runs_sound _ (by decide +kernel)
theorem orderR18_002 : certified 595630 596057 (expandRuns casesR18_002) := by unfold certified; decide +kernel
theorem lenR18_002 : (expandRuns casesR18_002).length = 121 := rfl

def casesR18_003 : List Run := [(596068, 2), (596079, 3), (596090, 4), (596101, 5), (596112, 6), (596123, 7), (596134, 8), (596145, 9), (596156, 9), (596178, 1), (596189, 2), (596200, 3), (596211, 5), (596222, 6), (596233, 7), (596244, 8), (596255, 9), (596266, 10), (596277, 10), (596585, 1), (596596, 1), (596607, 1), (596684, 1), (596695, 1), (596706, 1), (596717, 2), (596728, 2), (596739, 1), (596805, 1), (596816, 1), (596827, 2), (596838, 2)]
theorem checkedR18_003 : seen (expandRuns casesR18_003) = true := runs_sound _ (by decide +kernel)
theorem orderR18_003 : certified 596057 596839 (expandRuns casesR18_003) := by unfold certified; decide +kernel
theorem lenR18_003 : (expandRuns casesR18_003).length = 131 := rfl

def casesR18_004 : List Run := [(596849, 3), (596860, 2), (596871, 1), (596915, 1), (596926, 1), (596937, 2), (596948, 2), (596959, 3), (596970, 3), (596981, 4), (596992, 3), (597003, 2), (597036, 1), (597047, 2), (597058, 2), (597069, 3), (597080, 4), (597091, 4), (597102, 5), (597113, 4), (597124, 4), (597157, 1), (597168, 2), (597179, 3), (597190, 3), (597201, 4), (597212, 5), (597223, 6), (597234, 6), (597245, 6), (597278, 1), (597289, 2)]
theorem checkedR18_004 : seen (expandRuns casesR18_004) = true := runs_sound _ (by decide +kernel)
theorem orderR18_004 : certified 596839 597290 (expandRuns casesR18_004) := by unfold certified; decide +kernel
theorem lenR18_004 : (expandRuns casesR18_004).length = 95 := rfl

def casesR18_005 : List Run := [(597300, 3), (597311, 4), (597322, 5), (597333, 6), (597344, 7), (597355, 7), (597366, 7), (597388, 1), (597399, 2), (597410, 3), (597421, 4), (597432, 5), (597443, 6), (597454, 7), (597465, 8), (597476, 8), (597487, 9), (597509, 1), (597520, 2), (597531, 3), (597542, 4), (597553, 5), (597564, 6), (597575, 7), (597586, 8), (597597, 9), (597608, 10), (597916, 1), (597927, 1), (597938, 1), (597949, 1), (598026, 1)]
theorem checkedR18_005 : seen (expandRuns casesR18_005) = true := runs_sound _ (by decide +kernel)
theorem orderR18_005 : certified 597290 598026 (expandRuns casesR18_005) := by unfold certified; decide +kernel
theorem lenR18_005 : (expandRuns casesR18_005).length = 152 := rfl

def casesR18_006 : List Run := [(598037, 1), (598048, 1), (598059, 2), (598070, 2), (598081, 1), (598136, 1), (598147, 1), (598158, 2), (598169, 2), (598180, 2), (598191, 3), (598202, 3), (598213, 2), (598246, 1), (598257, 1), (598268, 2), (598279, 2), (598290, 3), (598301, 3), (598312, 4), (598323, 4), (598334, 3), (598367, 1), (598378, 1), (598389, 2), (598400, 3), (598411, 3), (598422, 4), (598433, 4), (598444, 5), (598455, 5), (598488, 1)]
theorem checkedR18_006 : seen (expandRuns casesR18_006) = true := runs_sound _ (by decide +kernel)
theorem orderR18_006 : certified 598026 598488 (expandRuns casesR18_006) := by unfold certified; decide +kernel
theorem lenR18_006 : (expandRuns casesR18_006).length = 75 := rfl

def casesR18_007 : List Run := [(598499, 2), (598510, 2), (598521, 3), (598532, 4), (598543, 4), (598554, 5), (598565, 6), (598576, 6), (598609, 1), (598620, 2), (598631, 3), (598642, 4), (598653, 4), (598664, 5), (598675, 6), (598686, 7), (598697, 7), (598730, 1), (598741, 2), (598752, 3), (598763, 4), (598774, 5), (598785, 6), (598796, 7), (598807, 8), (598818, 8), (598840, 1), (598851, 2), (598862, 3), (598873, 4), (598884, 5), (598895, 6)]
theorem checkedR18_007 : seen (expandRuns casesR18_007) = true := runs_sound _ (by decide +kernel)
theorem orderR18_007 : certified 598488 598900 (expandRuns casesR18_007) := by unfold certified; decide +kernel
theorem lenR18_007 : (expandRuns casesR18_007).length = 136 := rfl

def casesR18_008 : List Run := [(598906, 7), (598917, 8), (598928, 9), (598939, 9), (599258, 1), (599269, 1), (599280, 1), (599291, 1), (599357, 1), (599368, 1), (599379, 1), (599390, 1), (599401, 2), (599412, 2), (599423, 2), (599467, 1), (599478, 1), (599489, 1), (599500, 2), (599511, 2), (599522, 2), (599533, 3), (599544, 3), (599588, 1), (599599, 1), (599610, 2), (599621, 2), (599632, 3), (599643, 3), (599654, 4), (599665, 4), (599698, 1)]
theorem checkedR18_008 : seen (expandRuns casesR18_008) = true := runs_sound _ (by decide +kernel)
theorem orderR18_008 : certified 598900 599698 (expandRuns casesR18_008) := by unfold certified; decide +kernel
theorem lenR18_008 : (expandRuns casesR18_008).length = 83 := rfl

def casesR18_009 : List Run := [(599709, 1), (599720, 2), (599731, 2), (599742, 3), (599753, 3), (599764, 4), (599775, 4), (599786, 5), (599819, 1), (599830, 1), (599841, 2), (599852, 3), (599863, 3), (599874, 4), (599885, 5), (599896, 5), (599907, 6), (599940, 1), (599951, 2), (599962, 2), (599973, 3), (599984, 4), (599995, 5), (600006, 5), (600017, 6), (600028, 7), (600061, 1), (600072, 2), (600083, 3), (600094, 4), (600105, 4), (600116, 5)]
theorem checkedR18_009 : seen (expandRuns casesR18_009) = true := runs_sound _ (by decide +kernel)
theorem orderR18_009 : certified 599698 600120 (expandRuns casesR18_009) := by unfold certified; decide +kernel
theorem lenR18_009 : (expandRuns casesR18_009).length = 108 := rfl

def casesR18_010 : List Run := [(600127, 6), (600138, 7), (600149, 8), (600182, 1), (600193, 2), (600204, 3), (600215, 4), (600226, 5), (600237, 6), (600248, 7), (600259, 8), (600270, 9), (605990, 1), (606111, 1), (606221, 1), (606232, 2), (606342, 1), (606353, 2), (607211, 1), (607222, 1), (607321, 1), (607332, 1), (607343, 2), (607442, 1), (607453, 2), (607464, 2), (607563, 1), (607574, 2), (607585, 3), (607673, 1), (607684, 2), (607695, 3)]
theorem checkedR18_010 : seen (expandRuns casesR18_010) = true := runs_sound _ (by decide +kernel)
theorem orderR18_010 : certified 600120 607697 (expandRuns casesR18_010) := by unfold certified; decide +kernel
theorem lenR18_010 : (expandRuns casesR18_010).length = 97 := rfl

def casesR18_011 : List Run := [(607706, 4), (607717, 2), (607794, 1), (607805, 2), (607816, 3), (607827, 4), (607838, 4), (607849, 2), (607915, 1), (607926, 2), (607937, 4), (607948, 5), (607959, 6), (607970, 5), (607981, 4), (607992, 3), (608003, 2), (608014, 1), (608553, 1), (608564, 1), (608663, 1), (608674, 1), (608685, 2), (608773, 1), (608784, 1), (608795, 2), (608806, 2), (608817, 1), (608894, 1), (608905, 2), (608916, 2), (608927, 3)]
theorem checkedR18_011 : seen (expandRuns casesR18_011) = true := runs_sound _ (by decide +kernel)
theorem orderR18_011 : certified 607697 608929 (expandRuns casesR18_011) := by unfold certified; decide +kernel
theorem lenR18_011 : (expandRuns casesR18_011).length = 76 := rfl

def casesR18_012 : List Run := [(608938, 2), (609015, 1), (609026, 2), (609037, 3), (609048, 4), (609059, 4), (609070, 2), (609081, 1), (609125, 1), (609136, 2), (609147, 3), (609158, 4), (609169, 5), (609180, 5), (609191, 4), (609202, 3), (609213, 2), (609224, 1), (609246, 1), (609257, 2), (609268, 3), (609279, 4), (609290, 5), (609301, 6), (609312, 6), (609323, 6), (609334, 5), (609345, 5), (609367, 1), (609378, 2), (609389, 3), (609400, 5)]
theorem checkedR18_012 : seen (expandRuns casesR18_012) = true := runs_sound _ (by decide +kernel)
theorem orderR18_012 : certified 608929 609404 (expandRuns casesR18_012) := by unfold certified; decide +kernel
theorem lenR18_012 : (expandRuns casesR18_012).length = 103 := rfl

def casesR18_013 : List Run := [(609411, 6), (609422, 7), (609433, 8), (609444, 8), (609455, 8), (609466, 8), (609488, 1), (609499, 2), (609510, 4), (609521, 5), (609532, 7), (609543, 8), (609554, 9), (609565, 10), (609576, 10), (609587, 10), (609884, 1), (609895, 1), (609906, 1), (609994, 1), (610005, 1), (610016, 1), (610027, 2), (610104, 1), (610115, 1), (610126, 2), (610137, 2), (610148, 3), (610159, 2), (610225, 1), (610236, 1), (610247, 2)]
theorem checkedR18_013 : seen (expandRuns casesR18_013) = true := runs_sound _ (by decide +kernel)
theorem orderR18_013 : certified 609404 610248 (expandRuns casesR18_013) := by unfold certified; decide +kernel
theorem lenR18_013 : (expandRuns casesR18_013).length = 134 := rfl

def casesR18_014 : List Run := [(610258, 3), (610269, 3), (610280, 3), (610291, 2), (610346, 1), (610357, 2), (610368, 3), (610379, 3), (610390, 4), (610401, 4), (610412, 3), (610423, 2), (610434, 1), (610467, 1), (610478, 2), (610489, 3), (610500, 4), (610511, 5), (610522, 6), (610533, 5), (610544, 4), (610555, 4), (610577, 1), (610588, 2), (610599, 3), (610610, 4), (610621, 5), (610632, 6), (610643, 7), (610654, 7), (610665, 6), (610676, 6)]
theorem checkedR18_014 : seen (expandRuns casesR18_014) = true := runs_sound _ (by decide +kernel)
theorem orderR18_014 : certified 610248 610681 (expandRuns casesR18_014) := by unfold certified; decide +kernel
theorem lenR18_014 : (expandRuns casesR18_014).length = 115 := rfl

def casesR18_015 : List Run := [(610698, 1), (610709, 2), (610720, 3), (610731, 4), (610742, 5), (610753, 6), (610764, 7), (610775, 8), (610786, 8), (610797, 8), (610819, 1), (610830, 2), (610841, 3), (610852, 5), (610863, 6), (610874, 7), (610885, 8), (610896, 9), (610907, 10), (610918, 10), (611226, 1), (611237, 1), (611248, 1), (611325, 1), (611336, 1), (611347, 1), (611358, 2), (611369, 2), (611380, 1), (611446, 1), (611457, 1), (611468, 2)]
theorem checkedR18_015 : seen (expandRuns casesR18_015) = true := runs_sound _ (by decide +kernel)
theorem orderR18_015 : certified 610681 611469 (expandRuns casesR18_015) := by unfold certified; decide +kernel
theorem lenR18_015 : (expandRuns casesR18_015).length = 128 := rfl

def casesR18_016 : List Run := [(611479, 2), (611490, 3), (611501, 2), (611512, 1), (611556, 1), (611567, 1), (611578, 2), (611589, 2), (611600, 3), (611611, 3), (611622, 3), (611633, 2), (611644, 1), (611677, 1), (611688, 2), (611699, 2), (611710, 3), (611721, 4), (611732, 4), (611743, 5), (611754, 4), (611765, 3), (611798, 1), (611809, 2), (611820, 3), (611831, 3), (611842, 4), (611853, 5), (611864, 6), (611875, 5), (611886, 5), (611919, 1)]
theorem checkedR18_016 : seen (expandRuns casesR18_016) = true := runs_sound _ (by decide +kernel)
theorem orderR18_016 : certified 611469 611919 (expandRuns casesR18_016) := by unfold certified; decide +kernel
theorem lenR18_016 : (expandRuns casesR18_016).length = 89 := rfl

def casesR18_017 : List Run := [(611930, 2), (611941, 3), (611952, 4), (611963, 5), (611974, 6), (611985, 7), (611996, 7), (612007, 7), (612029, 1), (612040, 2), (612051, 3), (612062, 4), (612073, 5), (612084, 6), (612095, 7), (612106, 8), (612117, 8), (612128, 8), (612150, 1), (612161, 2), (612172, 3), (612183, 4), (612194, 5), (612205, 6), (612216, 7), (612227, 8), (612238, 9), (612249, 10), (612557, 1), (612568, 1), (612579, 1), (612590, 1)]
theorem checkedR18_017 : seen (expandRuns casesR18_017) = true := runs_sound _ (by decide +kernel)
theorem orderR18_017 : certified 611919 612590 (expandRuns casesR18_017) := by unfold certified; decide +kernel
theorem lenR18_017 : (expandRuns casesR18_017).length = 152 := rfl

def casesR18_018 : List Run := [(612667, 1), (612678, 1), (612689, 1), (612700, 2), (612711, 2), (612722, 1), (612777, 1), (612788, 1), (612799, 2), (612810, 2), (612821, 2), (612832, 3), (612843, 2), (612854, 1), (612887, 1), (612898, 1), (612909, 2), (612920, 2), (612931, 3), (612942, 3), (612953, 4), (612964, 4), (612975, 3), (613008, 1), (613019, 1), (613030, 2), (613041, 3), (613052, 3), (613063, 4), (613074, 4), (613085, 5), (613096, 4)]
theorem checkedR18_018 : seen (expandRuns casesR18_018) = true := runs_sound _ (by decide +kernel)
theorem orderR18_018 : certified 612590 613099 (expandRuns casesR18_018) := by unfold certified; decide +kernel
theorem lenR18_018 : (expandRuns casesR18_018).length = 72 := rfl

def casesR18_019 : List Run := [(613129, 1), (613140, 2), (613151, 2), (613162, 3), (613173, 4), (613184, 4), (613195, 5), (613206, 6), (613217, 6), (613250, 1), (613261, 2), (613272, 3), (613283, 4), (613294, 4), (613305, 5), (613316, 6), (613327, 7), (613338, 7), (613371, 1), (613382, 2), (613393, 3), (613404, 4), (613415, 5), (613426, 6), (613437, 7), (613448, 8), (613459, 8), (613481, 1), (613492, 2), (613503, 3), (613514, 4), (613525, 5)]
theorem checkedR18_019 : seen (expandRuns casesR18_019) = true := runs_sound _ (by decide +kernel)
theorem orderR18_019 : certified 613099 613529 (expandRuns casesR18_019) := by unfold certified; decide +kernel
theorem lenR18_019 : (expandRuns casesR18_019).length = 131 := rfl

def casesR18_020 : List Run := [(613536, 6), (613547, 7), (613558, 8), (613569, 9), (613580, 9), (613899, 1), (613910, 1), (613921, 1), (613932, 1), (613998, 1), (614009, 1), (614020, 1), (614031, 1), (614042, 2), (614053, 2), (614064, 1), (614108, 1), (614119, 1), (614130, 1), (614141, 2), (614152, 2), (614163, 2), (614174, 3), (614185, 3), (614229, 1), (614240, 1), (614251, 2), (614262, 2), (614273, 3), (614284, 3), (614295, 4), (614306, 4)]
theorem checkedR18_020 : seen (expandRuns casesR18_020) = true := runs_sound _ (by decide +kernel)
theorem orderR18_020 : certified 613529 614309 (expandRuns casesR18_020) := by unfold certified; decide +kernel
theorem lenR18_020 : (expandRuns casesR18_020).length = 87 := rfl

def casesR18_021 : List Run := [(614339, 1), (614350, 1), (614361, 2), (614372, 2), (614383, 3), (614394, 3), (614405, 4), (614416, 4), (614427, 5), (614460, 1), (614471, 1), (614482, 2), (614493, 3), (614504, 3), (614515, 4), (614526, 5), (614537, 5), (614548, 6), (614581, 1), (614592, 2), (614603, 2), (614614, 3), (614625, 4), (614636, 5), (614647, 5), (614658, 6), (614669, 7), (614702, 1), (614713, 2), (614724, 3), (614735, 4), (614746, 4)]
theorem checkedR18_021 : seen (expandRuns casesR18_021) = true := runs_sound _ (by decide +kernel)
theorem orderR18_021 : certified 614309 614749 (expandRuns casesR18_021) := by unfold certified; decide +kernel
theorem lenR18_021 : (expandRuns casesR18_021).length = 104 := rfl

def casesR18_022 : List Run := [(614757, 5), (614768, 6), (614779, 7), (614790, 8), (614823, 1), (614834, 2), (614845, 3), (614856, 4), (614867, 5), (614878, 6), (614889, 7), (614900, 8), (614911, 9), (620631, 1), (620752, 1), (620862, 1), (620873, 2), (620983, 1), (620994, 2), (621104, 1), (621115, 2), (621852, 1), (621863, 1), (621962, 1), (621973, 1), (621984, 2), (622083, 1), (622094, 2), (622105, 2), (622204, 1), (622215, 2), (622226, 3)]
theorem checkedR18_022 : seen (expandRuns casesR18_022) = true := runs_sound _ (by decide +kernel)
theorem orderR18_022 : certified 614749 622228 (expandRuns casesR18_022) := by unfold certified; decide +kernel
theorem lenR18_022 : (expandRuns casesR18_022).length = 99 := rfl

def casesR18_023 : List Run := [(622314, 1), (622325, 2), (622336, 3), (622347, 4), (622358, 1), (622435, 1), (622446, 2), (622457, 3), (622468, 4), (622479, 3), (622556, 1), (622567, 2), (622578, 4), (622589, 5), (622600, 5), (622611, 3), (622622, 1), (622677, 1), (622688, 3), (622699, 4), (622710, 6), (622721, 7), (622732, 6), (622743, 5), (622754, 4), (622765, 3), (622776, 2), (622798, 1), (622809, 3), (622820, 5), (622831, 6), (622842, 8)]
theorem checkedR18_023 : seen (expandRuns casesR18_023) = true := runs_sound _ (by decide +kernel)
theorem orderR18_023 : certified 622228 622849 (expandRuns casesR18_023) := by unfold certified; decide +kernel
theorem lenR18_023 : (expandRuns casesR18_023).length = 109 := rfl

def chunkR18 : List Nat := ((((expandRuns casesR18_000 ++ (expandRuns casesR18_001 ++ expandRuns casesR18_002)) ++ (expandRuns casesR18_003 ++ (expandRuns casesR18_004 ++ expandRuns casesR18_005))) ++ ((expandRuns casesR18_006 ++ (expandRuns casesR18_007 ++ expandRuns casesR18_008)) ++ (expandRuns casesR18_009 ++ (expandRuns casesR18_010 ++ expandRuns casesR18_011)))) ++ (((expandRuns casesR18_012 ++ (expandRuns casesR18_013 ++ expandRuns casesR18_014)) ++ (expandRuns casesR18_015 ++ (expandRuns casesR18_016 ++ expandRuns casesR18_017))) ++ ((expandRuns casesR18_018 ++ (expandRuns casesR18_019 ++ expandRuns casesR18_020)) ++ (expandRuns casesR18_021 ++ (expandRuns casesR18_022 ++ expandRuns casesR18_023)))))
theorem chunkSoundR18 : seen chunkR18 = true :=
  (seen_append (seen_append (seen_append (seen_append checkedR18_000 (seen_append checkedR18_001 checkedR18_002)) (seen_append checkedR18_003 (seen_append checkedR18_004 checkedR18_005))) (seen_append (seen_append checkedR18_006 (seen_append checkedR18_007 checkedR18_008)) (seen_append checkedR18_009 (seen_append checkedR18_010 checkedR18_011)))) (seen_append (seen_append (seen_append checkedR18_012 (seen_append checkedR18_013 checkedR18_014)) (seen_append checkedR18_015 (seen_append checkedR18_016 checkedR18_017))) (seen_append (seen_append checkedR18_018 (seen_append checkedR18_019 checkedR18_020)) (seen_append checkedR18_021 (seen_append checkedR18_022 checkedR18_023)))))
theorem chunkOrderR18 : certified 594176 622849 chunkR18 :=
  (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR18_000 (certified_append (by decide) (by decide) orderR18_001 orderR18_002)) (certified_append (by decide) (by decide) orderR18_003 (certified_append (by decide) (by decide) orderR18_004 orderR18_005))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR18_006 (certified_append (by decide) (by decide) orderR18_007 orderR18_008)) (certified_append (by decide) (by decide) orderR18_009 (certified_append (by decide) (by decide) orderR18_010 orderR18_011)))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR18_012 (certified_append (by decide) (by decide) orderR18_013 orderR18_014)) (certified_append (by decide) (by decide) orderR18_015 (certified_append (by decide) (by decide) orderR18_016 orderR18_017))) (certified_append (by decide) (by decide) (certified_append (by decide) (by decide) orderR18_018 (certified_append (by decide) (by decide) orderR18_019 orderR18_020)) (certified_append (by decide) (by decide) orderR18_021 (certified_append (by decide) (by decide) orderR18_022 orderR18_023)))))
theorem chunkLenR18 : chunkR18.length = 2607 := by
  simp only [chunkR18,List.length_append,lenR18_000,lenR18_001,lenR18_002,lenR18_003,lenR18_004,lenR18_005,lenR18_006,lenR18_007,lenR18_008,lenR18_009,lenR18_010,lenR18_011,lenR18_012,lenR18_013,lenR18_014,lenR18_015,lenR18_016,lenR18_017,lenR18_018,lenR18_019,lenR18_020,lenR18_021,lenR18_022,lenR18_023]
end Sylvester
