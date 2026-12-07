import LinearIndependenceLog2Pi2.IntervalCertZ3Part1

/-!
# Kernel-Verified Interval Certification for `z = 3` (Proposition 7.3)
-/

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

namespace LinearIndependenceLog2Pi2

open FixedPointCert Set

def grid_z3_c4 : List ℤ :=
[
  552888862, 555277512, 557666162, 560054813, 562443463, 564832113,
  567220763, 569609413, 571998063, 574386713, 576775363, 579164014,
  583941314, 588718614, 593495914, 598273215, 603050515, 607827815,
  612605115, 614993765, 617382415, 619771065, 622159715, 624548365,
  626937015, 629325665, 631714315, 634102965, 636491616, 637685941,
  638880266, 641268916, 643657566, 646046216, 648434866, 650823516,
  653212166, 655600817, 657989467, 660378117, 662766767, 665155417,
  667544067, 669932717, 672321367, 674710018, 677098668, 679487318,
  681875968, 684264618, 686653268, 689041918, 691430568, 693819218,
  696207868, 698596518, 700985168, 703373818, 708151118, 712928419,
  717705719, 722483019, 727260319, 732037620, 736814920, 741592220,
  746369520, 751146821, 755924121, 760701421, 765478721, 770256022,
  775033322, 777421972, 779810622, 782199272, 784587922, 786976572,
  789365223, 791753873, 794142523, 796531173
]
def grid_z3_c5 : List ℤ :=
[
  796531173, 798919823, 801308473, 803697123, 806085773, 808474424,
  810863074, 813251724, 815640374, 818029024, 820417674, 822806324,
  825194974, 827583625, 829972275, 832360925, 834749575, 837138225,
  839526875, 841915525, 844304175, 846692825, 849081475, 851470125,
  856247425, 861024725, 865802026, 870579326, 875356626, 880133926,
  884911227, 889688527, 894465827, 899243127, 904020428, 908797728,
  913575028, 918352328, 923129628, 927906928, 932684228, 937461528,
  942238829, 947016129, 951793429, 956570729, 958959379, 961348030,
  963736680, 966125330, 968513980, 970902630, 973291280, 975679930,
  978068580, 980457231, 982845881, 985234531, 987623181, 990011831,
  992400481, 994789131, 997177781, 999566431, 1001955081, 1004343731,
  1006732381, 1009121031, 1011509681, 1013898331, 1016286981, 1018675632,
  1023452932, 1028230232, 1033007532, 1037784833, 1042562133, 1047339433,
  1052116733, 1056894034, 1061671334, 1066448634
]
def grid_z3_c6 : List ℤ :=
[
  1066448634, 1071225934, 1076003234, 1080780534, 1085557834, 1090335134,
  1095112435, 1099889735, 1104667035, 1109444335, 1114221636, 1118998936,
  1123776236, 1128553536, 1133330837, 1138108137, 1142885437, 1147662737,
  1152440037, 1157217337, 1161994637, 1166771937, 1169160587, 1171549238,
  1173937888, 1176326538, 1178715188, 1181103838, 1183492488, 1185881138,
  1188269788, 1190658439, 1193047089, 1195435739, 1197824389, 1200213039,
  1202601689, 1204990339, 1207378989, 1209767640, 1214544940, 1219322240,
  1224099540, 1228876840, 1233654140, 1238431440, 1243208740, 1247986041,
  1252763341, 1257540641, 1262317941, 1267095242, 1271872542, 1276649842,
  1281427142, 1286204443, 1290981743, 1295759043, 1300536343, 1305313643,
  1310090943, 1314868243, 1324422844, 1333977444, 1343532045, 1353086645,
  1362641246, 1372195846, 1376973146, 1381750447, 1386527747, 1391305047,
  1396082347, 1400859648, 1405636948, 1410414248, 1415191548, 1419968849,
  1424746149, 1429523449, 1434300749, 1439078050
]
def grid_z3_c7 : List ℤ :=
[
  1439078050, 1443855350, 1448632650, 1453409950, 1458187250, 1462964550,
  1467741850, 1472519150, 1477296451, 1482073751, 1486851051, 1491628351,
  1496405652, 1501182952, 1505960252, 1510737552, 1515514853, 1520292153,
  1525069453, 1529846753, 1534624053, 1544178653, 1553733254, 1563287854,
  1572842455, 1582397055, 1591951656, 1601506256, 1611060856, 1620615456,
  1630170057, 1639724657, 1649279258, 1658833858, 1668388459, 1677943059,
  1682720359, 1687497659, 1692274959, 1697052259, 1701829559, 1706606860,
  1711384160, 1716161460, 1720938760, 1725716061, 1730493361, 1735270661,
  1740047961, 1744825262, 1749602562, 1754379862, 1759157162, 1763934462,
  1768711762, 1773489062, 1783043663, 1792598263, 1802152864, 1811707464,
  1821262065, 1830816665, 1840371265, 1859480466, 1878589667, 1897698868,
  1916808068, 1935917269, 1974135671, 2012354073, 2050572475, 2127009278,
  2203446081, 2356319687, 2662066900, 3273561325, 3885055750, 5108044600,
  10000000000
]

lemma hok_z3_c4 :
    checkPosGrid bins_z3 (ivLogPtChecked (3 * S)).1 M_sup_z3 grid_z3_c4 = true :=
  Eq.refl true
lemma hok_z3_c5 :
    checkPosGrid bins_z3 (ivLogPtChecked (3 * S)).1 M_sup_z3 grid_z3_c5 = true :=
  Eq.refl true
lemma hok_z3_c6 :
    checkPosGrid bins_z3 (ivLogPtChecked (3 * S)).1 M_sup_z3 grid_z3_c6 = true :=
  Eq.refl true
lemma hok_z3_c7 :
    checkPosGrid bins_z3 (ivLogPtChecked (3 * S)).1 M_sup_z3 grid_z3_c7 = true :=
  Eq.refl true


private lemma hok_z3_final :
    (let (I_iv, okI) := ivPosEnergy bins_z3
     let (l58, ok58) := ivLogPtChecked 625000000
     let eup := (Iv.ofRat 25 64).mul (((Iv.ofRat 3 2).sub l58).add ((⟨M_sup_z3, M_sup_z3⟩ : Iv).sub I_iv))
     okI && ok58 && decide ((eup.add (Iv.add ⟨359292620, 359292625⟩ ((Iv.ofRat 1 16).mul ivLog2))).hi < 0)) = true :=
  Eq.refl true

/-- **Proposition 7.3 (Regime `z = 3`)**: Kernel-verified negative net bound for `z = 3`. -/
theorem cert_z3 :
    BddAbove ((fun u => 2 * posPotential bins_z3 u + Q_plus 3 u) '' Ici (1 / 8 : ℝ)) ∧
    E_up_plus 3 (posPotential bins_z3) (posEnergy bins_z3) +
      (I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log 2 < 0 := by
  have hArith : (Iv.add ⟨359292620, 359292625⟩ ((Iv.ofRat 1 16).mul ivLog2)).Mem
      ((I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log 2) := by
    apply Iv.mem_add
    · constructor <;> (unfold toR S I_odd_rat; norm_num)
    · exact Iv.mem_mul (by simpa using Iv.mem_ofRat (p := 1) (q := 16) (by norm_num)) mem_ivLog2
  have hok_log3 : (ivLogPtChecked (3 * S)).2 = true := Eq.refl true
  have hlog3 : (ivLogPtChecked (3 * S)).1.Mem (Real.log (3 : ℝ)) := by
    have h := mem_ivLogPtChecked hok_log3
    have : toR (3 * S) = (3 : ℝ) := by unfold toR S; norm_num
    rwa [this] at h
  have hbins3_full : ∀ b ∈ bins_z3, S / 8 ≤ b.1 ∧ b.1 < b.2.1 ∧ b.2.1 ≤ 2 * S ∧ 0 ≤ b.2.2 := by decide
  have hbins3 : ∀ b ∈ bins_z3, b.1 < b.2.1 ∧ 0 ≤ b.2.2 := fun b hb => ⟨(hbins3_full b hb).2.1, (hbins3_full b hb).2.2.2⟩
  have hgrid3 : ∀ u : ℝ, (1 / 8 : ℝ) ≤ u → u ≤ 10 →
      2 * posPotential bins_z3 u + Q_plus 3 u ≤ toR M_sup_z3 := by
    intro u huL huR
    by_cases hc0 : u ≤ toR 169121326
    · exact checkPosGrid_on_Icc 3 (by norm_num) bins_z3 grid_z3_c0 125000000 169121326 M_sup_z3 (by unfold S; norm_num) hlog3 hbins3 (Eq.refl _) (Eq.refl _) hok_z3_c0 u (by linarith [show toR 125000000 = (1 / 8 : ℝ) by unfold toR S; norm_num]) hc0
    · have hu0 : toR 169121326 ≤ u := le_of_not_ge hc0
      by_cases hc1 : u ≤ toR 265056526
      · exact checkPosGrid_on_Icc 3 (by norm_num) bins_z3 grid_z3_c1 169121326 265056526 M_sup_z3 (by unfold S; norm_num) hlog3 hbins3 (Eq.refl _) (Eq.refl _) hok_z3_c1 u hu0 hc1
      · have hu1 : toR 265056526 ≤ u := le_of_not_ge hc1
        by_cases hc2 : u ≤ toR 404792556
        · exact checkPosGrid_on_Icc 3 (by norm_num) bins_z3 grid_z3_c2 265056526 404792556 M_sup_z3 (by unfold S; norm_num) hlog3 hbins3 (Eq.refl _) (Eq.refl _) hok_z3_c2 u hu1 hc2
        · have hu2 : toR 404792556 ≤ u := le_of_not_ge hc2
          by_cases hc3 : u ≤ toR 552888862
          · exact checkPosGrid_on_Icc 3 (by norm_num) bins_z3 grid_z3_c3 404792556 552888862 M_sup_z3 (by unfold S; norm_num) hlog3 hbins3 (Eq.refl _) (Eq.refl _) hok_z3_c3 u hu2 hc3
          · have hu3 : toR 552888862 ≤ u := le_of_not_ge hc3
            by_cases hc4 : u ≤ toR 796531173
            · exact checkPosGrid_on_Icc 3 (by norm_num) bins_z3 grid_z3_c4 552888862 796531173 M_sup_z3 (by unfold S; norm_num) hlog3 hbins3 (Eq.refl _) (Eq.refl _) hok_z3_c4 u hu3 hc4
            · have hu4 : toR 796531173 ≤ u := le_of_not_ge hc4
              by_cases hc5 : u ≤ toR 1066448634
              · exact checkPosGrid_on_Icc 3 (by norm_num) bins_z3 grid_z3_c5 796531173 1066448634 M_sup_z3 (by unfold S; norm_num) hlog3 hbins3 (Eq.refl _) (Eq.refl _) hok_z3_c5 u hu4 hc5
              · have hu5 : toR 1066448634 ≤ u := le_of_not_ge hc5
                by_cases hc6 : u ≤ toR 1439078050
                · exact checkPosGrid_on_Icc 3 (by norm_num) bins_z3 grid_z3_c6 1066448634 1439078050 M_sup_z3 (by unfold S; norm_num) hlog3 hbins3 (Eq.refl _) (Eq.refl _) hok_z3_c6 u hu5 hc6
                · have hu6 : toR 1439078050 ≤ u := le_of_not_ge hc6
                  exact checkPosGrid_on_Icc 3 (by norm_num) bins_z3 grid_z3_c7 1439078050 10000000000 M_sup_z3 (by unfold S; norm_num) hlog3 hbins3 (Eq.refl _) (Eq.refl _) hok_z3_c7 u hu6 (by linarith [show toR 10000000000 = (10 : ℝ) by unfold toR S; norm_num])

  have hres := cert_pos_finalize 3 (by norm_num) bins_z3 M_sup_z3
    ((I_odd_rat : ℝ) + (1 / 16 : ℝ) * Real.log 2)
    (Iv.add ⟨359292620, 359292625⟩ ((Iv.ofRat 1 16).mul ivLog2)) hArith
    hbins3_full (Eq.refl _) hok_log3 hgrid3 (Eq.refl true) hok_z3_final
  exact ⟨hres.1, by linarith [hres.2]⟩

end LinearIndependenceLog2Pi2
