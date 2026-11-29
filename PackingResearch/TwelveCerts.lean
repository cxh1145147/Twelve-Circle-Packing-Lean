import PackingResearch.TwelveCerts0
import PackingResearch.TwelveCerts1
import PackingResearch.TwelveCerts2
import PackingResearch.TwelveCerts3
import PackingResearch.TwelveCerts4

namespace PackingResearch.Twelve

noncomputable def allCertEntries : List (Nat × Cert) :=
  shard_0 ++ shard_1 ++ shard_2 ++ shard_3 ++ shard_4

def allCertKeys : List Nat :=
  shard_0_keys ++ shard_1_keys ++ shard_2_keys ++ shard_3_keys ++ shard_4_keys

theorem allCertEntries_ok : allCertEntries.all checkEntry = true := by
  simp [allCertEntries, shard_0_ok, shard_1_ok, shard_2_ok, shard_3_ok, shard_4_ok]

theorem allCertEntries_keys : allCertEntries.map Prod.fst = allCertKeys := by
  simp [allCertEntries, allCertKeys, shard_0_keys_eq, shard_1_keys_eq, shard_2_keys_eq,
    shard_3_keys_eq, shard_4_keys_eq]

def certKeyTree : KeyTree :=
  (.node 88295 (.node 44151 (.node 32090 (.node 27223 (.node 26231 (.node 24055 (.node 23015 (.node 22950 .leaf .leaf) (.node 23990 .leaf .leaf)) (.node 26045 (.node 26025 .leaf .leaf) (.node 26215 .leaf .leaf))) (.node 26982 (.node 26471 (.node 26470 .leaf .leaf) (.node 26975 .leaf .leaf)) (.node 27037 (.node 26983 .leaf .leaf) (.node 27045 .leaf .leaf)))) (.node 28502 (.node 28023 (.node 27999 (.node 27994 .leaf .leaf) (.node 28022 .leaf .leaf)) (.node 28061 (.node 28057 .leaf .leaf) (.node 28085 .leaf .leaf))) (.node 31078 (.node 30327 (.node 28503 .leaf .leaf) (.node 31071 .leaf .leaf)) (.node 31205 (.node 31079 .leaf .leaf) (.node 31319 .leaf .leaf))))) (.node 40287 (.node 39143 (.node 32217 (.node 32118 (.node 32095 .leaf .leaf) (.node 32119 .leaf .leaf)) (.node 35303 (.node 32245 .leaf .leaf) (.node 36343 .leaf .leaf))) (.node 39395 (.node 39270 (.node 39263 .leaf .leaf) (.node 39271 .leaf .leaf)) (.node 40183 (.node 39397 .leaf .leaf) (.node 40282 .leaf .leaf)))) (.node 43111 (.node 40409 (.node 40311 (.node 40310 .leaf .leaf) (.node 40407 .leaf .leaf)) (.node 40437 (.node 40435 .leaf .leaf) (.node 43110 .leaf .leaf))) (.node 44122 (.node 43303 (.node 43302 .leaf .leaf) (.node 43365 .leaf .leaf)) (.node 44150 (.node 44127 .leaf .leaf) .leaf))))) (.node 77213 (.node 75197 (.node 44381 (.node 44343 (.node 44319 (.node 44314 .leaf .leaf) (.node 44342 .leaf .leaf)) (.node 44375 (.node 44374 .leaf .leaf) (.node 44377 .leaf .leaf))) (.node 72102 (.node 44403 (.node 44402 .leaf .leaf) (.node 44405 .leaf .leaf)) (.node 73142 (.node 72167 .leaf .leaf) (.node 75177 .leaf .leaf)))) (.node 76189 (.node 75623 (.node 75383 (.node 75367 .leaf .leaf) (.node 75622 .leaf .leaf)) (.node 76134 (.node 76127 .leaf .leaf) (.node 76135 .leaf .leaf))) (.node 77151 (.node 76375 (.node 76197 .leaf .leaf) (.node 77146 .leaf .leaf)) (.node 77175 (.node 77174 .leaf .leaf) (.node 77209 .leaf .leaf))))) (.node 81369 (.node 80230 (.node 79337 (.node 77654 (.node 77237 .leaf .leaf) (.node 77655 .leaf .leaf)) (.node 79479 (.node 79463 .leaf .leaf) (.node 80223 .leaf .leaf))) (.node 81242 (.node 80357 (.node 80231 .leaf .leaf) (.node 80471 .leaf .leaf)) (.node 81270 (.node 81247 .leaf .leaf) (.node 81271 .leaf .leaf)))) (.node 87543 (.node 87478 (.node 87462 (.node 81397 .leaf .leaf) (.node 87465 .leaf .leaf)) (.node 87527 (.node 87485 .leaf .leaf) (.node 87529 .leaf .leaf))) (.node 87733 (.node 87671 (.node 87655 .leaf .leaf) (.node 87717 .leaf .leaf)) (.node 88230 (.node 88037 .leaf .leaf) .leaf)))))) (.node 96351 (.node 92325 (.node 91510 (.node 89494 (.node 88485 (.node 88477 (.node 88470 .leaf .leaf) (.node 88482 .leaf .leaf)) (.node 88547 (.node 88535 .leaf .leaf) (.node 89270 .leaf .leaf))) (.node 91325 (.node 89522 (.node 89497 .leaf .leaf) (.node 91305 .leaf .leaf)) (.node 91495 (.node 91494 .leaf .leaf) (.node 91497 .leaf .leaf)))) (.node 91765 (.node 91687 (.node 91517 (.node 91511 .leaf .leaf) (.node 91573 .leaf .leaf)) (.node 91749 (.node 91703 .leaf .leaf) (.node 91763 .leaf .leaf))) (.node 92255 (.node 91943 (.node 91942 .leaf .leaf) (.node 92005 .leaf .leaf)) (.node 92263 (.node 92262 .leaf .leaf) (.node 92317 .leaf .leaf))))) (.node 93365 (.node 92515 (.node 92502 (.node 92454 (.node 92447 .leaf .leaf) (.node 92455 .leaf .leaf)) (.node 92509 (.node 92503 .leaf .leaf) (.node 92514 .leaf .leaf))) (.node 93302 (.node 93274 (.node 92695 .leaf .leaf) (.node 93279 .leaf .leaf)) (.node 93337 (.node 93303 .leaf .leaf) (.node 93341 .leaf .leaf)))) (.node 93555 (.node 93495 (.node 93471 (.node 93466 .leaf .leaf) (.node 93494 .leaf .leaf)) (.node 93533 (.node 93526 .leaf .leaf) (.node 93554 .leaf .leaf))) (.node 95613 (.node 95606 (.node 93974 .leaf .leaf) (.node 95607 .leaf .leaf)) (.node 95861 (.node 95799 .leaf .leaf) .leaf))))) (.node 109623 (.node 97562 (.node 96610 (.node 96550 (.node 96359 (.node 96358 .leaf .leaf) (.node 96543 .leaf .leaf)) (.node 96598 (.node 96551 .leaf .leaf) (.node 96605 .leaf .leaf))) (.node 97398 (.node 97370 (.node 96611 .leaf .leaf) (.node 97375 .leaf .leaf)) (.node 97497 (.node 97399 .leaf .leaf) (.node 97525 .leaf .leaf)))) (.node 105689 (.node 97629 (.node 97590 (.node 97567 .leaf .leaf) (.node 97591 .leaf .leaf)) (.node 97651 (.node 97650 .leaf .leaf) (.node 104675 .leaf .leaf))) (.node 108834 (.node 108582 (.node 105715 .leaf .leaf) (.node 108583 .leaf .leaf)) (.node 109622 (.node 108835 .leaf .leaf) .leaf)))) (.node 144743 (.node 140647 (.node 109875 (.node 109683 (.node 109682 .leaf .leaf) (.node 109874 .leaf .leaf)) (.node 140135 (.node 140134 .leaf .leaf) (.node 140646 .leaf .leaf))) (.node 141095 (.node 140663 (.node 140662 .leaf .leaf) (.node 141094 .leaf .leaf)) (.node 141155 (.node 141154 .leaf .leaf) (.node 144742 .leaf .leaf)))) (.node 157475 (.node 156790 (.node 156774 (.node 144758 .leaf .leaf) (.node 156775 .leaf .leaf)) (.node 156967 (.node 156791 .leaf .leaf) (.node 156983 .leaf .leaf))) (.node 206183 (.node 205415 (.node 160886 .leaf .leaf) (.node 205671 .leaf .leaf)) (.node 222311 (.node 206435 .leaf .leaf) .leaf)))))))

set_option maxRecDepth 4096 in
theorem certKeyTree_subset : certKeyTree.toList.all (fun k => allCertKeys.contains k) = true := by decide

set_option maxHeartbeats 1000000 in
theorem all_valid_covered : checkAllGrids certKeyTree.mem = true := by decide

theorem all_valid_grids_certified (g : Grid) (hg : validGrid g = true) :
    ∃ c : Cert, c.check (initBoxes (decodeKey g.canonKey)) = true := by
  have hmem : certKeyTree.mem g.canonKey = true :=
    validGrid_mem_of_checkAllGrids certKeyTree.mem all_valid_covered g hg
  have hto : g.canonKey ∈ certKeyTree.toList :=
    KeyTree.mem_implies_mem_toList certKeyTree g.canonKey hmem
  have hcontains : allCertKeys.contains g.canonKey = true :=
    List.all_eq_true.mp certKeyTree_subset g.canonKey hto
  have hink : g.canonKey ∈ allCertKeys := by simpa using hcontains
  rw [← allCertEntries_keys] at hink
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hink
  refine ⟨e.2, ?_⟩
  have hchk := List.all_eq_true.mp allCertEntries_ok e he
  simpa [checkEntry, heq] using hchk

end PackingResearch.Twelve
