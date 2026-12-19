import ChunkBase

namespace ZeroAmplitude

private theorem cut_0_1_0 : cut (rootChoice 0) (nextChoice 1) (thirdChoice 0) = 584 := by
  decide +kernel

private theorem cut_0_1_1 : cut (rootChoice 0) (nextChoice 1) (thirdChoice 1) = 584 := by
  decide +kernel

private theorem cut_0_1_2 : cut (rootChoice 0) (nextChoice 1) (thirdChoice 2) = 584 := by
  decide +kernel

private theorem cut_0_1_3 : cut (rootChoice 0) (nextChoice 1) (thirdChoice 3) = 584 := by
  decide +kernel

private theorem cut_0_1_4 : cut (rootChoice 0) (nextChoice 1) (thirdChoice 4) = 584 := by
  decide +kernel

private theorem cut_0_1_5 : cut (rootChoice 0) (nextChoice 1) (thirdChoice 5) = 584 := by
  decide +kernel

theorem sum_cut_0_1 : ((localList 2).map (cut (rootChoice 0) (nextChoice 1))).sum = 3504 := by
  rw [thirdChoice_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cut_0_1_0, cut_0_1_1, cut_0_1_2, cut_0_1_3, cut_0_1_4, cut_0_1_5]
  decide

end ZeroAmplitude
