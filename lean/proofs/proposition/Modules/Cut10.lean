import ChunkBase

namespace ZeroAmplitude

private theorem cut_1_0_0 : cut (rootChoice 1) (nextChoice 0) (thirdChoice 0) = 584 := by
  decide +kernel

private theorem cut_1_0_1 : cut (rootChoice 1) (nextChoice 0) (thirdChoice 1) = 292 := by
  decide +kernel

private theorem cut_1_0_2 : cut (rootChoice 1) (nextChoice 0) (thirdChoice 2) = 584 := by
  decide +kernel

private theorem cut_1_0_3 : cut (rootChoice 1) (nextChoice 0) (thirdChoice 3) = 292 := by
  decide +kernel

private theorem cut_1_0_4 : cut (rootChoice 1) (nextChoice 0) (thirdChoice 4) = 292 := by
  decide +kernel

private theorem cut_1_0_5 : cut (rootChoice 1) (nextChoice 0) (thirdChoice 5) = 292 := by
  decide +kernel

theorem sum_cut_1_0 : ((localList 2).map (cut (rootChoice 1) (nextChoice 0))).sum = 2336 := by
  rw [thirdChoice_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cut_1_0_0, cut_1_0_1, cut_1_0_2, cut_1_0_3, cut_1_0_4, cut_1_0_5]
  decide

end ZeroAmplitude
