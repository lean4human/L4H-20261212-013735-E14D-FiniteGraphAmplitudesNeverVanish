import ChunkBase

namespace ZeroAmplitude

private theorem cut_0_0_0 : cut (rootChoice 0) (nextChoice 0) (thirdChoice 0) = 1168 := by
  decide +kernel

private theorem cut_0_0_1 : cut (rootChoice 0) (nextChoice 0) (thirdChoice 1) = 584 := by
  decide +kernel

private theorem cut_0_0_2 : cut (rootChoice 0) (nextChoice 0) (thirdChoice 2) = 1168 := by
  decide +kernel

private theorem cut_0_0_3 : cut (rootChoice 0) (nextChoice 0) (thirdChoice 3) = 584 := by
  decide +kernel

private theorem cut_0_0_4 : cut (rootChoice 0) (nextChoice 0) (thirdChoice 4) = 584 := by
  decide +kernel

private theorem cut_0_0_5 : cut (rootChoice 0) (nextChoice 0) (thirdChoice 5) = 584 := by
  decide +kernel

theorem sum_cut_0_0 : ((localList 2).map (cut (rootChoice 0) (nextChoice 0))).sum = 4672 := by
  rw [thirdChoice_list]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cut_0_0_0, cut_0_0_1, cut_0_0_2, cut_0_0_3, cut_0_0_4, cut_0_0_5]
  decide

end ZeroAmplitude
