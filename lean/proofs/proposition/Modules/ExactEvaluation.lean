import FastProduct

open scoped BigOperators

namespace ZeroAmplitude

theorem integer_sum_eval : integerSum=0 := by
  rw [←shortIntegerSum_eq]
  decide +kernel

theorem num_eval : gaussianNumerator=0 := by
  rw [←intNum_cast,integer_sum_eval,Int.cast_zero]

theorem den_eval : gaussianDenominator=(⟨160,0⟩ : GaussianInt) := by
  rw [den_permutations]
  decide

end ZeroAmplitude
