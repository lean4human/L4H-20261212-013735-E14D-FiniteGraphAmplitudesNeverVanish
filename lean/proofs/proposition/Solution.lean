import Target
import ExactEvaluationSplit

open ZeroAmplitude

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  let ψ : Dart → Fin 2 → ℂ := fun e => ![(Psi e).1,(Psi e).2]
  have hψ (e : Dart) := psi_spinor e
  have hh := h 12 T X X_admissible ψ hψ
  have hz : num Psi / den Psi = 0 := by
    rw [amplitude_normalize,←num_cast,num_eval]
    simp [gaussianToComplex]
  apply hh
  dsimp only [ψ]
  unfold num den bracket at hz
  convert hz using 3
  · ext σ
    simp [preserving]
  · apply Finset.prod_congr
    · ext e
      simp [oriented]
    · intro e _
      rfl
  · ext e
    simp [oriented]
  · rfl
