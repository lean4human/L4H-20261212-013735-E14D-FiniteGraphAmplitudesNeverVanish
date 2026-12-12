import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x : Fin n → Fin 3 → ℝ),
      (∀ i j, G.Adj i j → x i ≠ x j) →
      let Dart := {e : Fin n × Fin n // G.Adj e.1 e.2}
      let reverse : Dart → Dart := fun e =>
        ⟨(e.val.2, e.val.1), G.symm.symm e.val.1 e.val.2 e.property⟩
      let orientedEdges : Finset Dart :=
        Finset.univ.filter fun e => e.val.1 < e.val.2
      let sourcePermutations : Finset (Equiv.Perm Dart) :=
        Finset.univ.filter fun σ => ∀ e : Dart, (σ e).val.1 = e.val.1
      let displacement : Dart → Fin 3 → ℝ := fun e k => x e.val.2 k - x e.val.1 k
      let direction : Dart → Fin 3 → ℂ := fun e k =>
        ((displacement e k / Real.sqrt
          (displacement e 0 ^ 2 + displacement e 1 ^ 2 + displacement e 2 ^ 2) : ℝ) : ℂ)
      let omega : (Fin 2 → ℂ) → (Fin 2 → ℂ) → ℂ := fun u w =>
        u 0 * w 1 - u 1 * w 0
      let amplitude : (Dart → Fin 2 → ℂ) → ℂ := fun ψ =>
        (sourcePermutations.sum fun σ =>
          orientedEdges.prod fun e => omega (ψ (σ e)) (ψ (σ (reverse e)))) /
        (orientedEdges.prod fun e => omega (ψ e) (ψ (reverse e)))
      ∀ ψ : Dart → Fin 2 → ℂ,
        (∀ e : Dart,
          Complex.normSq (ψ e 0) + Complex.normSq (ψ e 1) = 1 ∧
          direction e 2 * ψ e 0 + (direction e 0 - Complex.I * direction e 1) * ψ e 1 =
            ψ e 0 ∧
          (direction e 0 + Complex.I * direction e 1) * ψ e 0 - direction e 2 * ψ e 1 =
            ψ e 1) →
        amplitude ψ ≠ 0
