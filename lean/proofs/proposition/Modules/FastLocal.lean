import NestedSum

open scoped BigOperators

namespace ZeroAmplitude

def localList : (i : Fin 12) → List (Equiv.Perm (Neighbor i)) :=
  Fin.cases
  [1,Equiv.swap ⟨1,by decide⟩ ⟨10,by decide⟩] (Fin.cases
    (let p : Equiv.Perm (Neighbor _) := Equiv.swap ⟨0,by decide⟩ ⟨2,by decide⟩; let q : Equiv.Perm (Neighbor _) := Equiv.swap ⟨2,by decide⟩ ⟨3,by decide⟩; [1,p,q,p*q,q*p,p*q*p]) (Fin.cases
      (let p : Equiv.Perm (Neighbor _) := Equiv.swap ⟨1,by decide⟩ ⟨9,by decide⟩; let q : Equiv.Perm (Neighbor _) := Equiv.swap ⟨9,by decide⟩ ⟨11,by decide⟩; [1,p,q,p*q,q*p,p*q*p]) (Fin.cases
        (let p : Equiv.Perm (Neighbor _) := Equiv.swap ⟨1,by decide⟩ ⟨4,by decide⟩; let q : Equiv.Perm (Neighbor _) := Equiv.swap ⟨4,by decide⟩ ⟨6,by decide⟩; [1,p,q,p*q,q*p,p*q*p]) (Fin.cases
          [1,Equiv.swap ⟨3,by decide⟩ ⟨5,by decide⟩] (Fin.cases
            [1] (Fin.cases
              (let p : Equiv.Perm (Neighbor _) := Equiv.swap ⟨3,by decide⟩ ⟨7,by decide⟩; let q : Equiv.Perm (Neighbor _) := Equiv.swap ⟨7,by decide⟩ ⟨8,by decide⟩; [1,p,q,p*q,q*p,p*q*p]) (Fin.cases
                [1] (Fin.cases
                  [1] (Fin.cases
                    [1] (Fin.cases
                      [1] (Fin.cases
                        [1] (fun i => Fin.elim0 i))))))))))))

theorem localList_nodup (i : Fin 12) : (localList i).Nodup := by
  fin_cases i <;> decide +kernel

theorem all_localList (i : Fin 12) (p : Equiv.Perm (Neighbor i)) : p ∈ localList i := by
  have h (i : Fin 12) : (localList i).toFinset = Finset.univ := by
    fin_cases i <;> decide +kernel
  exact List.mem_toFinset.mp ((h i).symm ▸ Finset.mem_univ p)

def nestedListSum {M : Type*} [AddCommMonoid M] :
    {n : ℕ} → (α : Fin n → Type) → (∀ i, List (α i)) → ((∀ i, α i) → M) → M
  | 0, _, _, f => f (fun i => i.elim0)
  | n+1, α, l, f =>
    (List.map (fun v => nestedListSum (fun i : Fin n => α i.succ) (fun i => l i.succ)
      (fun tail => f (Fin.cons v tail))) (l 0)).sum

theorem nestedListSum_eq {M : Type*} [AddCommMonoid M] :
    ∀ {n : ℕ} (α : Fin n → Type) [inst : ∀ i,Fintype (α i)] (l : ∀ i, List (α i)),
      (∀ i,(l i).Nodup) → (∀ i a,a ∈ l i) → ∀ f : (∀ i, α i) → M,
      nestedListSum α l f = nestedSum α inst f := by
  classical
  intro n
  induction n with
  | zero =>
    intro α inst l h₁ h₂ f
    rfl
  | succ n ih =>
    intro α inst l h₁ h₂ f
    rw [nestedListSum,nestedSum]
    have hl : (l 0).toFinset = Finset.univ := by
      ext x
      simp [h₂]
    rw [←hl,List.sum_toFinset _ (h₁ 0)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    exact ih _ _ (fun i => h₁ i.succ) (fun i => h₂ i.succ) _

end ZeroAmplitude
