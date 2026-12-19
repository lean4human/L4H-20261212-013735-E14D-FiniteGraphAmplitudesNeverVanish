import FastProduct

open scoped BigOperators

namespace ZeroAmplitude

def cut (p : Equiv.Perm (Neighbor 0)) (q : Equiv.Perm (Neighbor 1)) (r : Equiv.Perm (Neighbor 2)) : ℤ :=
  nestedListSum (fun i : Fin 9 => Equiv.Perm (Neighbor i.succ.succ.succ))
    (fun i => localList i.succ.succ.succ)
    (fun t => shortProduct (edgeTerm (Fin.cons p (Fin.cons q (Fin.cons r t)))))

theorem shortSum_cuts : shortIntegerSum =
    ((localList 0).map (fun p => ((localList 1).map
      (fun q => ((localList 2).map (cut p q)).sum)).sum)).sum := rfl

def rootChoice (i : ℕ) : Equiv.Perm (Neighbor 0) := (localList 0).getD i 1

theorem rootChoice_list : localList 0 = [rootChoice 0, rootChoice 1] := rfl

def nextChoice (i : ℕ) : Equiv.Perm (Neighbor 1) := (localList 1).getD i 1

theorem nextChoice_list : localList 1 = [nextChoice 0, nextChoice 1, nextChoice 2, nextChoice 3, nextChoice 4, nextChoice 5] := rfl

def thirdChoice (i : ℕ) : Equiv.Perm (Neighbor 2) := (localList 2).getD i 1

theorem thirdChoice_list : localList 2 = [thirdChoice 0, thirdChoice 1, thirdChoice 2, thirdChoice 3, thirdChoice 4, thirdChoice 5] := rfl

end ZeroAmplitude
