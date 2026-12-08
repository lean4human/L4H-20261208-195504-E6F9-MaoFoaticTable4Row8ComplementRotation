import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-- A label is a cycle maximum if every label in its cycle is at most it. -/
def MaoRow8.IsCycleMax {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1)) : Prop :=
  ∀ y, p.SameCycle x y → y ≤ x

instance {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    Decidable (MaoRow8.IsCycleMax p x) := by
  unfold MaoRow8.IsCycleMax
  infer_instance

/-- Read the cycle starting at x, including the singleton cycle when x is fixed. -/
def MaoRow8.cycleWord {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1)) :
    List (Fin (n + 1)) :=
  if p x = x then [x] else p.toList x

/-- Foata's word, with each cycle starting at its maximum and the maxima increasing. -/
def MaoRow8.foataWord {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : List (Fin (n + 1)) :=
  ((Finset.univ.filter (MaoRow8.IsCycleMax p)).sort (· ≤ ·)).flatMap (MaoRow8.cycleWord p)

/-- Rotation reverses positions and complements values. -/
def MaoRow8.rotate {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 1)) :=
  (Fin.revPerm.trans p).trans Fin.revPerm

/-- Integer-valued fixed-point indicator. -/
def MaoRow8.fix {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  if p i = i then 1 else 0

/-- Integer-valued indicator that the permutation has exactly one cycle. -/
def MaoRow8.oneCycle {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : ℤ :=
  letI : DecidableRel (Equiv.Perm.SameCycle.setoid p).r :=
    inferInstanceAs (DecidableRel p.SameCycle)
  if Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p)) = 1 then 1 else 0

/-- The proposed telescoping function in Table 4, row 8. -/
def MaoRow8.potential {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : ℤ :=
  -MaoRow8.fix p (Fin.last n) - MaoRow8.oneCycle p

/-- Mao's Table 4, row 8. The word condition describes u = F⁻¹(C(F(p))). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p u : Equiv.Perm (Fin (n + 1))),
    MaoRow8.foataWord u = (MaoRow8.foataWord p).map Fin.rev →
      MaoRow8.fix p 0 - MaoRow8.fix p (Fin.last n) =
        MaoRow8.potential p - MaoRow8.potential (MaoRow8.rotate u)
