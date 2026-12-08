-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoaticTableFour

open D5.S3.Combinatorics.FundamentalBijection

private theorem maoRow8_forward_word {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    List.ofFn (MaoFoatic.foataForward p) = MaoRow8.foataWord p := by
  have hmax : Finset.univ.filter (MaoRow8.IsCycleMax p) =
      Finset.univ.filter (MaoFoatic.IsCycleMax p) := by
    ext x
    simp [MaoRow8.IsCycleMax, MaoFoatic.IsCycleMax]
  have hword : MaoRow8.foataWord p = MaoFoatic.canonicalWord p := by
    unfold MaoRow8.foataWord MaoFoatic.canonicalWord MaoFoatic.cycleMaxima
    rw [hmax]
    rfl
  rw [hword]
  apply List.ext_getElem
  · simp [MaoFoatic.length_canonicalWord]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

private theorem maoRow8_inverse_word_iff {n : ℕ} (p u : Equiv.Perm (Fin (n + 1))) :
    MaoRow8.foataWord u = (MaoRow8.foataWord p).map Fin.rev ↔
      u = MaoFoatic.foataInverse (MaoFoatic.complement (MaoFoatic.foataForward p)) := by
  rw [← maoRow8_forward_word u, ← maoRow8_forward_word p, List.map_ofFn]
  constructor
  · intro h
    have hcomp :
        MaoFoatic.foataForward u = MaoFoatic.complement (MaoFoatic.foataForward p) :=
      Equiv.ext fun i => congrFun (List.ofFn_injective h) i
    rw [← hcomp, MaoFoatic.foataInverse_foataForward]
  · rintro rfl
    rw [MaoFoatic.foataForward_foataInverse]
    rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n p u hu
  rw [(maoRow8_inverse_word_iff p u).mp hu]
  exact MaoFoaticTableFour.table4_row8 p
