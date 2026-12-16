import TimeTravelZF.SkeletonCheck

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal

namespace Stock
open Source Source.Skeleton Source.Clause

theorem skeletonPure (B : ZF.Formula) (t : Tree) (h : allowed t = true)
    (d : Nat) (g : Ctx) : collect (Source.Skeleton.build B d t) g = [] := by
  induction t generalizing d g <;> simp only [allowed,Bool.and_eq_true] at h <;>
    try contradiction
  all_goals try obtain ⟨hl,hr⟩ := h
  all_goals simp [Source.Skeleton.build,collect,arithmetic, *]

theorem rawPure (B : ZF.Formula) (g : Ctx) :
    collect (Source.Skeleton.build B 0 raw.erase) g = [] :=
  skeletonPure B raw.erase raw_allowed 0 g

theorem memberSupport {u i j d : Nat} {g : Ctx} (hu : u < d)
    (mem : F.mem u j ∈ g) (same : sameAt i u ∈ g) (bad : (belongsAt i j).neg ∈ g) :
    SupportedTree (Der.fromWitness (m := 0) hu mem same bad).erase g :=
  noLeaves (by rfl)

end Stock

end TimeTravelZF.Aux.Replay.Numeric.Internal
