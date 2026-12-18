import TimeTravelZF.BoundaryTableNestedDescent

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

namespace Retain

namespace PhysicalReturn
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested renaming test → physicalTest
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore (relation)
open ObjectWalk
open Depth.Ledger.Floyd (boardClosed)
variable {k : Nat} {key H out : Term n}


def matchAt (s y v g f : Term n) := Formula.conj (boardClosed s) (relation s y v g f)

def sameAt (y v g f : Term n) := Formula.conj (.eq g f) (Context.equalEnv v y)

/-- At a return we compare occurrences on a closed board. At a split
the two environments can instead agree on their projections outright. -/
def eitherAt (s y v g f : Term n) :=
  Formula.imp (matchAt s y v g f).neg (sameAt y v g f)

def rule (k : Nat) (H d i N p s log _key _t v f x c _h _m y g out : Term n) :=
  Formula.imp (allowed H d i c) (.imp (eitherAt s y v g f)
    (.imp (Parametric.valid (physicalTest k) N p s log y g x c) (Parametric.valid (physicalTest k) N p s log v f x out)))

def schema (k : Nat) : Formula 18 := rule k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)


set_option maxHeartbeats 1000000 in
theorem free (k : Nat) : QuantifierFree (schema k) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _ | apply QuantifierFree.falsum

set_option maxHeartbeats 1600000 in
theorem inst (k : Nat) (H d i N p s log key t v f x c h m y g out : Term n) :
    (schema k).subst (vals H d i N p s log key t v f x c h m y g out) =
      rule k H d i N p s log key t v f x c h m y g out := by
  simp only [schema,rule,allowed,Path.limit,Path.depth,Internal.lower,eitherAt,sameAt,Context.equalEnv,Formula.neg,matchAt,boardClosed,
    Depth.Ledger.Floyd.closed,Depth.Ledger.Floyd.valid,Inputs.passes,bad,Travel.Birth.count,
    Travel.Birth.below,Travel.Birth.diagram,Travel.graph,dots,size,relation,
    compatible,Links.shape,Denials.rank,Cert.Vault.Correspondence.agreement,Library.Partial.Walk.code,
    Joint.valid,Joint.inScope,Joint.mask,Joint.probe,Joint.dots2,Joint.edges,push,mapped,
    ObjectWalk.compare,ObjectWalk.check,ObjectWalk.addr,ObjectWalk.world,Env.obj,Env.nums,
    Parametric.valid,child,ProofTree.stamp,header,pointer,details,node,Parametric.value,config,
    lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,Term.subst]
  rfl

end PhysicalReturn
end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
