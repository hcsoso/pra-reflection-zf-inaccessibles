import TimeTravelZF.TripAgreementProofTreePathRetainChecks

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

namespace Retain

open RebuildRows
variable {key H out : Term n} {rev : Bool} {op : Program 2}

namespace AuxCheck
variable {D : Check}
open ObjectWalk
def rule (D : Check) (rev : Bool) (op : Program 2) (H d i N p s log key t v f x c h _m y g out : Term n) :=
  Formula.imp (allowed H d i c) (.imp (direction rev op t h v f y g)
    (.imp (valid N p s log y g x c) (.imp (D.ok key s c) (D.ok key s out))))

def vals (H d i N p s log key t v f x c h m y g out : Term n) : Fin 18 → Term n :=
  Fin.cases H (Fin.cases d (Fin.cases i (Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases key (Fin.cases t (Fin.cases v (Fin.cases f (Fin.cases x (Fin.cases c (Fin.cases h (Fin.cases m (Fin.cases y (Fin.cases g (Fin.cases out Fin.elim0)))))))))))))))))
def schema (D : Check) (rev : Bool) (op : Program 2) : Formula 18 := rule D rev op (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)


theorem free (D : Check) (rev : Bool) (op : Program 2) : QuantifierFree (schema D rev op) := by
  cases rev <;> repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

set_option maxHeartbeats 1600000 in
theorem inst (D : Check) (rev : Bool) (op : Program 2) (H d i N p s log key t v f x c h m y g out : Term n) :
    (schema D rev op).subst (vals H d i N p s log key t v f x c h m y g out) =
      rule D rev op H d i N p s log key t v f x c h m y g out := by
  unfold schema rule Check.ok Check.params
  cases D.layout <;> cases rev <;> simp only [allowed,Path.limit,Path.depth,Internal.lower,direction,
    Bool.false_eq_true,ite_false,ite_true,RebuildRows.transport,Rename.Target.entry,Rename.key,
    SlotMap.frames,SlotMap.aligned,SlotMap.reads,SlotMap.args,Rename.depth,Joint.mask,Env.nums,Env.obj,
    Inputs.passes,bad,mapped,valid,child,ProofTree.stamp,header,pointer,details,node,value,config,
    lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,Term.subst] <;> rfl


end AuxCheck

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
