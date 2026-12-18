import TimeTravelZF.BoundaryTableNestedNext
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

variable {shelf : Term n}
namespace Control
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback renaming control → commandState
variable {init : Program 1} {rest decide : Program 3}

def callState (ctx cs f log shelf : Term n) :=
  commandState (.numeral 2) (pair f (pair (pair ctx cs) (pair log shelf)))

def opcodeAt (ctx cs f : Term n) :=
  let z := selectedKey ctx cs f
  request (note z) (source z)

def resumeState (k : Nat) (g ctx cs f log shelf : Term n) :=
  let z := selectedKey ctx cs f
  let t := note z
  let N := (header g).budget
  let h := TreeScan.push (source z) (savedCtx z)
  let xs := TreeScan.push (ProofTree.Move.proofAt (liveTree k N ctx cs f)) (savedXs z)
  let trees := TreeScan.push (returnedTree k N ctx cs f) (savedTrees shelf z)
  commandState (.numeral 3) (pair (pair (.unary .succ (counter t)) (Annotation.left t))
    (pair (target ctx cs f) (pair (pair h xs) (pair trees (pair log shelf)))))

def response (postMove : Bool) (k : Nat) (g ctx cs f log shelf : Term n) :=
  if postMove then resumeState k g ctx cs f log shelf else opcodeAt ctx cs f

def blueprint (postMove : Bool) (k : Nat) : Term 6 :=
  response postMove k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

set_option maxHeartbeats 2200000 in
theorem substitute (postMove : Bool) (k : Nat) (g ctx cs f log shelf : Term n) :
    (blueprint postMove k).subst (Reframe.values g ctx cs f log shelf) =
      response postMove k g ctx cs f log shelf := by
  cases postMove
  · simp only [blueprint,response,ite_false,Bool.false_eq_true,opcodeAt,request,askTrip,Command.ticket,
      addr,Denials.rank,source,sourceF,refAt,note,noteAt,selectedKey,Cert.pointer,Cert.details,
      keyDot,markDot,Annotation.origin,Inputs.pick,Exit.pos,Env.get,Exit.neg,TreeScan.push,
      hd,pair,fst,snd,Term.subst_one,Term.numeral,Term.subst_zero,Term.subst_binary,Term.subst_unary,Term.subst]
    rfl
  · simp only [blueprint,response,ite_true,resumeState,commandState,header,selectedKey,note,noteAt,
      source,sourceF,Links.context,savedCtx,savedXs,savedTrees,address,Links.number,refAt,liveTree,returnedTree,
      target,ProofTree.Context.resume,Exit.branch,ProofTree.Move.proofAt,liveOwner,ProofTree.Context.owner,
      Cert.pointer,Cert.details,Inputs.pick,Exit.pos,Env.get,Exit.neg,TreeScan.push,Annotation.left,
      Annotation.frame,counter,Annotation.deps,Annotation.origin,saved,trip,ChoiceBatch.pasteData,
      Merge.dot,Travel.fields,levelAt,first,second,amountAt,historyA,historyB,markDot,indices,
      Path.Retain.rebuild,Path.run,Path.runAt,Path.pack,Path.addr,Path.radius,Path.limit,plus,
      Right.run,Right.moved,Env.packed,Env.obj,Env.nums,translated,Merge.count,size,
      hd,pair,fst,snd,Term.subst_one,Term.numeral,Term.subst_zero,Term.subst_binary,Term.subst_unary,Term.subst]
    rfl

def inputs : Arguments 3 6 :=
  let L := fun x : Program 3 => leftCode.apply₁ x
  let R := fun x : Program 3 => rightCode.apply₁ x
  let q := R (R (.proj 1))
  let u := L (R q)
  let v := R (R q)
  .cons (.proj 2) (.cons (L u) (.cons (R u) (.cons (L q) (.cons (L v) (.cons (R v) .nil)))))

def execute (postMove : Bool) (k : Nat) : Program 3 :=
  .comp (Test.term (blueprint postMove k)) inputs

end Control
end Shelf
end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
