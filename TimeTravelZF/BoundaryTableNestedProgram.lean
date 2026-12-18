import TimeTravelZF.BoundaryTableNestedLeaf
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
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}

open Lowering
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (header pointer details)
open ProofTree.Path (pick gap useLeft useRight)

/-- Membership and row evidence can contain an ordinary board trace.
Shift that trace when copying the proof into the merged board. -/
def atomicValue (v f x : Term n) :=
  let shifted := Term.binary sendCode x (Merge.count v)
  Path.pick (Path.gap f 1) shifted (Path.pick (Path.gap f 5) shifted x)

def copiedValue (k : Nat) (v f x z a b : Term n) :=
  Path.pick (Path.gap f 8) (Copy.payload k v (noteAt (fst z)))
    (Path.pick (Path.gap f 9) (evidencePair (proofAt a) (proofAt b))
      (Path.pick (Path.gap f 10) (tagTerm 3 (pair (Merge.image k v (lhs x)) (proofAt a)))
        (Path.pick (Path.gap f 11) (tagTerm 4 (pair (lhs x) (proofAt a))) (atomicValue v f x))))

def assemble (k : Nat) (v q f x y z a b : Term n) :=
  TreeScan.node (Cert.header f (copiedValue k v f x z a b) (moved k v y) (update k v q z))
    (useLeft f a) (useRight f b)

def blueprint (k : Nat) : Term 8 :=
  assemble k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

def slotsAt (v q f x y z a b : Term n) : Fin 8 → Term n :=
  Fin.cases v (Fin.cases q (Fin.cases f (Fin.cases x (Fin.cases y (Fin.cases z
    (Fin.cases a (Fin.cases b Fin.elim0)))))))

set_option maxHeartbeats 1600000 in
theorem substitute (k : Nat) (v q f x y z a b : Term n) :
    (blueprint k).subst (slotsAt v q f x y z a b) = assemble k v q f x y z a b := by
  simp only [blueprint,slotsAt,assemble,TreeScan.node,Cert.header,copiedValue,atomicValue,moved,update,renew,
    record,packet,packetNote,Copy.payload,Mixed.frameFor,dest,Exit.branch,Travel.denial,Env.frozen,
    Annotation.encode,keyDot,markDot,Annotation.origin,Annotation.page,Annotation.pivot,counter,
    Annotation.left,Annotation.frame,Annotation.deps,newKey,roof,remaining,Merge.cap,Return.credit,
    translated,Merge.image,Merge.count,size,noteAt,refAt,images,Env.packed,Env.obj,Env.nums,
    useLeft,useRight,Path.firstChild,Path.secondChild,Path.pick,Path.gap,Commute.delta,
    proofAt,evidencePair,tagTerm,lhs,hd,tl,fst,snd,pair,Term.subst_one,Term.subst_zero,Term.numeral,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero]
  rfl

def sources : Fin 8 → Term 3 :=
  slotsAt (fst (.var 2)) (snd (.var 2)) (form (.var 0)) (proofAt (.var 0))
    (owner (.var 0)) (Cert.pointer (.var 0))
    (.ternary .readTable (.var 0) (.var 1) (lhs (.var 0)))
    (.ternary .readTable (.var 0) (.var 1) (rhs (.var 0)))

def step (k : Nat) : Program 3 :=
  .comp (Test.term (blueprint k)) (Test.pack (fun i => Test.term (sources i)))

def run (k : Nat) (v q c : Term n) := Term.binary (paramCourse (step k)) c (pair v q)

end Right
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
