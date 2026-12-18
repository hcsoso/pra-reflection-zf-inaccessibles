import TimeTravelZF.BoundarySupplyHigherPair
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

def drawCode : Program 1 := Inputs.Test.term (askDraw (Permanent.roof (snd (.var 0))))
def tripCode : Program 1 :=
  Inputs.Test.term (Cert.pointer (TreeScan.rhs (snd (.var 0))))

def drawEq (j : Term n) :
    Proof Δ (.eq (.unary drawCode (pair .zero j)) (askDraw (Permanent.roof j))) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Fin.cases (pair .zero j) Fin.elim0)
    (askDraw (Permanent.roof (snd (.var 0))))
  simp only [askDraw,Command.ticket,Permanent.roof,Source.cell,snd,pair,
    Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst] at h
  exact h.eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .nodeCode (.refl _) (pairFields.right _ _))))

def tripEq (t : Term n) :
    Proof Δ (.eq (.unary tripCode (pair .one t)) (Cert.pointer (TreeScan.rhs t))) := by
  have h := Inputs.Test.termEq (Δ := Δ) (Fin.cases (pair .one t) Fin.elim0)
    (Cert.pointer (TreeScan.rhs (snd (.var 0))))
  simp only [Cert.pointer,Cert.details,TreeScan.rhs,hd,tl,snd,pair,
    Term.subst_unary,Term.subst] at h
  exact h.eqTrans (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (mapOne .leftCode (mapOne .pred (mapOne .rightCode (mapOne .rightCode
      (mapOne .pred (pairFields.right _ _)))))))))

def tailCode (reader rest : Program 3) :=
  Program.ifZero.apply₃ (Program.pred.apply₁ (Program.leftCode.apply₁ reader))
    (OrdinaryCall.dispatch (tripCode.apply₁ reader)) rest

def schedule (reader rest : Program 3) :=
  Program.ifZero.apply₃ (Program.leftCode.apply₁ reader) (drawCode.apply₁ reader) (tailCode reader rest)

variable {reader rest : Program 3}

def selectDraw (rest : Program 3) (h : Proof Δ (.eq (.ternary reader i v g) (pair .zero j))) :
    Proof Δ (.eq (.ternary (schedule reader rest) i v g) (askDraw (Permanent.roof j))) := by
  let ys := triple i v g
  have code := (unaryComp .leftCode reader ys h).eqTrans (pairFields.left _ _)
  have val := (unaryComp drawCode reader ys h).eqTrans (drawEq j)
  exact (ternaryComp .ifZero _ _ (tailCode reader rest) ys code val (.refl _)).eqTrans (zeroBranch _ _)

def selectTrip (rest : Program 3) (h : Proof Δ (.eq (.ternary reader i v g) (pair .one t))) :
    let r := TreeScan.rhs t
    Proof Δ (.eq (.ternary (schedule reader rest) i v g)
      (OrdinaryCall.request (Physical.note r) (Physical.source r))) := by
  let ys := triple i v g
  have code := (unaryComp .leftCode reader ys h).eqTrans (pairFields.left _ _)
  have test := (unaryComp .pred _ ys code).eqTrans (predSucc .zero)
  have ptr := (unaryComp tripCode reader ys h).eqTrans (tripEq t)
  have val := (unaryComp OrdinaryCall.returnCode _ ys ptr).eqTrans (OrdinaryCall.returnEq _)
  have tail := (ternaryComp .ifZero _ _ rest ys test val (.refl _)).eqTrans (zeroBranch _ _)
  exact (ternaryComp .ifZero _ (drawCode.apply₁ reader) _ ys code (.refl _) tail).eqTrans (succBranch _ _ _)

def selectRest (rest : Program 3)
    (h : Proof Δ (.eq (fst (.ternary reader i v g)) (.unary .succ (.unary .succ a)))) :
    Proof Δ (.eq (.ternary (schedule reader rest) i v g) (.ternary rest i v g)) := by
  let ys := triple i v g
  have code := (unaryComp .leftCode reader ys (Proof.refl (Δ := Δ) _)).eqTrans h
  have test := (unaryComp .pred _ ys code).eqTrans (predSucc _)
  have tail := (ternaryComp .ifZero _ (OrdinaryCall.dispatch (tripCode.apply₁ reader))
    rest ys test (.refl _) (.refl _)).eqTrans (succBranch _ _ _)
  exact (ternaryComp .ifZero _ (drawCode.apply₁ reader) _ ys code (.refl _) tail).eqTrans (succBranch _ _ _)

end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
