import TimeTravelZF.BoundaryTableDispatchLaw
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

namespace Direct
open ByTable (checks)

namespace Feedback
variable {init : Program 1} {plan rest : Program 3}

/-- The continuation saves the original environment, not the future witness. -/
def continuationAt (w z : Term n) := control .one (pair w z)

def extendAt (k : Nat) (v w z : Term n) :=
  pair (Env.extended false w (endpoint k (Generate.decode v).board)) z

def resumeData (k : Nat) (before packet : Term n) :=
  let data := snd (snd packet)
  pair (fst packet) (extendAt k (snd before) (fst data) (snd data))

def resumeCode (k : Nat) : Program 2 :=
  Inputs.Test.term (resumeData k (.var 0) (.var 1))

def readData (k : Nat) (i v t w z : Term n) :
    Proof Δ (.eq (.binary (resumeCode k) (pair i v) (pair t (continuationAt w z)))
      (pair t (extendAt k v w z))) := by
  let ys : Fin 2 → Term n := Fin.cases (pair i v) (Fin.cases (pair t (continuationAt w z)) Fin.elim0)
  have eq := Inputs.Test.termEq (Δ := Δ) ys (resumeData k (.var 0) (.var 1))
  simp only [resumeData,extendAt,Env.extended,endpoint,width,Generate.decode,fst,snd,pair,
    Term.subst_binary,Term.subst_unary,Term.subst,ys,Fin.cases_zero] at eq
  have data : Proof Δ (.eq (snd (snd (pair t (continuationAt w z)))) (pair w z)) := rightField (pairFields.right t (continuationAt w z))
  have pre : Proof Δ (.eq (snd (pair i v)) v) := pairFields.right i v
  have b := mapOne .rightCode (mapOne .leftCode (mapOne .leftCode pre))
  exact eq.eqTrans (mapTwo .pairCode (pairFields.left _ _) (mapTwo .pairCode
    (mapTwo (Aux.Replay.Numeric.extendFrame false) (leftField data)
      (mapOne .pred (mapOne (Machine.width k) b))) (rightField data)))

/-- The same decoding works before and after a physical step. The
witness comes from the board before the next command in both cases. -/
def handle (k : Nat) (handler : Program 3) : Program 3 :=
  handler.apply₃ (.proj 0) ((resumeCode k).apply₂ (.proj 0) (.proj 1)) (.proj 2)

def handleEq (k : Nat) (handler : Program 3) (i v t w z g : Term n) :
    Proof Δ (.eq (.ternary (handle k handler) (pair i v) (pair t (continuationAt w z)) g)
      (.ternary handler (pair i v) (pair t (extendAt k v w z)) g)) := by
  let ys := triple (pair i v) (pair t (continuationAt w z)) g
  exact ternaryComp handler (.proj 0) _ (.proj 2) ys (.equation (.proj 0 ys))
    ((binaryComp (resumeCode k) (.proj 0) (.proj 1) ys (.equation (.proj 0 ys))
      (.equation (.proj 1 ys))).eqTrans (readData _ _ _ _ _ _)) (.equation (.proj 2 ys))

end Feedback
end Direct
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
