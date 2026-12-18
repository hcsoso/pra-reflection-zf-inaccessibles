import TimeTravelZF.BoundaryTableStableCode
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

namespace Queue

/-- Extract the existential formula and the upper argument index from the
outer cut, then read the corresponding object from the current frame. -/
def load (k : Nat) (cell width₀ data : Term n) :=
  let parts := tl (argument cell)
  let f := tl (snd parts)
  let b := snd (tl (fst parts))
  Term.ternary (stableCode k) width₀ f (pair (Env.get (fst data) b) (snd data))

def loadCode (k : Nat) : Program 3 := Inputs.Test.term (load k (.var 0) (.var 1) (.var 2))

def loadEq (k : Nat) (cell x data : Term n) :
    Proof Δ (.eq (.ternary (loadCode k) cell x data) (load k cell x data)) := by
  have eq := Inputs.Test.termEq (Δ := Δ) (triple cell x data) (load k (.var 0) (.var 1) (.var 2))
  simp only [load,argument,instr,TreeScan.fields,hd,tl,fst,snd,Env.get,pair,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,triple,Fin.cases_zero] at eq
  exact eq

def readEntry (k : Nat) (x w z : Term n)
    (atCell : Proof Δ (.eq t (flightCell f l o h Z U ctx a b))) :
    Proof Δ (.eq (.ternary (loadCode k) t x (pair (Env.obj w) z))
      (.ternary (stableCode k) x f (pair (pt w b) z))) := by
  unfold flightCell at atCell
  dsimp only at atCell
  have op := mapOne .leftCode (mapOne .rightCode (mapOne .leftCode (mapOne .pred atCell)))
  have arg := (mapOne .rightCode (mapOne .pred op)).eqTrans (cellArgument _ _ _ _ _ _)
  have parts := Command.payloadEq arg
  have formula := Command.payloadEq (rightField parts)
  have idx := rightField (Command.payloadEq (leftField parts))
  exact (loadEq k _ _ _).eqTrans (mapThree (stableCode k) (.refl x) formula
    (mapTwo .pairCode (mapTwo getDefault (pairFields.left _ _) idx) (pairFields.right _ _)))

end Queue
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
