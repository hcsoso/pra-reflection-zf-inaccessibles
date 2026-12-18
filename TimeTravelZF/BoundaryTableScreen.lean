import TimeTravelZF.BoundaryTableNextLaw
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

/-- The first instruction below the service is the cut introducing
the bounded definition. Save the updated frame across its marked pair. -/
def queuePair (data : Term n) := Queue.cons (askPair .zero) data
def pairPlan (after : Program 3) : Program 3 := (Inputs.Test.term (queuePair (.var 0))).apply₁ after

def pairPlanEq (after : Program 3) (a v d g : Term n) :
    Proof Δ (.eq (.ternary (pairPlan after) a (pair v d) g)
      (Queue.cons (askPair .zero) (.ternary after a (pair v d) g))) := by
  let ys : Fin 1 → Term n := Fin.cases (.ternary after a (pair v d) g) Fin.elim0
  have eq := Inputs.Test.termEq (Δ := Δ) ys (queuePair (.var 0))
  simp only [queuePair,Queue.cons,askPair,Command.ticket,pair,Term.subst_binary,
    Term.subst_zero,Term.subst_one,Term.subst,ys,Fin.cases_zero] at eq
  exact (unaryComp _ after (triple a (pair v d) g) (.refl _)).eqTrans eq

def screenDriver (k : Nat) (init : Program 1) (entry after : Program 3) :=
  active k init (issue k entry Ordinary.tick) (handle k (pairPlan after))

def screenQueue (k : Nat) (init : Program 1) (entry after : Program 3) (g i : Term n) :=
  cursor k init (issue k entry Ordinary.tick) (handle k (pairPlan after)) g i

variable {init : Program 1} {entry after : Program 3}

def screenCommands
    (go : Proof Δ (resumed k init entry Ordinary.tick (pairPlan after) g i w z y)) :
    let driver := screenDriver k init entry after
    let v := regs k driver g i
    let t := regs k driver g (.unary .succ i)
    Proof Δ (.conj (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
      (.conj (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
        (.eq (screenQueue k init entry after g (two i))
          (.ternary after (pair i v) (pair t (pair (Env.extended false w y) z)) g)))) := by
  have tick := (Proof.conjLeft go).eqTrans (Ordinary.tickEq _ _ _)
  have queue := (Proof.conjRight go).eqTrans (pairPlanEq after _ _ _ _)
  have pairCmd := Queue.emit k (callback k init (program k (issue k entry Ordinary.tick)
    (handle k (pairPlan after))) (issue k entry Ordinary.tick) (issue k entry Ordinary.tick)) queue
  exact .conjIntro tick (.conjIntro pairCmd (Queue.pop queue))

end Feedback

namespace Fixed
open Aux.Boundary (powerContext)

def screenContext (k j : Nat) := nextContext 0 2 (powerContext (powerFrameAt k j))
def screenTree {k j : Nat} (hj : j ≤ k) :=
  Aux.Replay.lower (afterPower j 0 (frameFacts hj).1).erase (screenContext k j)

def screenParts {k j : Nat} (hj : j ≤ k) : Aux.F × Aux.Tree × Aux.Tree :=
  match screenTree hj with
  | .cut A left right => (A,left,right)
  | t => (.roof 0,t,t)

theorem screenShape {k j : Nat} (hj : j ≤ k) :
    screenTree hj = .cut (screenParts hj).1 (screenParts hj).2.1 (screenParts hj).2.2 := rfl

def screenFormula {k j : Nat} (hj : j ≤ k) : Term n := val (Source.Quote.form (screenParts hj).1)
def screenLeft {k j : Nat} (hj : j ≤ k) : Term n :=
  Library.Encode.raw (screenParts hj).2.1 ((screenParts hj).1 :: screenContext k j)
def screenRight {k j : Nat} (hj : j ≤ k) : Term n :=
  Library.Encode.raw (screenParts hj).2.2 ((screenParts hj).1.neg :: screenContext k j)
def screenCell {k j : Nat} (hj : j ≤ k) : Term n :=
  cutCell (screenFormula hj) (val (Source.Quote.contextP (screenContext k j))) (screenLeft hj) (screenRight hj)

def screenEq {k j : Nat} (hj : j ≤ k) :
    Proof Δ (.eq (Library.Encode.raw (screenTree hj) (screenContext k j)) (screenCell hj)) := by
  rw [screenShape hj]
  exact Library.Encode.two (Library.Encode.ident _) (Library.Encode.ident _)
    (Library.Encode.ident _) (Library.Encode.ident _)

end Fixed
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
