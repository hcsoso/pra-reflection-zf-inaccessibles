import TimeTravelZF.BoundarySupplySourceCall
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

namespace Paste
open Travel.Birth (boundedEdge)
open Ledger.Seal
open Prefix.Check (paged rowValue trace)
variable {ar : Term n}

namespace Route
open Travel.Agreement
open Cert.Vault.Correspondence (agreement)
open Travel.Agreement.ObjectWalk (pairElim)
variable {term₀ : Aux.Num}

/-- The recursive signature fixes the four constructors. It leaves the
three object occurrences and the numerical code to be determined. -/
def pattern (x y e z : Term n) :=
  tagTerm 10 (joinCode 9 (joinCode 1 x y) (joinCode 5 e z))

def skeleton (h₁ : Proof Δ (compatible f (Row.supply a b))) :
    let m := lhs (tl f)
    let n₁ := rhs (tl f)
    Proof Δ (.eq f (pattern (lhs m) (rhs m) (lhs n₁) (rhs n₁))) := by
  have top := Cert.Vault.Dynamic.reveal (j := 9)
    ((Proof.conjLeft (Links.weak h₁)).eqTrans (headEq _ _))
  have body := Signature.unbind (Links.join (formulaEq top.symmEq) h₁)
  have both := Cert.exposePair ((Proof.conjLeft (Links.weak body)).eqTrans (headEq _ _))
  have children := Cert.ordered (Links.join (formulaEq both.symmEq) body)
  have mem := Cert.Vault.Dynamic.Project.splitPair (j := 0)
    ((Proof.conjLeft (Links.weak (Proof.conjLeft children))).eqTrans (headEq _ _))
  have row := Cert.Vault.Dynamic.Project.splitPair (j := 4)
    ((Proof.conjLeft (Links.weak (Proof.conjRight children))).eqTrans (headEq _ _))
  exact top.eqTrans (mapTwo .nodeCode (.refl _)
    (both.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .pairCode mem row))))

def boundZero (h₁ : Proof Δ (Occurrence.matchesAt s .one m q x .zero)) :
    Proof Δ (.eq x .zero) :=
  .impElim (.conjLeft (Occurrence.flip h₁)) (upperOf (zeroAdd .one))

def freeIndex (h₁ : Proof Δ (Occurrence.matchesAt s .one m q y (plus a .one))) :
    Proof Δ (.eq y (plus (.unary .pred y) .one)) := by
  have hi := fitOfGap (addComm (Δ := Δ) .one a)
  have low := Proof.conjLeft (Proof.impElim (Proof.conjRight (Occurrence.flip h₁)) hi)
  let d := Term.binary .sub y .one
  have eq : Proof Δ (.eq y (.unary .succ d)) :=
    low.symmEq.eqTrans ((succAdd .zero d).eqTrans (mapOne .succ (zeroAdd _)))
  have pred := (mapOne .pred eq).eqTrans (predSucc d)
  exact eq.eqTrans ((mapOne .succ pred.symmEq).eqTrans
    ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _))).symmEq)

/-- Read before opening the existential. Here the occurrence walk still
knows that index zero denotes the binder on each side. -/
def slots (h₁ : Proof Δ (ObjectWalk.compare (pattern x y e z) (Row.supply a b) s m q)) :
    Proof Δ (.eq (pattern x y e z) (Row.supply (.unary .pred y) e)) := by
  let f := pattern x y e z
  let g := Row.supply a b
  have l := bodySmaller (Δ := Δ) (.numeral 10) (joinCode 9 (joinCode 1 x y) (joinCode 5 e z))
  have r := bodySmaller (Δ := Δ) (.numeral 10)
    (joinCode 9 (joinCode 1 .zero (plus a .one)) (joinCode 5 b .zero))
  have live := positiveOf (extendBound l (incBound (fitOfGap (zeroAdd _))))
  have room := Rename.initial (Δ := Δ) f (pair s (pair m q))
  have ctx := (ObjectWalk.start (Δ := Δ) s f m q).bind room.cap live
  have body := ObjectWalk.readObject (withinSelf _) (withinSelf _) h₁
  have both := ObjectWalk.readBoth (prevAllowance l) (prevAllowance r) body
  have mem := ObjectWalk.readPair 1 (by decide) (Proof.conjLeft both)
  have left := boundZero (ctx.take (Proof.conjLeft mem))
  have right := freeIndex (ctx.take (Proof.conjRight mem))
  have row := boundZero (ctx.take (ObjectWalk.readRow (Proof.conjRight both)))
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .pairCode
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode left right))
    (mapTwo .nodeCode (.refl _) (mapTwo .pairCode (.refl _) row))))

def bankIndex (f : Term n) := Term.unary .pred (rhs (lhs (tl f)))
def expression (f : Term n) := lhs (rhs (tl f))

def recover (use : Proof Δ (Context.usable N p s log w (Delivery.denial a b) x receiver)) :
    let f := source receiver
    Proof Δ (.eq f (Row.supply (bankIndex f) (expression f))) := by
  have call := Proof.conjRight (Context.call (g := Row.supply a b) use)
  have shape := skeleton (Proof.conjLeft call)
  have walk := changeSource shape (Proof.conjRight (Proof.conjRight call))
  exact shape.eqTrans (slots (Proof.conjLeft walk))

end Route
end Paste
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
