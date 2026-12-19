import TimeTravelZF.BoundaryTableNestedBankRun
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
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace BankTrace

namespace Span
open Travel.Birth (boundedEdge)

/-- The two points immediately preceding an insert at tick two are
the ordinary base and the roof below that insert. -/
def link (k : Nat) (b x w y : Term n) :=
  Formula.conj (.eq w (.unary .succ x))
    (.conj (.eq y (.unary .succ w))
    (.conj (Internal.lower x (.numeral k))
    (.conj (inBoard k b x)
    (.conj (inBoard k b w)
    (.conj (inBoard k b y)
    (.conj (.eq (Identity.atDot k w b) (Identity.label .zero .one .one))
    (.conj (mem (down b) (pair x w)) (mem (down b) (pair w y)))))))))

def below (y : Term n) := Term.unary .pred y
def support (k : Nat) (b y : Term n) := link k b (below (below y)) (below y) y

structure Triple (Δ : List (Formula n)) (k : Nat) (b x w y : Term n) where
  first : Proof Δ (.eq w (.unary .succ x))
  last : Proof Δ (.eq y (.unary .succ w))
  low : Proof Δ (Internal.lower x (.numeral k))
  hx : Proof Δ (inBoard k b x)
  hw : Proof Δ (inBoard k b w)
  hy : Proof Δ (inBoard k b y)
  roof : Proof Δ (.eq (Identity.atDot k w b) (Identity.label .zero .one .one))
  left : Proof Δ (mem (down b) (pair x w))
  right : Proof Δ (mem (down b) (pair w y))

def unpack (h : Proof Δ (link k b x w y)) : Triple Δ k b x w y := by
  have a := Proof.conjRight h
  have c := Proof.conjRight a
  have d := Proof.conjRight c
  have e := Proof.conjRight d
  have f := Proof.conjRight e
  have g := Proof.conjRight f
  have l := Proof.conjRight g
  exact ⟨.conjLeft h,.conjLeft a,.conjLeft c,.conjLeft d,.conjLeft e,.conjLeft f,.conjLeft g,
    .conjLeft l,.conjRight l⟩

namespace Triple
variable (h : Triple Δ k b x w y)
include h

def pack : Proof Δ (link k b x w y) :=
  .conjIntro h.first (.conjIntro h.last (.conjIntro h.low (.conjIntro h.hx (.conjIntro h.hw
    (.conjIntro h.hy (.conjIntro h.roof (.conjIntro h.left h.right)))))))

def reindex (a : Proof Δ (.eq X x)) (c : Proof Δ (.eq W w)) (d : Proof Δ (.eq I y)) :
    Triple Δ k b X W I where
  first := c.eqTrans (h.first.eqTrans (mapOne .succ a.symmEq))
  last := d.eqTrans (h.last.eqTrans (mapOne .succ c.symmEq))
  low := replaceBound a.symmEq (.refl _) h.low
  hx := replaceBound (.refl _) (mapOne .succ a.symmEq) h.hx
  hw := replaceBound (.refl _) (mapOne .succ c.symmEq) h.hw
  hy := replaceBound (.refl _) (mapOne .succ d.symmEq) h.hy
  roof := (Identity.shiftedEq _ _ _ _ c).eqTrans h.roof
  left := (mapTwo Lists.member (.refl _) (mapTwo .pairCode a c)).eqTrans h.left
  right := (mapTwo Lists.member (.refl _) (mapTwo .pairCode c d)).eqTrans h.right

def recover (e : Proof Δ (.eq I y)) : Proof Δ (support k b I) := by
  have c := (mapOne .pred (e.eqTrans h.last)).eqTrans (predSucc w)
  have a := (mapOne .pred (c.eqTrans h.first)).eqTrans (predSucc x)
  exact (h.reindex a c e).pack

def extendBoard (M p c i f e : Term n) :
    Triple Δ k (afterBirth k M p b c (tag i f e)) x w y where
  first := h.first
  last := h.last
  low := h.low
  hx := Reserve.after _ _ _ _ _ _ h.hx
  hw := Reserve.after _ _ _ _ _ _ h.hw
  hy := Reserve.after _ _ _ _ _ _ h.hy
  roof := (Identity.keep h.hw (fun raw => Return.old _ _ _ _ _ _ raw)).symmEq.eqTrans h.roof
  left := Permanent.preserve _ _ _ _ _ _ h.hx h.hw h.left
  right := Permanent.preserve _ _ _ _ _ _ h.hw h.hy h.right

def wBound : Proof Δ (Internal.lower w (.numeral k)) :=
  replaceBound h.first.symmEq (.refl _) (withinNext h.low)

def yBound : Proof Δ (Internal.lower y (.numeral k)) :=
  replaceBound h.last.symmEq (.refl _) (withinNext h.wBound)

end Triple

def seed (data : BankSeed.Facts Δ k N b) :
    Triple Δ k b (.numeral k) (.numeral (k+1)) (.numeral (k+2)) :=
  ⟨.refl _,.refl _,withinSelf _,data.hx,data.hw,data.hi,Identity.ordinary data.roof,data.first,data.last⟩
end Span

end BankTrace

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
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
