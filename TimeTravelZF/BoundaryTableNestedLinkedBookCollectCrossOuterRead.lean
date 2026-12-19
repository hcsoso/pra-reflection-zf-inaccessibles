import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterLogical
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

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex
namespace Outer
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace Read
open Theory.Compile.TowerReplay (rules fromLibrary)

def subject (u : Term n) := snd (Replay.headPair (snd (snd u)))
def context (u : Term n) := fst (Replay.inputs (snd (snd u)))

/-- Test the child directly. It may be justified by a quotation path
even if the parent was accepted by a different scanner. -/
def accepts (scanner : Program 3) (u : Term n) :=
  restriction scanner (subject u) (context u)

def gate (scanner : Program 3) : Program 1 := Inputs.Test.code (accepts scanner (.var 0))

theorem subst {m : Nat} (σ : Fin n → Term m) (scanner : Program 3) (u : Term n) :
    (accepts scanner u).subst σ = accepts scanner (u.subst σ) := by
  simp only [accepts,subject,context,restriction,unaryCell,Stock.cellTerm,tagTerm,
    Travel.sub,TreeScan.provesAt,TreeScan.argument,TreeScan.instr,TreeScan.fields,
    Replay.inputs,Replay.headPair,Replay.data,lhs,hd,tl,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst]

def detect (scanner : Program 3) (u : Term n) :
    Inputs.Test.Reflects (Fin.cases u Fin.elim0) (gate scanner) (accepts scanner u) := by
  have free : QuantifierFree (accepts scanner (.var 0) (n := 1)) :=
    .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  have ok := Inputs.Test.correct (Fin.cases u Fin.elim0) free
  rw [subst] at ok
  exact ok

def handler : Handler k init rest fallback scanner where
  gate := gate scanner
  program := reduceCode
  correct := by
    intro m Γ a table j u old _ hit
    exact transport (reduceEq a j u) (reduction old ((detect scanner u).take hit))

def acceptChild (cell : Proof Δ (.eq x (unaryCell 1 h ctx l)))
    (sub : Proof Δ (Travel.sub h ctx))
    (proof : Proof Δ (TreeScan.provesAt scanner l h)) :
    Proof Δ (restriction scanner x ctx) := by
  have eq : Proof Δ (.eq (TreeScan.argument x) h) :=
    (mapOne .rightCode (mapOne .pred (mapOne .leftCode (mapOne .rightCode
      (mapOne .leftCode (mapOne .pred cell)))))).eqTrans (cellArgument _ _ _ _ _ _)
  have body : Proof Δ (.eq (lhs x) l) :=
    (mapOne .leftCode (mapOne .rightCode (mapOne .pred cell))).eqTrans (cellLeft _ _ _ _ _)
  exact .conjIntro (cell.eqTrans (mapTwo .nodeCode
    (mapTwo .pairCode (.refl .one) (mapTwo .pairCode (mapTwo .nodeCode (.refl _) eq.symmEq)
      (.refl _))) (mapTwo .pairCode body.symmEq (.refl _))))
    (.conjIntro ((mapTwo Lists.included eq (.refl _)).eqTrans sub)
      ((mapTwo (TreeScan.checkAt scanner) body eq).eqTrans proof))

def promote (k : Nat) (h : Proof Δ (restriction Replace.scanner x ctx)) :
    Proof Δ (restriction (rules k) x ctx) :=
  .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (Thin.Books.admit k (.conjRight (.conjRight h))))

def closed {A : Aux.F} (k : Nat) (d : Aux.Replay.Numeric.Source.Closed A) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.closed d)
    (en : Proof Δ (TreeScan.enabled (ClosedUse.rule d) Replace.scanner x ctx)) :
    Proof Δ (restriction (rules k) x ctx) := by
  have info := ClosedUse.elim d en
  exact acceptChild (.conjLeft info) (subCons (Links.memberBridge (.conjRight info)) (subNil ctx))
    (fromLibrary k (Library.closedRoot d j lt same))

def saved (k : Nat) (d : Replace.Saved) (j : Nat) (lt : j < 13)
    (same : Library.book j = Library.saved d)
    (en : Proof Δ (TreeScan.enabled d.gateP Replace.scanner x ctx)) :
    Proof Δ (restriction (rules k) x ctx) := by
  have info := d.elim en
  exact acceptChild (.conjLeft info) (Links.subsetBridge d.gamma.length (.conjRight info))
    (fromLibrary k (Library.savedRoot d j lt same))

def law (k : Nat) (init : Program 1) (rest fallback test : Program 3) (a table j u : Term n) :=
  Formula.imp (atBranch k init rest fallback (rules k) a table u)
    (.imp (ruleAt test Replace.scanner u)
      (.conj (enabledAt (gate (rules k)) u)
        (advanced k init rest fallback (rules k) a table u (.ternary reduceCode a j u))))

def link {test : Program 3} (k : Nat)
    (proof : ∀ {m : Nat} {Γ : List (Formula m)} {x ctx : Term m},
      Proof Γ (TreeScan.enabled test Replace.scanner x ctx) → Proof Γ (restriction (rules k) x ctx))
    (a table j u : Term n) : Proof Δ (law k init rest fallback test a table j u) := by
  let P := atBranch k init rest fallback (rules k) a table u
  let Q := ruleAt test Replace.scanner u
  have old : Proof (Q :: P :: Δ) P := .logical (.premise (.succ .zero))
  have ok : Proof (Q :: P :: Δ) (accepts (rules k) u) := proof (.logical (.premise .zero))
  exact .impIntro (.impIntro (.conjIntro ((detect _ _).give ok)
    (transport (reduceEq a j u) (reduction old ok))))

end Read
end Outer
end Vault
end Cross

end Collection

end Book

end Tail

end Selected

end Source

end Edges

end Active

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
