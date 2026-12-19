import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterGraphMemberFacts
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
namespace Numeric
open Source.Quote (form)
open Cert.Vault.Correspondence (agreement)
open Library.Partial (Walk.code)
open Path.Retain (TagReturn.Guard)
open ProofTree.Context (owner equalEnv)
variable {A₀ : Aux.F} {σ₀ : Nat → Aux.Num}
namespace GraphLeaf
open Ledger ArithmeticLeaf
open Forward (issuing tickets respond)
open Source.Quote (addr)
open Library.Encode (ident)

inductive Step where
  | trans (a b c : Nat)
  | edge (a b : Nat)
  | refl (i : Nat)
  | coord (i j l : Nat)
  | cover (i j : Nat)
  | left (i j l : Nat)
  | right (i j l : Nat)
  deriving DecidableEq

namespace Step

def tree : Step → Aux.Tree
  | .trans i j l => .trans i j l
  | .edge i j => .edge i j

  | .refl i => .refl i
  | .coord i j l => .eqCoord i j l

  | .cover i j => .cover i j
  | .left i j l => .eqMember i j l
  | .right i j l => .eqContainer i j l

def offered : Step → Term n
  | .trans i _ l => joinCode 2 (.numeral i) (.numeral l)
  | .edge i j => joinCode 2 (.numeral i) (.numeral j)

  | .refl i => joinCode 0 (.numeral i) (.numeral i)
  | .coord _ j l => joinCode 0 (.numeral j) (.numeral l)

  | .cover i j => joinCode 1 (.numeral i) (.numeral j)
  | .left i _ l => joinCode 1 (.numeral i) (.numeral l)
  | .right i _ l => joinCode 1 (.numeral l) (.numeral i)

def answer (ctx xs : Term n) : Step → Term n
  | .cover _ j => Inputs.pick ctx xs (tagTerm 3 (.numeral j))
  | .left _ j l => Inputs.pick ctx xs (joinCode 1 (.numeral j) (.numeral l))
  | .right _ j l => Inputs.pick ctx xs (joinCode 1 (.numeral l) (.numeral j))
  | _ => Cert.Vault.pathArg
def dest (op : Step) (w ctx xs : Term n) :=
  Depth.atom w (offered op) (answer ctx xs op)

def test (op : Step) (Γ : Aux.Ctx) (x ctx : Term n) :=
  Formula.conj (.eq x (val (addr op.tree Γ))) (.eq ctx (val (Library.Encode.env Γ)))

def encoded (i j : Nat) : Proof Δ (.eq (val (form (.prec i j))) (joinCode 2 (.numeral i) (.numeral j))) :=
  Library.Encode.tag 2 (Library.Encode.join (numeralEquation Library.Encode.args i)
    (numeralEquation Library.Encode.args j))

def encodedEq (i j : Nat) : Proof Δ (.eq (val (form (.eq i j))) (joinCode 0 (.numeral i) (.numeral j))) :=
  Library.Encode.tag 0 (Library.Encode.join (numeralEquation Library.Encode.args i)
    (numeralEquation Library.Encode.args j))

def encodedMem (i j : Nat) : Proof Δ (.eq (val (form (.mem i j))) (joinCode 1 (.numeral i) (.numeral j))) :=
  Library.Encode.tag 1 (Library.Encode.join (numeralEquation Library.Encode.args i)
    (numeralEquation Library.Encode.args j))

def encodedRoof (j : Nat) : Proof Δ (.eq (val (form (.roof j))) (tagTerm 3 (.numeral j))) :=
  Library.Encode.tag 3 (numeralEquation Library.Encode.args j)

def denies {op : Step} {o m : Nat}
    (ok : op.tree.check o m Γ = true)
    (eq : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx)) :
    Proof Δ (mem ctx (Exit.neg (offered op))) := by
  cases op <;> simp only [tree,Aux.Tree.check,Bool.and_eq_true,Aux.containsAt_iff] at ok
  case refl i => exact Links.memberBridge (Library.Encode.presentAt eq ok (Library.Encode.tag 8 (encodedEq i i)))
  case coord i j l => exact Links.memberBridge (Library.Encode.presentAt eq ok.2 (Library.Encode.tag 8 (encodedEq j l)))
  case cover i j => exact Links.memberBridge (Library.Encode.presentAt eq ok.2 (Library.Encode.tag 8 (encodedMem i j)))
  case left i j l => exact Links.memberBridge (Library.Encode.presentAt eq ok.2 (Library.Encode.tag 8 (encodedMem i l)))
  case right i j l => exact Links.memberBridge (Library.Encode.presentAt eq ok.2 (Library.Encode.tag 8 (encodedMem l i)))
  all_goals exact Links.memberBridge (Library.Encode.presentAt eq ok.2 (Library.Encode.tag 8 (encoded _ _)))

def supply {op : Step} {o m : Nat}
    (ok : op.tree.check o m Γ = true)
    (eq : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (board : Proof Δ (Floyd.physical (snapshot k p b)))
    (diag : Proof Δ (Color.Checked.diagonal (snapshot k p b)))
    (old : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels)) :
    Proof Δ (Synthesis.ready k N table p b log bound w (TreeScan.push (offered op) ctx)
      (TreeScan.push (answer ctx xs op) xs) (TreeScan.push (dest op w ctx xs) cs) labels) := by
  cases op <;> simp only [tree,Aux.Tree.check,Bool.and_eq_true,Aux.containsAt_iff] at ok
  case trans i j l =>
    have left := Links.memberBridge (Library.Encode.presentAt eq ok.1.1 (encoded i j))
    have right := Links.memberBridge (Library.Encode.presentAt eq ok.1.2 (encoded j l))
    exact extendOrder old (Floyd.orderTrans (.conjLeft board) (order old left) (order old right))
  case edge i j =>
    have left := Links.memberBridge (Library.Encode.presentAt eq ok.1
      (Library.Encode.tag 1 (Library.Encode.join (numeralEquation Library.Encode.args i)
        (numeralEquation Library.Encode.args j))))
    exact extendOrder old (member old left)

  case refl i =>
    have neg := Links.memberBridge (Library.Encode.presentAt eq ok (Library.Encode.tag 8 (encodedEq i i)))
    have live := deniedLive old neg
    exact extendEquality old (.conjIntro live (.conjIntro live (Ledger.reflex _ (.refl _))))
      (Physical.forward (Color.Checked.read diag live))
  case coord i j l =>
    have left := Links.memberBridge (Library.Encode.presentAt eq ok.1.1 (encodedEq i j))
    have right := Links.memberBridge (Library.Encode.presentAt eq ok.1.2 (encodedEq i l))
    have L := Proof.conjRight (equalAt old left)
    have R := Proof.conjRight (equalAt old right)
    exact extendEquality old (.conjIntro (.conjLeft L) (.conjIntro (.conjLeft R)
      (Ledger.transitive (Ledger.reverse (.conjRight L)) (.conjRight R))))
      (Floyd.sameTrans (.conjLeft board)
        (Floyd.Symmetry.reverse (.conjLeft (.conjRight board)) (GraphLeaf.same old left))
        (GraphLeaf.same old right))

  case cover i j =>
    have roof := Links.memberBridge (Library.Encode.presentAt eq ok.1.1 (encodedRoof j))
    have lt := Links.memberBridge (Library.Encode.presentAt eq ok.1.2 (encoded i j))
    exact extendMember old (order old lt) (Member.covered (.conjRight (roofAt old roof)))
  case left i j l =>
    have e := Links.memberBridge (Library.Encode.presentAt eq ok.1.1 (encodedEq i j))
    have h := Links.memberBridge (Library.Encode.presentAt eq ok.1.2 (encodedMem j l))
    have pts := equalAt old e
    exact extendMember old (Floyd.replaceLeft board (GraphLeaf.same old e) (member old h))
      (Member.subject (.conjLeft pts) (.conjRight (.conjRight pts)) (memberAt old h))
  case right i j l =>
    have e := Links.memberBridge (Library.Encode.presentAt eq ok.1.1 (encodedEq i j))
    have h := Links.memberBridge (Library.Encode.presentAt eq ok.1.2 (encodedMem l j))
    exact extendMember old (Floyd.replaceRight board (member old h)
      (Floyd.Symmetry.reverse (.conjLeft (.conjRight board)) (GraphLeaf.same old e)))
      (Member.target (Ledger.reverse (.conjRight (.conjRight (equalAt old e)))) (memberAt old h))

def mobile {op : Step} {o m : Nat}
    (ok : op.tree.check o m Γ = true)
    (eq : Proof Δ (.eq (val (Library.Encode.env Γ)) ctx))
    (board : Proof Δ (Floyd.physical (snapshot k p b)))
    (state : Proof Δ (Synthesis.ready k N table p b log bound w ctx xs cs labels))
    (old : Proof Δ (Vault.checked k labels tape (snapshot k p b) w ctx xs cs)) :
    Proof Δ (Vault.checked k labels tape (snapshot k p b) w (TreeScan.push (offered op) ctx)
      (TreeScan.push (answer ctx xs op) xs) (TreeScan.push (dest op w ctx xs) cs)) := by
  cases op <;> simp only [tree,Aux.Tree.check,Bool.and_eq_true,Aux.containsAt_iff] at ok
  case cover i j =>
    have roof := Links.memberBridge (Library.Encode.presentAt eq ok.1.1 (encodedRoof j))
    exact protectMember old (sealRoof (.conjRight (roofAt state roof)))
  case left i j l =>
    have e := Links.memberBridge (Library.Encode.presentAt eq ok.1.1 (encodedEq i j))
    have h := Links.memberBridge (Library.Encode.presentAt eq ok.1.2 (encodedMem j l))
    exact protectMember old (sealLeft board (GraphLeaf.same state e) (readSeal (.conjLeft state) old h))
  case right i j l =>
    have e := Links.memberBridge (Library.Encode.presentAt eq ok.1.1 (encodedEq i j))
    have h := Links.memberBridge (Library.Encode.presentAt eq ok.1.2 (encodedMem l j))
    exact protectMember old (sealRight board (GraphLeaf.same state e) (.conjRight (.conjRight (equalAt state e)))
      (readSeal (.conjLeft state) old h))
  all_goals first | exact protectOrder old | exact protectEquality old

def draw {op : Step}
    (hit : Proof Δ (op.test Γ x ctx))
    (old : Proof Δ (Replay.active k init (issuing k (tickets (extra (graph rest)))) (respond k fallback)
      scanner a i table pc x log labels w shelf ctx xs cs)) :
    Proof Δ (Forward.result k init (extra (graph rest)) fallback scanner a i table log labels shelf pc x w ctx xs cs) := by
  cases op
  case trans i j l =>
    exact GraphLeaf.play (d := 10) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 10 (ident (Source.Quote.mk (Source.Quote.lit i)
        (Source.Quote.mk (Source.Quote.lit j) (Source.Quote.lit l))))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case edge i j =>
    exact GraphLeaf.play (d := 11) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 11 (ident (Source.Quote.mk (Source.Quote.lit i) (Source.Quote.lit j))))
      (Proof.conjRight hit).symmEq Library.Encode.zero Library.Encode.zero))
  case refl i =>
    exact GraphLeaf.play (d := 14) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 14 (ident (Source.Quote.lit i))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case coord i j l =>
    exact GraphLeaf.play (d := 16) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 16 (ident (Source.Quote.mk (Source.Quote.lit i)
        (Source.Quote.mk (Source.Quote.lit j) (Source.Quote.lit l))))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case cover i j =>
    exact GraphLeaf.play (d := 12) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 12 (ident (Source.Quote.mk (Source.Quote.lit i) (Source.Quote.lit j))))
      (Proof.conjRight hit).symmEq Library.Encode.zero Library.Encode.zero))
  case left i j l =>
    exact GraphLeaf.play (d := 13) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 13 (ident (Source.Quote.mk (Source.Quote.lit i)
        (Source.Quote.mk (Source.Quote.lit j) (Source.Quote.lit l))))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
  case right i j l =>
    exact GraphLeaf.play (d := 15) (by decide) old ((Proof.conjLeft hit).eqTrans (Library.Encode.cell 0
      (Library.Encode.tag 15 (ident (Source.Quote.mk (Source.Quote.lit i)
        (Source.Quote.mk (Source.Quote.lit j) (Source.Quote.lit l))))) (Proof.conjRight hit).symmEq
      Library.Encode.zero Library.Encode.zero))
end Step

end GraphLeaf
end Numeric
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
