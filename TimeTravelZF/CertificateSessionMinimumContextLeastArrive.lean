import TimeTravelZF.CertificateSessionMinimumContextLeastJoint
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
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220

namespace StaticLeast
open Service.Least
open Ledger Path.Retain Reindex
open Service.Least.Drawing (basis stack stashAt appendRecords)
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

open Service.Least.Drawing
open Service.Least.Initial.Journal (bookAt tokens proofsAt)
open Library.Encode (presentAt)
open Links (memberBridge)
open TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
variable {op : Numeric.LeastLeaf.Op} {o m : Nat}

def preserveOne (A : Aux.F)
    (id : Proof Δ (Identity.state k src.log src.board))
    (pos : Proof Δ (Inputs.inRange src.log .zero))
    (len : Proof Δ (.eq (size labels) (size src.log)))
    (eq : Proof Δ (matchesRow dst (Batch.Roofs.write k cfg src (.unary .succ j))))
    (old : Proof Δ (Service.Least.verified k labels cfg.budget table src.log src.board
      (snapshot k src.log src.board) log (size log) w f x c)) (ctx xs cs : Term n) :
    let t := dataAt k A cfg.budget src.log src.board log shelf w ctx xs cs j
    Proof Δ (Service.Least.verified k (paddedAt labels j) cfg.budget table dst.log dst.board
      (snapshot k dst.log dst.board) (bookAt t) (size (bookAt t)) w f x c) := by
  let N := cfg.budget
  let t := Service.Least.Drawing.seed A log shelf w (pick A ctx xs) (pick A ctx cs)
  have row := Service.Least.Drawing.liftOne old id pos len
  have start := Unary.charge row
  have initLog : Proof Δ (.eq (bookAt t) log) :=
    Annotation.head (Annotation.head (Proof.refl t))
  have root := Service.Least.Drawing.moveTrack (.refl _) (.refl _) (.refl _) initLog start
  have final := Proof.impElim (Service.Least.Drawing.across k A N table src.log (debit src.board) labels w t
    (.unary .succ j) _ _ _) root
  exact Service.Least.Drawing.lowerOne old (Service.Least.Drawing.moveTrack (.conjLeft eq)
    (.conjLeft (.conjRight eq)) (.refl _) (.refl _) final)

def group (k : Nat) (g v table labels tape log shelf w ctx xs cs : Term n) :=
  Formula.conj (CutFiles.files k g v labels tape table log shelf w ctx xs cs)
    (.conj (Deep.Saved.valid log shelf) (Credit.funded log))

def output (op : LeastLeaf.Op) (k : Nat) (g v s table labels tape log shelf w ctx xs cs : Term n) :=
  let A := op.predicate
  let t := op.term
  let src := Generate.decode v
  let j := Truth.value w t
  let f : Term n := targetFormula A t
  let x := Inputs.pick ctx xs f
  let c := Join.aligned w ctx xs cs f
  let r := dataAt k A (header g).budget src.log src.board log shelf w ctx xs cs j
  group k g s table (paddedAt labels j) (paddedAt tape j) (bookAt r) (snd r) w
    (Service.Least.formulas A) (Initial.arguments j x (tokens r))
    (Initial.treesAt A w j x c (tokens r) (proofsAt r))

def arrive (ok : op.tree.check o m Γ = true) (hit : Proof Δ (op.test Γ x ctx))
    (state : Proof Δ (secure k g v)) (pos : Proof Δ (Inputs.inRange (Generate.decode v).log .zero))
    (ptr : Proof Δ (.eq (Command.pointer (Generate.decode v).board) .zero))
    (env : Proof Δ (Env.live (width k (Generate.decode v).board) (Env.obj w)))
    (price : Proof Δ (Internal.lower (header g).budget (required (Minimum.goal op.predicate))))
    (eq : Proof Δ (matchesRow (Generate.decode s) (Batch.Roofs.write k (header g) (Generate.decode v)
      (.unary .succ (Truth.value w op.term)))))
    (srcRows : Proof Δ (group k g v table labels tape log shelf w ctx xs cs)) :
    Proof Δ (output op k g v s table labels tape log shelf w ctx xs cs) := by
  let A := op.predicate
  let t := op.term
  let src := Generate.decode v
  let dst := Generate.decode s
  let N := (header g).budget
  let f : Term n := targetFormula A t
  let j := Truth.value w t
  let x := Inputs.pick ctx xs f
  let c := Join.aligned w ctx xs cs f
  have same := (Proof.conjRight hit).symmEq

  simp only [Numeric.LeastLeaf.Op.tree,Aux.Tree.check,Bool.and_eq_true,Aux.containsAt_iff] at ok
  have present := TreeScan.Library.Encode.ident (Δ := Δ) (Source.Quote.form (A.instN t))
  have absent := TreeScan.Library.Encode.tag (Δ := Δ) 8 (Minimum.goalEq A)
  have yes := memberBridge (presentAt same ok.1.2 present)
  have no := memberBridge (presentAt same ok.2 absent)

  have old := Proof.conjLeft srcRows
  have files := Proof.conjLeft old
  have deep := Proof.conjLeft (Proof.conjRight srcRows)
  have bank := Proof.conjRight (Proof.conjRight old)
  have data := Proof.conjRight bank
  have funds := Proof.conjLeft data
  have items := Proof.conjRight data
  have rows : Proof Δ (Synthesis.ready k N table src.log src.board log (size log) w ctx xs cs labels) :=
    .conjIntro (.conjLeft items) (.conjIntro (.conjLeft (.conjRight items))
      (.conjLeft (.conjRight (.conjRight items))))
  have seedData : Proof Δ (receiverInput k A N table src.log src.board log w ctx xs cs) :=
    .conjIntro (.conjLeft rows) (.conjIntro no (.conjIntro ptr (.conjIntro env price)))

  have id := Proof.conjRight state
  have len := Proof.conjLeft funds
  have start : Proof Δ (archiveState k N table src.log (debit src.board) labels log shelf) :=
    .conjIntro (.conjIntro len
      (.conjIntro (.conjIntro (PairFilter.changeLog _ (.refl _) (.conjLeft (.conjRight old)))
        (.conjRight (.conjRight files)))
        (.conjIntro (.conjLeft files) (.conjLeft (.conjRight files))))) deep
  have checked := Proof.conjRight (Proof.conjRight (Proof.conjRight items))
  have keep : Proof Δ (RowBatch.kept k N table src.log src.board log labels tape w ctx xs cs) :=
    .conjIntro (.conjIntro id (.conjIntro pos
      (.conjIntro len (.conjIntro (.conjLeft rows) (.conjLeft (.conjRight rows))))))
      (.conjIntro (.conjLeft (.conjRight funds)) (.conjIntro (.conjLeft (.conjRight (.conjRight funds)))
        (.conjIntro (.conjRight (.conjRight (.conjRight funds))) checked)))
  have joint := Joint.build (.unary .succ j) start (loadSeed A seedData)
    (.conjIntro (RowBatch.charge keep) (.conjIntro (.conjRight (.conjRight srcRows)) (.conjLeft bank)))
    (Numeric.LeastLeaf.Op.prior checked no)
  have journal := Proof.conjRight joint
  have pages := Proof.conjLeft eq
  have board := Proof.conjLeft (Proof.conjRight eq)
  have landed := Numeric.LeastLeaf.Journal.reindex pages board (.refl _) (.refl _) (.refl _) (.refl _) (.conjLeft journal)
  have archive₀ := Proof.conjRight landed
  have core := Proof.conjLeft landed
  have tracking := Proof.conjLeft core
  have tail₀ := Proof.conjRight core
  have valid := Proof.conjRight tail₀
  have stash := Scan.retag (Paste.viewEq k pages board) (.refl _) (.refl _) (.refl _) (.refl _)
    (Proof.conjLeft (Proof.conjRight journal))
  have held := Proof.conjRight (Proof.conjRight (Proof.conjRight tracking))
  have positive := Numeric.LeastLeaf.selected (Proof.conjLeft held)
    (Proof.conjRight (Proof.conjRight valid)) yes
  have run := Proof.conjLeft joint
  have hist := Proof.conjLeft run
  have kept := move pages (.refl _) dst.board (Proof.conjLeft hist)
  have both := Proof.conjRight kept
  have secured := Proof.conjLeft both
  have books := Proof.conjRight both
  have stack := Fresh.moveRows pages board (Proof.conjRight (Proof.conjRight run))
  have post := Service.Least.Initial.ready A (paddedAt labels j) stack
  have live := preserveOne (f := f) (cfg := header g) (src := src) (dst := dst) (shelf := shelf) A id pos len eq
    (.conjIntro (Join.align (.conjLeft rows) yes) (Synthesis.align rows yes)) ctx xs cs
  have guarded := Numeric.LeastLeaf.combine A t (Proof.conjLeft live) positive stash
  have ins := Service.Least.Initial.prepare A t live (.conjLeft post)
  have store := Proof.conjLeft books
  have data := Proof.conjIntro store (.conjIntro (.conjRight books) (.conjRight secured))
  have items := Proof.conjIntro (Proof.conjLeft ins) (.conjIntro (.conjLeft (.conjRight ins))
    (.conjIntro (.conjRight (.conjRight ins)) guarded))
  have funded := Proof.conjIntro (Proof.conjLeft kept) (.conjIntro (.conjLeft tail₀)
    (.conjIntro (.conjLeft valid) (.conjLeft (.conjRight valid))))
  exact .conjIntro (.conjIntro data (.conjIntro (.conjLeft secured) (.conjIntro (.conjRight archive₀)
    (.conjIntro funded items)))) (.conjIntro (.conjRight hist) (.conjLeft archive₀))
end StaticLeast

end Permit
end Loaded
end SetBirth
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
