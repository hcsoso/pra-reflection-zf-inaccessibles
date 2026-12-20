import TimeTravelZF.BoundaryTIProvenanceFrozenTableNumbers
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

namespace Collect
open Ledger.Facts (pt)
open Support.Check (which)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open TreeScan.ClosedUse (form)
open Aux.Boundary (rawQ rawAnswer graph)
variable {args vals certs origin : Term n} {fallback : Program 3}

namespace Shared
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses)

namespace Reentry
open Annotation (consEq)

namespace OrdinaryRoute
open Service.Least.Drawing
open Service.Least.Drawing.Route

namespace Table
open Numeric.Menu (gate gateEq Routes underRoute agrees)
open TreeScan.Orient (selectYes selectNo)
open Read (subject)


namespace Blocked
open TimeTravelZF.Inaccessible.Induction.Transfer.Funded (Model)
open TimeTravelZF.Inaccessible.Induction.Transfer.Funded
open TimeTravelZF.Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen renaming departure → jumpResult, stored → savedJournal
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers (dataAt finalAt forceNumber reject)
open TimeTravelZF.PackedEngine.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared renaming policyAt → branchPolicy
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → blockCheck
variable {sites₀ : List (Aux.F × Aux.Num)}
variable {M : Model}


open Numeric.Menu (Key atSite)
open TimeTravelZF.Inaccessible.Induction.Transfer
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers (Listed)
open TreeScan.Library
open Aux.Replay.Numeric.Source.Quote (form addr)
variable {book : TimeTravelZF.Inaccessible.Induction.Transfer.Book} {site : Site}
variable {A₀ : Aux.F} {t₀ : Aux.Tree} {term₀ : Aux.Num} {o d : Nat}

theorem coveredNumbers (listed : Listed k book site) :
    Numeric.Menu.atSite site ⊆ Volume.numbers book k := by
  cases listed with
  | ordinary lt h => exact fun _ e => List.mem_append_right _ (List.mem_append_right _ (Numeric.Menu.ordinary lt h e))
  | tower h => exact fun _ e => List.mem_append_right _ (List.mem_append_right _ (Numeric.Menu.tower h e))
  | fixed h => exact Volume.fixedNumeric book h
  | matrix h => exact Volume.numeric book h

def numberWitness (at₀ : ControllerSite.At scanner Δ u ⟨.witnessN A₀ t₀,o,d,Γ⟩) :
    let x := subject u
    let g := Read.context u
    let d := val (form A₀)
    Proof Δ (.conj (.eq x (unaryCell 8 d g (lhs x)))
      (.conj (mem g (tagTerm 11 d))
        (TreeScan.provesAt scanner (lhs x)
          (TreeScan.push d (val (Encode.env (Γ.map Aux.F.liftN))))))) := by
  have ok : (Aux.Tree.witnessN A₀ t₀).check o d Γ = true := at₀.valid.2
  simp only [Aux.Tree.check,Bool.and_eq_true,Aux.containsAt_iff] at ok
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have tail := Encode.ident (Δ := Δ) (Encode.env (Γ.map Aux.F.liftN))
  have shape := at₀.eq.eqTrans (Encode.one 8 ea at₀.same
    (Encode.ident (addr t₀ (A₀ :: Γ.map Aux.F.liftN))))
  have left := (mapOne .leftCode (mapOne .rightCode (mapOne .pred shape))).eqTrans
    (cellLeft _ _ _ _ _)
  exact .conjIntro (shape.eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode left.symmEq (.refl _))))
    (.conjIntro (Links.memberBridge (Encode.presentAt at₀.same ok.1 (Encode.tag 11 ea)))
      (TreeScan.transport left (Encode.cons ea tail).symmEq (at₀.child (.num .here))))


variable (base : Entry sites₀ M k init rest scanner)

def atWitness
    (listed : Listed k book ⟨.witnessN A₀ t₀,o,d,Γ⟩)
    (hit : ControllerSite.At scanner Δ u ⟨.witnessN A₀ t₀,o,d,Γ⟩) :
    Proof Δ (enabledAt (Numeric.Menu.gate (build base (Volume.numbers book k)).key) u) :=
  covers base (row := .bind Γ A₀) _ (coveredNumbers listed (List.mem_cons_self ..))
    ((Numeric.Menu.gateEq (Numeric.Menu.siteKey scanner Γ A₀) u).eqTrans
      ((Numeric.Menu.detect scanner Γ A₀ (subject u) (Read.context u)).give
        (.conjIntro hit.same (numberWitness hit))))

def atInstance
    (listed : Listed k book ⟨.instanceN A₀ term₀ t₀,o,d,Γ⟩)
    (hit : Quoted.At k Δ u ⟨.instanceN A₀ term₀ t₀,o,d,Γ⟩) :
    Proof Δ (enabledAt (Numeric.Menu.gate (build base (Volume.numbers book k)).key) u) := by
  have data := Quoted.numberInstance hit
  have both := Proof.conjRight data
  have pos := Proof.conjRight both
  have present := (mapTwo Lists.member (.refl _) (Proof.conjRight pos).symmEq).eqTrans (Proof.conjLeft pos)
  exact covers base (row := .applyAt A₀ term₀) _ (coveredNumbers listed (List.mem_cons_self ..))
    ((Numeric.Menu.gateEq (Numeric.ApplyNumber.siteKey A₀ term₀) u).eqTrans
      ((Numeric.ApplyNumber.detect A₀ term₀ (subject u) (Read.context u)).give
        (.conjIntro (.conjLeft data) (.conjIntro (.conjLeft both) present))))

def noWitness (S : Situation sites₀ M k init rest scanner (build base (Volume.numbers book k)).reply Δ u)
    (listed : Listed k book ⟨.witnessN A₀ t₀,o,d,Γ⟩)
    (hit : ControllerSite.At scanner Δ u ⟨.witnessN A₀ t₀,o,d,Γ⟩) : Proof Δ .falsum :=
  .impElim (silent _ S) (atWitness base listed hit)

def noInstance (S : Situation sites₀ M k init rest scanner (build base (Volume.numbers book k)).reply Δ u)
    (listed : Listed k book ⟨.instanceN A₀ term₀ t₀,o,d,Γ⟩)
    (hit : Quoted.At k Δ u ⟨.instanceN A₀ term₀ t₀,o,d,Γ⟩) : Proof Δ .falsum :=
  .impElim (silent _ S) (atInstance base listed hit)

end Blocked
end Table

end OrdinaryRoute

end Reentry
end Shared
end Collect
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
