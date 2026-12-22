import TimeTravelZF.CertificateSessionMinimumList

set_option autoImplicit false
set_option maxRecDepth 8000
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Pattern (Slots extend)
open Template
open Template.Standard (Admissible Populated)
open Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded Dynamic
open Session.Final (lateIdle)
open TreeScan Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate
variable {m : Nat} {Δ : List (Formula 2)} {w : Term 2} {σ : Slots 2 m}
variable (slot : Slot 2) (D : Session) {G : Ambient Δ w}
set_option maxHeartbeats 250000
set_option pp.maxSteps 180

open ScanTable.FixedLookup.NumberGate.LiteralPass (remainingThree)
open ScanTable.Bridge (NodeFits LaunchFits sameNot threeEq)

open ScanTable.Bridge (source DirectFits sourceEq)
open ScanTable.FixedLookup (noSets directSets)
open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth)
open ScanTable.FixedBook (full)

open ScanTable.FixedLookup (noSets directSets passSets restoreLaw fixedSites obligation)

open ScanTable.FixedLookup (numbersLaw finalSites remainingLaw reduceNumbers)

open ScanTable.FixedLookup (keysOf)
open ScanTable.FixedLookup.NumberGate (replyLaw fromReply)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric.Menu (Key)

open ScanTable.FixedLookup.NumberGate (truthAt truthRule registeredTruth sitesWidth Handler removeSites resolved)

open ScanTable.FixedLookup renaming result → remainderHit
open Inaccessible.Induction.Transfer
open ScanTable.FixedLookup (outerMiss)
open ScanTable.FixedLookup.NumberGate (off)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ruleAt)

open Session.CommandProof (minimumLaw)

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit
open Session (BranchRoom controllerSend controllerReply)
open Session.MinimumBody (Suffix claim wrapped)

structure CatalogueProof (s : Suffix) (σ : Slots 2 m) (G : Ambient Δ w) where
  scheme : MinimumFold.Scheme
  languageEq : scheme.language = Inaccessible.Induction.language D.k
  templates : scheme.Templates
  xs : Term 2
  params : Term 2
  accepted : Proof Δ (scheme.accepts xs params)
  width : Proof Δ (.eq (.unary scheme.width params) (.unary .succ (.unary .succ (.unary .succ w))))
  contextEq : Proof Δ (.eq (.unary scheme.context params) (G.up.up.up.tail 0))
  claimEq : Proof Δ (.eq (scheme.result xs params)
    (slot.form (extend (extend (extend σ)))
      (claim D (.var (Fin.succ (Fin.succ 0))) (.var (Fin.succ 0)) (.var 0) s)))

def CatalogueProof.close {s : Suffix} (h : CatalogueProof slot D s σ G)
    (room : BranchRoom D.k slot)
    (bound : formulaPeak (MinimumRoute.law Mode.baseline D.k Term.var) < slot.arity)
    (rest back : Program 3)
    (send : D.send = controllerSend D.k s.resume rest)
    (reply : D.reply = controllerReply D.k s.resume back)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (u : Populated G)
    (code : Proof Δ (.eq (slot.code D.test) (slot.code (Mode.Screen.ordinary D.k (Session.MinimumBody.wrapped D.k s))))) :
    HistoryRow (Inaccessible.Induction.language D.k) Δ w (G.tail 0) (slot.form σ (minimumLaw D s.next m)) := by
  rw [← h.languageEq]
  exact Session.MinimumBody.generated room bound s
    (Session.MinimumBody.controllerRoutes s rest back send reply) ok v G u code
    h.scheme h.templates h.xs h.params h.accepted h.width h.contextEq h.claimEq

def generatedLaunch (s : Suffix)
    (room : BranchRoom D.k slot)
    (bound : formulaPeak (MinimumRoute.law Mode.baseline D.k Term.var) < slot.arity)
    (rest back : Program 3)
    (send : D.send = controllerSend D.k s.resume rest)
    (reply : D.reply = controllerReply D.k s.resume back)
    (ok : slot.Good Δ) (v : Admissible Δ σ w) (G : Ambient Δ w)
    (p labels base aux y z : Term m) (src : History.Row m)
    (t : Slot 2) (r b : Program 3) (key : Program 2) (rows : List Key)
    (code : Proof Δ (.eq (slot.code D.test) (slot.code (Mode.Screen.ordinary D.k (Session.MinimumBody.wrapped D.k s)))))
    (catalogue :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let H := slot.trialScope D ok v G (shield D p labels src x y) x y z
      CatalogueProof slot D s (extend σ) H)
    (scan :
      let x := Restart.payload p src labels (Travel.pair base aux)
      let U := slot.stalledScope D ok v G (shield D p labels src x y) x y z
      VariableCases t r b key rows (Inaccessible.Induction.language D.k) Δ
        (.unary .succ (.unary .succ w)) (U.tail 0) (extend (extend σ)) (.var 0)) :
    LaunchWork slot D ok v G p labels base aux y z src s.next t r b key rows := by
  let x := Restart.payload p src labels (Travel.pair base aux)
  have pop := slot.trialPopulated D ok v G (shield D p labels src x y) x y z
  exact ⟨CatalogueProof.close slot D catalogue room bound rest back send reply ok v.up pop code, scan⟩

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
