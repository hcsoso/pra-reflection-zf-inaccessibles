import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularInverse
import TimeTravelZF.CertificateSessionMinimumMajorantRowsEntry
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement
open Inaccessible.Deduction.Permanent Inaccessible.Deduction.Permanent.Merge.Reserve
open History History.Generate.Command Launch.BankSeed.Numerals.Batch.Supply
open Travel.Agreement.ProofTree Travel.Agreement.ProofTree.Depth
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (refAt)
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair.Left.Register (clock papers localData clauses modeAt)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded (secure secureSub)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Landing renaming landedAt → tripArrived
open Arithmetic.Certificate.FamilyCode renaming right → takeR
open Arithmetic.Certificate.Parameter
open Depth.Ledger
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (syncSaved)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Service.Regular
open Annotation (counter)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Least (formulas replies certificates)


open Arithmetic.Certificate.Majorant
open Arithmetic.Certificate.MinimumRebuildCode (Produces)

open Arithmetic.Certificate (program)
open Arithmetic.Certificate.GateCode (Generates)
open TreeScan.Library.Encode (val)
open Source.Quote (form)
open Script.Scan

open Service.Least (verified)
open Cert.Vault.Correspondence (agreement)
open Cert (pointer)
open NumericLift (rebuild castLink)
open Script.Scan TreeScan.Travel.Grid
open TreeScan.Library
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Arithmetic.Certificate.Majorant.Lift (Syntax Plan)
open Arithmetic.Certificate (term)
namespace RegularLift
variable {c d f h x y a u w z i j labels log bound : Term n}

open Service.Least (indexed payload certify rebuilt)
open ObjectWalk
open Minimum (template oldPayload testPayload templateCompatible shiftReader replaceTest)
open Source.Quote (num)
open Track.Batch (changeRight)
variable {r m q l ctx xs cs Q G : Term n}

def entries (l j r : Term n) :=
  TreeScan.push (Exit.neg l) (Travel.mapped Minimum.entryCode (.unary Lists.indices j) (entryArgs r))

def questionEq (Q r : Term n) :=
  Formula.eq Q (joinCode 9 (val (form (.lt (.var 0) (.var 1)))) r)

def shiftBack (parts : Proof Δ (questionEq Q r))
    (link : Proof Δ (agreement (Minimum.frame w i) (Minimum.frame w j) (tagTerm 11 Q) (entryTrial i r)))
    (call : Proof Δ (ByTable.caller N table s log f x t z v m
      (entryTrial i r) (Minimum.frame w j) (Env.obj (Minimum.frame w j)))) :
    Proof Δ (ByTable.caller N table s log f x t z v m (tagTerm 11 Q)
      (Minimum.frame w i) (Env.obj (Minimum.frame w i))) := by
  have expand : Proof Δ (.eq (tagTerm 11 Q) (Minimum.template oldPayload r)) :=
    mapTwo .nodeCode (.refl _) (parts.eqTrans
      (mapTwo .nodeCode (.refl _) (mapTwo .pairCode
        (Encode.tag 7 (Encode.join (Encode.ident _) (Encode.ident _))) (.refl _))))
  have shape := Links.join (Links.formulaEq expand)
    (templateCompatible oldPayload r (testPayload i))
  have data := Proof.conjRight call
  have E := Proof.conjRight data
  have V := Proof.conjRight E
  have obj := shiftReader (Δ := Δ) w j i
  refine .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft data)
    (Signature.reverse shape)) (.conjIntro
    ((Proof.conjLeft E).eqTrans link.symmEq) ?_))
  exact changeRight expand.symmEq
    (.conjIntro (Pass.bindings (.refl _) obj (replaceTest oldPayload (.conjLeft V)))
      (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) obj (.refl .one))
        (replaceTest oldPayload (.conjRight V))))

def recoverTrial (labels : Term n)
    (parts : Proof Δ (questionEq Q r))
    (link : Proof Δ (agreement (Minimum.frame w i) (Minimum.frame w j) (tagTerm 11 Q) (entryTrial i r)))
    (rows : Proof Δ (Shelf.valid k N table p b log bound (Minimum.frame w j) (entries l j r) xs cs))
    (lt : Proof Δ (Internal.lower j (.unary .succ i))) :
    let x := Env.get xs (.unary .succ i)
    let z := Cert.pointer (Env.get cs (.unary .succ i))
    Proof Δ (Service.Least.verified k labels N table p b (snapshot k p b) log bound (Minimum.frame w i)
      (Exit.neg (tagTerm 11 Q)) x (rebuilt (tagTerm 11 Q) x (Minimum.frame w i) z)) := by
  have slot := Track.behind (Exit.neg l) ((mappedSlot Minimum.entryCode (entryArgs r) (rangeSlot lt)).eqTrans
    (mapOne .succ (entryRead i r)))
  have saved := Service.Least.indexed rows slot (Service.Least.payload rows slot)
  exact Service.Least.certify labels (.conjIntro (shiftBack parts link (.conjLeft saved)) (.conjRight saved))

def lowerGoal (eq : Proof Δ (.eq G g)) (shape : Proof Δ (compatible G l))
    (link : Proof Δ (agreement (Minimum.frame w j) w l g))
    (tests : Proof Δ (.imp (Joint.valid f l s m (Env.obj (Minimum.frame w j)))
      (Joint.valid f G s m (Env.obj (Minimum.frame w j)))))
    (call : Proof Δ (ByTable.caller N table s log f x t z v m l (Minimum.frame w j) (Env.obj (Minimum.frame w j)))) :
    Proof Δ (ByTable.caller N table s log f x t z v m g w (Env.obj w)) := by
  have data := Proof.conjRight call
  have E := Proof.conjRight data
  have V := changeRight eq (Proof.impElim tests (.conjRight E))
  have obj := (Proof.conjLeft (Env.extendEq (Δ := Δ) true w j)).symmEq
  exact .conjIntro (.conjLeft call) (.conjIntro (Links.join (.conjLeft data)
    (Signature.reverse (Links.join (Links.formulaEq eq.symmEq) shape))) (.conjIntro
    ((Proof.conjLeft E).eqTrans link)
      (.conjIntro (Pass.bindings (.refl _) obj (.conjLeft V))
        (Pass.bindings (.refl _) (mapTwo (Lists.transform (.proj 1)) obj (.refl .one))
          (.conjRight V)))))

def goalTests (s w j cs G l : Term n) :=
  let z := fst (Cert.pointer (Env.get cs .zero))
  let f := Links.sourceF (refAt z)
  let m := Track.Batch.images z
  Formula.imp (Joint.valid f l s m (Env.obj (Minimum.frame w j))) (Joint.valid f G s m (Env.obj (Minimum.frame w j)))

def recoverGoal (labels : Term n)
    (eq : Proof Δ (.eq G g)) (shape : Proof Δ (compatible G l))
    (link : Proof Δ (agreement (Minimum.frame w j) w l g))
    (tests : Proof Δ (goalTests (snapshot k p b) w j cs G l))
    (rows : Proof Δ (Shelf.valid k N table p b log bound (Minimum.frame w j) (entries l j r) xs cs)) :
    let z := Cert.pointer (Env.get cs .zero)
    Proof Δ (Service.Least.verified k labels N table p b (snapshot k p b) log bound w
      (Exit.neg g) (hd xs) (rebuilt g (hd xs) w z)) := by
  have slot : Proof Δ (Travel.slot (entries l j r) .zero (Exit.neg l)) := lookupFirst _ _
  have top := (Service.Least.payload rows slot).eqTrans (mapOne .succ (Row.headSlot _))
  have saved := Service.Least.indexed rows slot top
  exact Service.Least.certify labels (.conjIntro (lowerGoal eq shape link tests (.conjLeft saved))
    (.conjRight saved))

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
