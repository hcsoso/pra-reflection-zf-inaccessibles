import TimeTravelZF.CertificateSessionMinimumMajorantRowsAgreementLift
import TimeTravelZF.CertificateSessionMinimumMajorantRowsLeastSyntax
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


namespace AgreementCost
open TreeScan.Library.Partial.Walk (entry run)
open TreeScan.Library.Partial


open Arithmetic.Certificate.Majorant.NegLift (Syntax Plan)


attribute [local irreducible] Arithmetic.Certificate.term
variable {p : Aux.F → Position n} {f : Aux.F → Aux.F} {src : Bool}
variable {w x : Aux.F → Term n}
open Source.Quote (num)
open Minimum (frame literal closeLiteral boundSlot)
open Arithmetic.Certificate (term)

def comparison (i : Term n) :=
  joinCode 7 (val (num (.var 0))) (literal i)

def compareOut (w i : Term n) :=
  Library.Partial.label (Minimum.frame w i) 1 (.lt (.var 0) (.var 1))

theorem compareBound (w i j : Term n) {r u : Aux.F → Term n} (hr : Small r) (hu : Small u) :
    Der (fun A => go true (comparison i) (compareOut w i)
      (r A) (u A) (.numeral 1) (Env.nums (Minimum.frame w j))) := by
  have l : Equal (fun _ => targetAt true (val (num (.var 0))) (.numeral 1) (Env.nums (Minimum.frame w j)))
      (fun _ => termLabel 1 (Minimum.frame w i) (.var 0)) :=
    .fixed ((Library.Partial.closeEq 1 (Env.nums (Minimum.frame w j)) (.var 0)).eqTrans
      (Library.Partial.closeEq 1 (Env.nums (Minimum.frame w i)) (.var 0)).symmEq)
  have t : Equal (fun _ => targetAt true (literal i) (.numeral 1) (Env.nums (Minimum.frame w j)))
      (fun _ => termLabel 1 (Minimum.frame w i) (.var 1)) :=
    .fixed ((closeLiteral i _).eqTrans (boundSlot w i).symmEq)
  have law := pairRuleBound true 7 (.inr rfl)
    (a := fun _ => val (num (.var 0))) (b := fun _ => literal i)
    (d := fun _ => .numeral 1) (v := fun _ => Env.nums (Minimum.frame w j))
    (.constant _) (.constant _) l.dst t.dst hr hu (.constant _) (.constant _)
  exact useLaw (useLaw law l.cert) t.cert

theorem closedTrial (w i j : Term n) :
    Equal (fun A => Library.Partial.Walk.code (Minimum.frame w j) (Minimum.trial A i))
      (fun A => tagTerm 11 (joinCode 9 (compareOut w i)
        (Library.Partial.label (Minimum.frame w j) 1 (A.substN (Aux.under Aux.nextVar))))) := by
  let y := Minimum.frame w j
  let f (A : Aux.F) : Term n := Minimum.trial A i
  let p (A : Aux.F) : Position n :=
    ⟨y,.zero,.unary .pred (f A),Rename.key (f A) (Env.nums y),1⟩
  have rest := (readVal (n := n) (codePrice syntaxRest)).out.src
  have cmp : Small (fun _ => comparison i) := .constant _
  have join : Small (fun A => joinCode 9 (comparison i) (Minimum.rest A)) :=
    bin .nodeCode (x := fun _ => .numeral 9) (.constant _) (bin .pairCode cmp rest)
  have root : Small f := bin .nodeCode (x := fun _ => .numeral 11) (.constant _) join
  have values : Small (fun _ => Env.nums y) := .constant _
  have initial : Small (fun A => Rename.key (f A) (Env.nums y)) := bin .pairCode root values
  have hs := un .pred root
  have hp : Below (fun A => cost (p A)) :=
    (Below.constant (term y)).join ((Below.constant (term (Term.zero (n := n)))).join
      (hs.join (initial.join (.constant (term (Term.numeral (n := n) 1))))))
  have right := derive closeLeaves syntaxRest hp
  have left := compareBound w i j hs initial
  have track := useLaw (useLaw (pass9Bound true (pieces left).1 (pieces left).2
    (pieces right).1 (pieces right).2 hs initial (d := fun _ => .numeral 1) (.constant _) values) left) right
  have up := useLaw (pass11Bound true (pieces track).1 (pieces track).2 root initial
    (d := fun _ => .zero) (.constant _) values) track
  exact ⟨bin _ root values,(pieces up).2,useLaw (beginRuleBound true root (pieces up).2 values) up⟩

theorem trialBound (s : Shifting n) (w i j : Term n) :
    Der (fun A => Cert.Vault.Correspondence.agreement (Minimum.frame w i) (Minimum.frame w j)
      (Minimum.question A) (Minimum.trial A i)) := by
  have lo : Syntax Minimum.lowerBody :=
    syntaxByTerm (t := Arithmetic.Certificate.GateCode.lower (.var 0))
      (fun A => Arithmetic.Certificate.GateCode.lowerEq A (x := .var 0) rfl)
  have u : Syntax (fun A => .exN (Minimum.lowerBody A)) := (Below.constant 11).join lo
  have f := (readTag 11 (readVal (n := n) (codePrice lo))).out
  have h : Small (fun _ => Env.nums (Minimum.frame w i)) := .constant _
  have close := (Equal.binary (Library.Partial.Walk.run true) f.symm (.refl h)).trans
    (codeEq (w := fun _ => Minimum.frame w i) u (.constant _))
  have e := (liftRest s w i).trans (liftRest s w j).symm
  have l := tagEq 11 (combineEq 9 (Equal.fixed (.refl (compareOut w i))) e)
  exact (close.trans (l.trans (closedTrial w i j).symm)).cert

end AgreementCost

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
