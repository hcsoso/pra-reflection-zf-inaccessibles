import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularFixed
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
variable {c d f h x y a u w z i j labels log : Term n}

open Minimum.Reply (indexOf)
attribute [local irreducible] Arithmetic.Certificate.term

structure Agreements (n : Nat) : Prop where
  remove : ∀ w i j : Term n, Der (fun A => agreement (Minimum.frame (Minimum.frame w j) i)
    (Minimum.frame w i) (Minimum.rest A) (val (form A)))
  trial : ∀ w i j : Term n, Der (fun A => agreement (Minimum.frame w i) (Minimum.frame w j)
    (Minimum.question A) (Minimum.trial A i))
  receiver : ∀ w j : Term n, Der (fun A => agreement (Minimum.frame w j) w (Minimum.liftedGoal A) (Minimum.goal A))
  opened : ∀ w i : Term n, Der (fun A => opens w i (val (form (.conj A (.neg (Aux.Replay.Least.smaller A))))))

theorem source : Syntax id := ⟨.same,fun _ => Nat.le_refl _⟩

theorem applyInverse (tests : Tests n) (k : Nat)
    (labels N table p b s log bound w j x t c : Term n) :
    Der (fun A => rule k labels N table p b s log bound
      (Minimum.frame (Minimum.frame w j) (lhs x)) (Minimum.frame w (lhs x))
      (rhs (rhs x)) (rhs (lhs (Service.Least.alignedTree A t x c))) (Minimum.rest A)
      (val (form A)) (Minimum.answer A w x (Service.Least.alignedTree A t x c))) := by
  let z (A : Aux.F) : Place n :=
    ⟨Minimum.frame (Minimum.frame w j) (lhs x),Minimum.frame w (lhs x),
      rhs (rhs x),rhs (lhs (Service.Least.alignedTree A t x c))⟩
  have hz : Below (fun A => Place.cost (z A)) :=
    (Below.constant (term (Minimum.frame (Minimum.frame w j) (lhs x)))).join
      ((Below.constant (term (Minimum.frame w (lhs x)))).join ((Below.constant (term (rhs (rhs x)))).join
      (Below.generated (Produces.part (Produces.retained t x c)))))
  exact (rules tests k labels N table p b s log bound).derive id (fun _ => Aux.under Aux.nextVar)
    z source syntaxRest hz

theorem lowerTests (tests : Tests n) (s w j cs : Term n) :
    Der (fun A => goalTests s w j cs (val (form (Aux.leastNumber A))) (Minimum.liftedGoal A)) := by
  let z := fst (Cert.pointer (Env.get cs .zero))
  let f := Links.sourceF (refAt z)
  let m := Track.Batch.images z
  exact tests (u := Aux.leastNumber) (σ := fun _ => Aux.nextVar)
    (f := fun _ => f) (s := fun _ => s) (m := fun _ => m) (q := fun _ => Env.obj (Minimum.frame w j))
    syntaxGoal syntaxLifted (.constant _) (.constant _) (.constant _) (.constant _)


theorem bound (k : Nat) (tests : Tests 4) (ag : Agreements 4) : Der (branchLaw regularPart k) := by
  let g := Term.var (n := 4) 0
  let v := Term.var (n := 4) 1
  let table := Term.var (n := 4) 2
  let t := Term.var (n := 4) 3
  let N := (header g).budget
  let dst := Generate.decode v
  let log := fst (papers t)
  let labels := snd (papers t)
  let z := keyAt t
  let F := fst (snd (snd (clauses t)))
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let c := Shelf.returnedTree k N args certs F
  let x := valueAt k N args certs F
  let cs := savedTrees (snd (snd (localData t))) z
  let s := snapshot k dst.log dst.board
  let t₀ := note z
  let u := Annotation.frame t₀
  let w := Minimum.Reply.base u
  let j := indexOf u
  let i := lhs x
  have hq := questionPair 4
  have hg := quotePair 4
  have eqGoal : Equal (fun A => val (n := 4) (form (Aux.leastNumber A))) (fun A => Minimum.goal A) :=
    (readTag 11 (readVal (codePrice syntaxBody))).out
  have shape := signatureDer (n := 4) (u := Aux.leastNumber) (σ := fun _ => Aux.nextVar)
    syntaxGoal syntaxLifted
  have answer : Small (fun A => Minimum.answer A w x (Service.Least.alignedTree A t₀ x c)) :=
    Below.generated (Produces.rebuild (.fixed _) (.fixed _) (Produces.part (Produces.retained t₀ x c)))
  let ρ (A : Aux.F) : Fin 11 → Term 4 :=
    (Fin.cases g (Fin.cases v (Fin.cases table
    (Fin.cases t (Fin.cases (val (form A)) (Fin.cases (Minimum.rest A)
    (Fin.cases (val (form (Minimum.lowerBody A))) (Fin.cases (val (form (.conj A (.neg (Aux.Replay.Least.smaller A))))) (Fin.cases (val (form (Aux.leastNumber A)))
    (Fin.cases (Minimum.liftedGoal A) (Fin.cases (Minimum.answer A w x (Service.Least.alignedTree A t₀ x c)) Fin.elim0)))))))))))
  have hρ : ∀ l, Small (fun A => ρ A l) :=
    (Fin.cases (.constant (term g)) (Fin.cases (.constant (term v)) (Fin.cases (.constant (term table))
    (Fin.cases (.constant (term t)) (Fin.cases (readVal (codePrice source)).out.src (Fin.cases (readVal (codePrice syntaxRest)).out.src
    (Fin.cases hq.src (Fin.cases hg.src (Fin.cases eqGoal.src
    (Fin.cases (readVal (codePrice syntaxLifted)).out.src (Fin.cases answer (fun l => Fin.elim0 l))))))))))))
  have law := Der.fixed (σ := ρ) (fixedSchemaProof k
    (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
    (.var 10)) hρ
  simp only [fixedSchemaSub] at law

  have head := useLaw (useLaw (useLaw (useLaw law hq.cert) hg.cert) eqGoal.cert) shape
  have goal := useLaw (useLaw head (lowerTests tests s w j cs)) (ag.receiver w j)
  have step := useLaw (useLaw goal (ag.trial w i j)) (ag.remove w i j)
  have inv := applyInverse tests k labels N table dst.log dst.board s log (size log) w j x t₀ c
  exact useLaw (useLaw step inv) (ag.opened w i)

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
