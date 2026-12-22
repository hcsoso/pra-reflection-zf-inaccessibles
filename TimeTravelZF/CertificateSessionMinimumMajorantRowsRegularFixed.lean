import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularOffer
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

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (changeContext)
open Minimum.Reply (indexOf)
open Minimum (argument)
open Service.Least (two rebuilt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

def align (q t x c : Term n) :=
  let w := Annotation.frame t
  Path.Retain.rebuild .zero (Minimum.frame (Minimum.Reply.base w) (indexOf w)) q x c
    .zero (ProofTree.Context.resume t) q

def owner (w : Term n)
    (numbers : Proof Δ (.eq (Env.nums w) (TreeScan.push (hd (Env.nums w)) (tl (Env.nums w))))) :
    Proof Δ (ProofTree.Context.equalEnv (Minimum.frame (Minimum.Reply.base w) (indexOf w)) w) := by
  have unpack := Env.unpack (Proof.refl (Δ := Δ) (Minimum.Reply.base w))
  have extended := Env.extendEq (Δ := Δ) true (Minimum.Reply.base w) (indexOf w)
  exact .conjIntro ((Proof.conjLeft extended).eqTrans (.conjLeft unpack))
    ((Proof.conjRight extended).eqTrans
      ((mapTwo .nodeCode (.refl _) (.conjRight unpack)).eqTrans numbers.symmEq))

def introduce11 {P Q R S T U V W X Z A R₀ : Formula n}
    (proof : ∀ {Γ : List (Formula n)}, Proof Γ P → Proof Γ Q → Proof Γ R → Proof Γ S → Proof Γ T → Proof Γ U → Proof Γ V → Proof Γ W → Proof Γ X → Proof Γ Z → Proof Γ A → Proof Γ R₀) :
    Proof [] (.imp P (.imp Q (.imp R (.imp S (.imp T (.imp U (.imp V (.imp W (.imp X (.imp Z (.imp A R₀))))))))))) :=
  (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (proof (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))))))))))))))

def fixedSchema (k : Nat) (g v table t a r Q h G l d : Term n) :=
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
  let xs := savedXs z
  let cs := savedTrees (snd (snd (localData t))) z
  let s := snapshot k dst.log dst.board
  let t₀ := note z
  let u := Annotation.frame t₀
  let w := Minimum.Reply.base u
  let j := indexOf u
  let i := lhs x
  let q := tagTerm 11 Q
  let goal := tagTerm 11 h
  let y := Minimum.frame w j
  let tree := align q t₀ x c
  let no := Env.get xs (.unary .succ i)
  let prior := rebuilt q no (Minimum.frame w i) (Cert.pointer (Env.get cs (.unary .succ i)))
  let yes := offered h a q w i (rhs (rhs x)) no d prior
  let recv := rebuilt goal (hd xs) w (Cert.pointer (Env.get cs .zero))
  Formula.imp (questionEq Q r)
   (.imp (.eq h (joinCode 9 a (Exit.neg q)))
    (.imp (.eq G goal)
     (.imp (compatible G l)
      (.imp (goalTests s w j cs G l)
       (.imp (agreement y w l goal)
        (.imp (agreement (Minimum.frame w i) y q (entryTrial i r))
         (.imp (agreement (Minimum.frame y i) (Minimum.frame w i) r a)
          (.imp (rule k labels N table dst.log dst.board s log (size log) (Minimum.frame y i)
            (Minimum.frame w i) (rhs (rhs x)) (rhs (lhs tree)) r a d)
           (.imp (opens w i h)
            (.imp (.conj (prepared k g v table t) (premise q (entries l j r) t))
             (regularPart k g v table t (Service.Least.two goal (Exit.neg goal)) (Service.Least.two yes recv))))))))))))

def fixedSchemaProof (k : Nat) (g v table t a r Q h G l d : Term n) :
    Proof [] (fixedSchema k g v table t a r Q h G l d) := by
  refine introduce11 (fun {Γ} parts join eqGoal shape tests recLink trialLink delete inv opening data => ?_)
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
  let xs := savedXs z
  let cs := savedTrees (snd (snd (localData t))) z
  let s := snapshot k dst.log dst.board
  let t₀ := note z
  let u := Annotation.frame t₀
  let w := Minimum.Reply.base u
  let j := indexOf u
  let i := lhs x
  let q := tagTerm 11 Q
  let goal := tagTerm 11 h
  let y := Minimum.frame w j
  let tree := align q t₀ x c
  have prep := Proof.conjLeft data
  have gate := Proof.conjRight data
  have cert := Proof.conjLeft prep
  have old := Proof.conjLeft cert
  have guards := Proof.conjRight cert
  have rows := Proof.conjLeft (Proof.conjRight prep)
  have e := owner u (Proof.conjLeft (Proof.conjRight (Proof.conjRight gate)))
  have branch := ProofTree.Context.branchEnv (Δ := Γ) (counter t₀) u
  have env : Proof Γ (ProofTree.Context.equalEnv y (ProofTree.Context.resume t₀)) :=
    .conjIntro ((Proof.conjLeft e).eqTrans (Proof.conjLeft branch).symmEq)
      ((Proof.conjRight e).eqTrans (Proof.conjRight branch).symmEq)
  have src := Parametric.relabel (.refl _) (Proof.conjLeft gate) (.refl _) old
  have ctxt := Proof.conjRight (Proof.conjRight (Proof.conjRight gate))
  have saved := changeContext ctxt.symmEq (Shelf.reframe env rows)
  have ready : Proof Γ (Service.Least.verified k labels N table dst.log dst.board s log (size log) y q x tree) :=
    .conjIntro (Path.Retain.PhysicalReturn.reframe env src) (Synthesis.reframe env src guards)
  have step := descent parts delete inv ready
  have denied := recoverTrial labels parts trialLink saved (Proof.conjLeft step)
  have recv := recoverGoal labels eqGoal shape recLink tests saved
  have yes := offerResult opening join (Proof.conjRight step) denied
  exact Service.Least.clashRows yes recv

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8200000 in
theorem fixedSchemaSub (k : Nat) (σ : Fin 11 → Term n) :
    (fixedSchema k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)).subst σ =
      fixedSchema k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10) := by
  (subst_formulas fixedSchema ArithmeticSeed.rows Shelf.valid Tail.checks Deep.aligned Vault.checked Service.Least.replies Minimum.Reply.base)
  all_goals simp only [History.numberSubst,Generate.decode,History.header,History.seriesSubst,
    Travel.pair,TreeScan.push,Travel.size,fst,snd,Term.subst_unary,Term.subst_zero,Term.subst_one,
    Term.subst_binary,Term.subst_ternary,Term.subst]
  all_goals rfl

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
