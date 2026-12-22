import TimeTravelZF.CertificateSessionRegularResetMove

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.RegularMatch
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
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
variable {n k : Nat} {Δ : List (Formula n)} {g v s t table N p b : Term n}
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
set_option pp.maxSteps 270

open Service.Regular
variable {c : Term n}

def refresh
    (root : Proof Δ (.eq (header g).budget (Launch.limit c)))
    (items : Proof Δ (itemOutput k g v table t))
    (matched : Proof Δ (result k g v t))
    (step : Proof Δ (IndexedReset.result k g v s
      (candidate k g (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))))) :
    Proof Δ (refreshed k g v s table t) := by
  let src := Generate.decode v
  let dst := Generate.decode s
  let args := fst (fst (clauses t))
  let certs := fst (snd (clauses t))
  let F := fst (snd (snd (clauses t)))
  let z := keyAt t
  let y := candidate k g args certs F
  let N := (header g).budget
  let log := fst (papers t)
  let shelf := snd (snd (localData t))
  have old := Proof.conjLeft (Proof.conjLeft (Proof.conjRight matched))
  have board := Proof.conjLeft (Proof.conjRight step)
  have fresh := Service.Regular.Refill.renew (src := src) (dst := dst) old board
  have fuel := (Proof.conjRight (Proof.conjRight (Proof.conjLeft fresh))).eqTrans root
  have positive := positiveOf (replaceBound fuel.symmEq (.refl _) (Ordinary.liftBy 1 (fitOfGap (zeroAdd _))))
  have ctx : Proof Δ (Selected.contextAt k N table log shelf z src) :=
    Minimum.Reply.restRows (.conjLeft items)
  have carried := Service.Regular.Refill.context (src := src) (dst := dst) (j := y)
    ctx board (Proof.conjLeft step)
  have prepared := Service.Regular.Refill.prepare (dst := dst) (z := z) (shelf := shelf)
    carried (.conjLeft matched) (.conjRight fresh)
  exact .conjIntro step (.conjIntro (.conjIntro positive (fitOfGap (zeroAdd _))) (.conjIntro fresh prepared))

def renewLaw (k : Nat) (σ : Fin 6 → Term n) :=
  let g := σ 0
  let v := σ 1
  let s := σ 2
  let table := σ 3
  let t := σ 4
  let y := candidate k g (fst (fst (clauses t))) (fst (snd (clauses t))) (fst (snd (snd (clauses t))))
  Formula.imp (.eq (header g).budget (Launch.limit (σ 5)))
    (.imp (itemOutput k g v table t)
    (.imp (result k g v t)
    (.imp (IndexedReset.result k g v s y)
      (refreshed k g v s table t))))

def renewProof (k : Nat) : Proof [] (renewLaw k Term.var) := by
  refine .impIntro (.impIntro (.impIntro (.impIntro ?_)))
  exact refresh (k := k) (g := .var 0) (v := .var 1) (s := .var 2) (table := .var 3)
    (t := .var 4) (c := .var 5)
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

theorem renewSub (k : Nat) (σ : Fin 6 → Term n) :
    (renewLaw k Term.var).subst σ = renewLaw k σ := by
  simp only [renewLaw,Formula.subst,outputSub,IndexedReset.resultSub,Term.subst]
  (subst_formulas result refreshed candidate Launch.limit)
  all_goals simp only [Generate.decode,History.header,fst,snd,Term.subst_unary,Term.subst]
  all_goals rfl

def renewAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Slot.formulaPeak (renewLaw k Term.var) < S.arity)
    (σ : Fin 6 → Term n) : Procedure S Δ (renewLaw k σ) := by
  rw [← renewSub]
  exact .fixed σ (renewProof k) bound

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.RegularMatch
