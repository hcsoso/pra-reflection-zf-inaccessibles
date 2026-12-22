import TimeTravelZF.CertificateSessionMinimumRebuildCodeTerms

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumRebuildCode
open Program Stopping Coding PRLogic
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel TreeScan.Travel.Agreement TreeScan.Travel.Agreement.ProofTree
open TreeScan.Travel.Inputs TreeScan.Travel.Inputs.Archive.Links
open Library.Encode (val)
open Source.Quote (form)
open GateCode (Generates)
open Pattern (eval consEval numeralEval)
open Scan (cons)
open Inaccessible.Induction.Transfer
open Depth.Ledger
variable {n m : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option pp.maxSteps 140
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open Service.Least
open Depth.Ledger.Minimum
open Inaccessible.Deduction.Permanent.Merge.Reserve
namespace Produces
variable {p q r : Aux.F → Term m}

theorem paired (hp : Produces p) (hq : Produces q) :
    Produces (fun A => Travel.pair (p A) (q A)) := bin .pairCode hp hq

theorem tree (hp : Produces p) (hq : Produces q) (hr : Produces r) :
    Produces (fun A => TreeScan.node (p A) (q A) (r A)) := bin .nodeCode hp (paired hq hr)

theorem joined (hp : Produces p) (hq : Produces q) :
    Produces (fun A => Service.Least.two (p A) (q A)) :=
  bin .nodeCode hp (bin .nodeCode hq (fixed _))

theorem denial (hp : Produces p) (x w z : Term m) :
    Produces (fun A => rebuilt (p A) x w z) :=
  tree (paired (tagged 8 hp) (fixed _)) (fixed _) (fixed _)

theorem retained (t x c : Term m) :
    Produces (fun A => alignedTree A t x c) := by
  unfold alignedTree Path.Retain.rebuild Path.run Path.runAt Path.pack
  exact bin _ (fixed _) (paired (fixed _) (paired (paired question (fixed _))
    (paired (fixed _) (paired (fixed _) (paired (fixed _) question)))))

theorem part (hp : Produces p) : Produces (fun A => rhs (lhs (p A))) :=
  unary (Generates.fixed _) (unary (Generates.fixed _) (unary (Generates.fixed _)
    (unary (Generates.fixed _) (unary (Generates.fixed _) (unary (Generates.fixed _) hp)))))

theorem certs (t x c xs cs : Term m) :
    Produces (fun A => Service.Least.certificates A t x c xs cs) := by
  unfold Service.Least.certificates
  refine joined ?_ (denial goal _ _ _)
  unfold offerTree
  refine tree (paired goal (fixed _)) ?_ (fixed _)
  refine tree (paired (tagged 9 (paired quoted (tagged 8 question))) (fixed _)) ?_
    (denial question _ _ _)
  unfold Minimum.answer
  exact rebuild (fixed _) (fixed _) (part (retained t x c))

theorem request (hp : Produces p) (hq : Produces q) (hr : Produces r) (log shelf origin : Term m) :
    Produces (fun A => Synthesis.request (p A) (q A) (r A) log shelf origin) := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨y,hy⟩ := hq
  obtain ⟨z,hz⟩ := hr
  let σ := Service.Least.Output.values x y z (.numeral (term log)) (.numeral (term shelf))
    (.numeral (term origin)) (.numeral (term (.zero : Term m)))
  let u : Term 7 := Synthesis.request (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  refine ⟨Pattern.expr σ u,fun A => ?_⟩
  let τ := Service.Least.Output.values (p A) (q A) (r A) log shelf origin .zero
  have ok : ∀ i, Pattern.eval (Descend.single (formulaCode A)) (σ i) = term (τ i) := by
    intro i
    refine Fin.cases (hx A) (fun j => ?_) i
    refine Fin.cases (hy A) (fun i => ?_) j
    refine Fin.cases (hz A) (fun j => ?_) i
    refine Fin.cases (numeralEval _ _) (fun i => ?_) j
    refine Fin.cases (numeralEval _ _) (fun j => ?_) i
    refine Fin.cases (numeralEval _ _) (fun i => ?_) j
    exact Fin.cases (numeralEval _ _) (fun j => Fin.elim0 j) i
  rw [Pattern.exprEval _ σ τ ok]
  unfold u
  rw [Service.Least.Output.substRequest]
  rfl

theorem resume (k : Nat) (g args cs f log shelf origin : Term m) :
    Produces (fun A => Service.Least.Output.resume k A g args cs f log shelf origin) := by
  unfold Service.Least.Output.resume
  exact request (joined goal (tagged 8 goal)) (certs _ _ _ _ _) goal log shelf origin

theorem programResume (k : Nat) : Generates (Service.Least.Output.program k) := by
  obtain ⟨u,h⟩ := compiled (resume k (.var (n := 7) 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
  refine ⟨GateCode.app 7 u (.numeral (Certificate.args Service.Least.Output.selectors)),fun A => ?_⟩
  rw [Service.Least.Output.program,program,GateCode.app,consEval,numeralEval,consEval,numeralEval,consEval,
    h,numeralEval]
  rfl

end Produces

end TimeTravelZF.Arithmetic.Certificate.MinimumRebuildCode
