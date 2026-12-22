import TimeTravelZF.CertificateSessionMinimumMajorantRowsRegularRestore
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

open Minimum (ltPair argument)
variable {r m q l ctx xs cs Q G a₁ a₂ : Term n}

def descent (parts : Proof Δ (questionEq Q r))
    (link : Proof Δ (agreement (Minimum.frame (Minimum.frame w j) (lhs x)) (Minimum.frame w (lhs x)) r a))
    (inv : Proof Δ (rule k labels N table p b s log bound
      (Minimum.frame (Minimum.frame w j) (lhs x)) (Minimum.frame w (lhs x))
      (rhs (rhs x)) (rhs (lhs c)) r a d))
    (h : Proof Δ (Service.Least.verified k labels N table p b s log bound
      (Minimum.frame w j) (tagTerm 11 Q) x c)) :
    Proof Δ (.conj (Internal.lower j (.unary .succ (lhs x)))
      (Service.Least.verified k labels N table p b s log bound (Minimum.frame w (lhs x)) a (rhs (rhs x)) d)) := by
  have src := Proof.conjLeft h
  have body := Proof.conjRight h
  have pair := Proof.conjRight (Parametric.number src)
  have tree := Parametric.relabel (.refl _) parts (.refl _) pair
  have kids := Proof.conjRight (Parametric.split tree)
  have l := Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (Proof.conjLeft kids)
  have r := Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (Proof.conjRight kids)
  have safe := LeastEdges.split tree (LeastEdges.unpackNumber src (Proof.conjLeft (Proof.conjLeft body)))
  have deep := LeastDeep.split tree (LeastDeep.unpackNumber src (Proof.conjRight body))
  have seen := LeastSlots.split tree (LeastSlots.unpackNumber src (Proof.conjRight (Proof.conjLeft body)))
  have strict := ltPair (w := w) (j := j) (i := lhs x)
    (Proof.conjLeft (Proof.conjLeft (Nested.Right.ArithmeticCopy.read l (Proof.conjLeft deep))))
  exact .conjIntro strict (fromRule inv
    (NumericLift.extendObjects true (lhs x) (.conjLeft (Env.extendEq true w j))) link r
    (.conjRight safe) (.conjRight seen) (.conjRight deep))

open Library.Partial.Walk (opened code)
def opens (w i g : Term n) :=
  Formula.eq (Library.Partial.Walk.opened (tl (Library.Partial.Walk.code w (tagTerm 11 g))) i) (Library.Partial.Walk.code (Env.extended true w i) g)

def deepNumber (opening : Proof Δ (opens y t g)) (e : Proof Δ (.eq (lhs x) t))
    (body : Proof Δ (Nested.tree k N table p b s log bound (Env.extended true y t) g q a))
    (h : Proof Δ (Deep.ok a)) :
    Proof Δ (Deep.ok (TreeScan.node (Cert.header (tagTerm 11 g) x y z) a .zero)) := by
  have root := Proof.conjLeft (Proof.conjLeft (Nested.Right.ArithmeticCopy.read body h))
  have first := (Library.Partial.Walk.start (Δ := Δ) true (tagTerm 11 g) (Env.nums y)).eqTrans
    (Library.Partial.Walk.at11 true _ _ _ (Rename.initial _ _))
  have live : Proof Δ (Truth.holds y (tagTerm 11 g)) :=
    Truth.change first.symmEq (.conjIntro (inactive (by decide)) (inactive (by decide)))
  have rel : Proof Δ (.eq (Truth.body (Library.Partial.Walk.code y (tagTerm 11 g)) x) (Library.Partial.Walk.code (Env.extended true y t) g)) :=
    (mapTwo (Library.Partial.Walk.run false) (.refl _) e).eqTrans opening
  exact Deep.make _ _ (.conjIntro
    (.conjIntro live (.impIntro (PRA.under _ (Truth.change rel.symmEq root))))
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ h)))))

def offered (g a q w i x y c d : Term n) :=
  let joint := joinCode 9 a (Exit.neg q)
  let tree := TreeScan.node (Cert.header joint (evidencePair x y) (Minimum.frame w i) .zero) c d
  TreeScan.node (Cert.header (tagTerm 11 g) (argument i x y) w .zero) tree .zero

def offerResult (opening : Proof Δ (opens w i g))
    (join : Proof Δ (.eq g (joinCode 9 a (Exit.neg q))))
    (yes : Proof Δ (Service.Least.verified k labels N table p b s log bound (Minimum.frame w i) a x c))
    (no : Proof Δ (Service.Least.verified k labels N table p b s log bound (Minimum.frame w i) (Exit.neg q) y d)) :
    Proof Δ (Service.Least.verified k labels N table p b s log bound w (tagTerm 11 g) (argument i x y)
      (offered g a q w i x y c d)) := by
  have both := Nested.combine .zero (Proof.conjLeft yes) (Proof.conjLeft no)
  have body := Parametric.relabel (.refl _) join.symmEq (.refl _) both
  have l := Proof.conjRight yes
  have r := Proof.conjRight no
  exact .conjIntro (Nested.packNumber .zero .zero body)
    (.conjIntro (.conjIntro
      (Ledger.Physical.number (Ledger.Physical.combine (.conjLeft (.conjLeft l)) (.conjLeft (.conjLeft r))))
      (TreeCheck.number (TreeCheck.combine (.conjRight (.conjLeft l)) (.conjRight (.conjLeft r)))))
      (deepNumber opening (ProofTree.leftField 4 _ _) body (Deep.combine (.conjRight l) (.conjRight r))))

end RegularLift

end TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit.Collect.Shared.Reentry.MinimumRows
