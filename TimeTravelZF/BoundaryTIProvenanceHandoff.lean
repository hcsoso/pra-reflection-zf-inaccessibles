import TimeTravelZF.BoundaryTIProvenanceShiftRequest
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Travel TreeScan.Travel.Agreement
open ProofTree.Depth Inputs Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open NumericBridge (Matches quoted)
open NumericBridge renaming Position → Occurs
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
variable {n m : Nat} {Δ : List (Formula n)} {w z x y t g : Term n}
variable {xs : List (Term n)} {i j d : Nat} {A T : Signed.Formula}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded (field stamp logged fieldEq entryAt)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall (reference sourceEq)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (fieldsAt)
open Answers
variable {test : Program 1}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open ProofTree.Depth NumericBridge
variable {G : Tower.Site n} {u f c : Term n}
open Track.Batch (noteAt refAt)
open Inputs
variable {R : Formula n}
variable {D : Tower.PairData n}

def delivered (test : Program 1) (T : Signed.Formula) (G : Tower.Site n) (D : Tower.PairData n)
    (g labels x c w z : Term n) (i : Nat) (A : Signed.Formula) :=
  let out := Tower.write G D g w Signed.Term.var z i A
  Formula.conj (intact test T out.log)
    (Tower.prepared (G.update out.log) labels w (quoted Signed.Term.var A) x c
      (NumericBridge.emit out.dir w Signed.Term.var z i A))

def assemble (labels : Term n) (pos : Occurs T i A) (scope : A.arity ≤ xs.length)
    (stock : Proof Δ (resources test T G D g w))
    (req : Proof Δ (request (G.update g) x c w xs A))
    (ok : Proof Δ (Witness.supports xs z A)) :
    Proof Δ (delivered test T G D g labels x c w z i A) := by
  have h := decode (Proof.conjLeft (Proof.conjRight req))
  have funds := Proof.conjRight stock
  have rows := Tower.register G g pos (Proof.conjLeft funds)
    (D := D) (w := w) (.conjLeft (.conjRight funds)) (.conjRight (.conjRight funds)) Signed.Term.var z
  have dest := Tower.preserve (G := G) (Tower.grows G D g w Signed.Term.var z i A) (Proof.conjLeft req)
  exact .conjIntro (write G D A pos scope h (.conjLeft stock) ok)
    (.conjIntro dest (NumericBridge.towerProof _ labels h ok rows))

def handoff (test : Program 1) (T : Signed.Formula) (G : Tower.Site n) (D : Tower.PairData n)
    (g labels x c w : Term n) (xs : List (Term n)) (i : Nat) (A : Signed.Formula) :=
  Formula.ex (.conj (Witness.supports (xs.map rise) (.var 0) A)
    (delivered test T (raised G) (nextPair D) (rise g) (rise labels) (rise x) (rise c)
      (rise w) (.var 0) i A))

def openExists {Δ : List (Formula (n+1))} {P : Formula (n+1)} (h : Proof Δ P) :
    Proof Δ (Formula.ex (n := n) P).weaken := by
  refine .exIntro (.var 0) ?_
  rw [Formula.instantiate,Formula.subst_rename]
  have eq : (Fin.cases (Term.var (n := n+1) 0) Term.var ∘
      (Fin.cases (motive := fun _ => Fin (n+2)) 0 (fun i : Fin n => i.succ.succ))) =
      Term.var := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [eq,Formula.subst_var]
  exact h

def deliver (labels : Term n) (pos : Occurs T i A) (scope : A.arity ≤ xs.length)
    (stock : Proof Δ (resources test T G D g w))
    (req : Proof Δ (request (G.update g) x c w xs A)) :
    Proof Δ (handoff test T G D g labels x c w xs i A) := by
  let P := resources test T G D g w
  let Q := request (G.update g) x c w xs A
  let S := Witness.supports (xs.map rise) (.var 0) A
  refine .impElim (.impElim (.impIntro (.impIntro ?_)) stock) req
  refine .exElim (A := S) (.conjRight (.conjRight (.logical (.premise .zero)))) ?_
  have lifted : Proof (S :: (Q :: P :: Δ).map Formula.weaken) Q.weaken :=
    .logical (.premise (.succ .zero))
  have supply : Proof (S :: (Q :: P :: Δ).map Formula.weaken) P.weaken :=
    .logical (.premise (.succ (.succ .zero)))
  unfold Q at lifted
  unfold P at supply
  rw [liftRequest,liftSite] at lifted
  rw [liftResources] at supply
  apply openExists
  exact .conjIntro (.logical (.premise .zero))
    (assemble (rise labels) pos (by simpa using scope) supply lifted (.logical (.premise .zero)))

end TimeTravelZF.Inaccessible.Induction.Provenance
