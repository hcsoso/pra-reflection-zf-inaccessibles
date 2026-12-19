import TimeTravelZF.BoundaryTIProvenanceFields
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
open NumericBridge.Tower (Site PairData)
open Transfer.Specialize (actual)

def root (scope : T.arity ≤ xs.length) (old : Proof Δ (intact test T g))
    (no : Proof Δ (NumberTerms.formula xs T).neg) (k : Nat) (N x y u a b w : Term n) :
    Proof Δ (intact test T (logged 11 k N x y u a b g w (actual T xs))) :=
  publish (Occurs.root T) old scope ((NumericBridge.values w xs).restrict scope)
    (Transfer.Specialize.staticShape xs 0 _) (Transfer.Specialize.staticLink w xs _) no k N x y u a b

def write {xs : List (Term n)} {w g z : Term n} {i : Nat}
    (G : NumericBridge.Tower.Site n) (D : PairData n) (A : Signed.Formula)
    (pos : Occurs T i A) (scope : A.arity ≤ xs.length)
    (h : Matches Δ w Signed.Term.var xs A.arity)
    (old : Proof Δ (intact test T g)) (yes : Proof Δ (Witness.supports xs z A)) :
    Proof Δ (intact test T (NumericBridge.Tower.write G D g w Signed.Term.var z i A).log) := by
  match A with
  | .atom _ => exact old
  | .neg B =>
    exact publish pos.neg old scope h (Links.formulaEq (.refl _)) (.refl _) yes
      G.level G.budget D.key D.mark D.page D.first D.second
  | .conj B C =>
    have l := write G D B pos.left (Nat.le_trans (Nat.le_max_left _ _) scope)
      (h.restrict (Nat.le_max_left _ _)) old (z := fst z) (.conjLeft yes)
    exact write G D C pos.right (Nat.le_trans (Nat.le_max_right _ _) scope)
      (h.restrict (Nat.le_max_right _ _)) l (z := snd z) (.conjRight yes)
  | .ex B =>
    have le : B.arity ≤ (Signed.Formula.ex B).arity+1 := by
      simp only [Signed.Formula.arity]; omega
    have hx := (h.extend (fst z)).restrict le
    rw [Transfer.Matrix.underVar] at hx
    rw [NumericBridge.Tower.write,Transfer.Matrix.underVar]
    exact write G D B pos.ex (by simp only [List.length_cons]; omega) hx old (z := snd z) yes
termination_by structural A

end TimeTravelZF.Inaccessible.Induction.Provenance
