import TimeTravelZF.BoundaryTIProvenanceTable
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
variable {k : Nat} {N u a b f y v : Term n}

def recordAt (j k : Nat) (N x y u a b g w f : Term n) :=
  Links.target (stamp j k N x y u a b w) (reference g f .zero .zero .zero)

def fieldAt (j k : Nat) (N x y u a b g w f : Term n) :
    Proof Δ (.eq (frameOf (recordAt j k N x y u a b g w f)) (field j w)) := by
  let t := stamp j k N x y u a b w
  let r := reference g f .zero .zero .zero
  have p := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail (Proof.refl (Δ := Δ) t))))
  have e := Annotation.tail (Annotation.tail (Annotation.tail (Annotation.tail p)))
  exact (Proof.conjLeft (fieldsAt (Proof.refl (Links.target t r)))).eqTrans
    (Annotation.head (Annotation.tail e))

def keyAt (j k : Nat) (N x y u a b g w f : Term n) :
    Proof Δ (.eq (key (recordAt j k N x y u a b g w f)) (.numeral j)) := by
  have h := fieldAt (Δ := Δ) j k N x y u a b g w f
  have e := (mapOne .leftCode h).eqTrans (pairFields.left _ _)
  exact (mapOne .leftCode (mapOne .pred e)).eqTrans (headEq _ _)

def sourceAt (j k : Nat) (N x y u a b g w f : Term n) :
    Proof Δ (.eq (sourceF (recordAt j k N x y u a b g w f)) f) :=
  (Annotation.head (Annotation.tail (Proof.refl (recordAt j k N x y u a b g w f)))).eqTrans
    (sourceEq _ _ _ _ _)

def publish (pos : Occurs T i A) (old : Proof Δ (intact test T g))
    (scope : A.arity ≤ xs.length) (h : Matches Δ v Signed.Term.var xs A.arity)
    (same : Proof Δ (compatible f (quoted Signed.Term.var A)))
    (link : Proof Δ (agreement w v f (quoted Signed.Term.var A)))
    (no : Proof Δ (NumberTerms.formula xs A).neg) (k : Nat) (N x y u a b : Term n) :
    Proof Δ (intact test T (logged (10+(i+1)) k N x y u a b g w f)) := by
  let j := 10+(i+1)
  have e := fieldAt (Δ := Δ) j k N x y u a b g w f
  have s := sourceAt (Δ := Δ) j k N x y u a b g w f
  have env := (mapOne .rightCode (mapOne bindings e)).eqTrans (Proof.conjRight (fieldEq j w)).symmEq
  exact arithmetic pos old (keyAt _ _ _ _ _ _ _ _ _ _ _)
    (saveClaim scope h (Links.join (Links.formulaEq s) same)
      ((mapTwo (Partial.Walk.run true) s env).eqTrans link) no)

end TimeTravelZF.Inaccessible.Induction.Provenance
