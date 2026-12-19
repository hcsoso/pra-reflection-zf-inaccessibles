import TimeTravelZF.BoundaryTISpecializeShape
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library TreeScan.Library.Partial
variable {n : Nat} {Δ : List (Formula n)}
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
open Source.Quote (form)
open Library.Encode (val)
open NumericBridge (frameOf)
open Source.Quote (num)
open Literal (numeral protect)
variable {w g : Term n}

open TreeScan.Travel TreeScan.Travel.Agreement
open Inputs.Archive Inputs.Archive.Links
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {u f x c v : Term n} {xs : List (Term n)}
open TreeScan.Travel.Agreement.ProofTree.Depth
open Inputs ProofTree
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open NumericBridge
variable {G : Tower.Site n} {A : Signed.Formula}

def actual (A : Signed.Formula) (xs : List (Term n)) :=
  formula xs 0 (ArithTransfer.numeric Signed.Term.var A)

def checkedArgument
    (tree : Proof Δ (Nested.archived G.level G.budget G.table G.pages G.board G.log G.bound u f x c))
    (deep : Proof Δ (Deep.ok c))
    (link : Proof Δ (agreement u w f (actual A xs)))
    (same : Proof Δ (compatible f (actual A xs))) :
    Tower.Checked Δ G u f x c (frameOf w xs) Signed.Term.var A :=
  ⟨tree,deep,link.eqTrans (staticLink w xs _),Links.join same (staticShape xs 0 _)⟩

def dispatch (ok : A.arity ≤ xs.length)
    (tree : Proof Δ (Nested.archived G.level G.budget G.table G.pages G.board G.log G.bound u f x c))
    (deep : Proof Δ (Deep.ok c))
    (link : Proof Δ (agreement u w f (actual A xs)))
    (same : Proof Δ (compatible f (actual A xs)))
    (old : Proof Δ (Stored.valid (Stored.fact A) g))
    (hit : Proof Δ (mem g (Travel.pair .one (Answers.pack xs)))) :
    Proof Δ (Tower.offer A G g u f x c (frameOf w xs) Signed.Term.var
      (Answers.vector (Answers.width A) (Answers.pack xs)) 0 A) := by
  have wide : A.arity ≤ Answers.width A := Answers.enough (Answers.root A true)
  exact Tower.dispatch (Position.root A) (checkedArgument (G := G) tree deep link same)
    (atTuple (A := A) w xs ok wide) old hit

def initial (xs : List (Term n)) := TreeScan.push (Travel.pair .one (Answers.pack xs)) .zero

def first (ok : A.arity ≤ xs.length)
    (tree : Proof Δ (Nested.archived G.level G.budget G.table G.pages G.board G.log G.bound u f x c))
    (deep : Proof Δ (Deep.ok c))
    (link : Proof Δ (agreement u w f (actual A xs)))
    (same : Proof Δ (compatible f (actual A xs)))
    (no : Proof Δ (NumberTerms.formula xs A).neg) :
    Proof Δ (Tower.offer A G (initial xs) u f x c (frameOf w xs) Signed.Term.var
      (Answers.vector (Answers.width A) (Answers.pack xs)) 0 A) :=
  dispatch ok tree deep link same
    (Stored.add (Answers.start ok no) (Stored.empty _)) (memHead _ _)


end TimeTravelZF.Inaccessible.Induction.Transfer.Specialize
