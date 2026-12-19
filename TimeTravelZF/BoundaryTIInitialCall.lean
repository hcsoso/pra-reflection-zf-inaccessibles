import TimeTravelZF.BoundaryTIFrame
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links

open Answers
variable {k m : Nat}

def seed (xs : List (Term n)) := push (Travel.pair .one (pack xs)) .zero

def firstCall (scope : A.arity ≤ xs.length)
    (no : Proof Δ (oracle A .one (pack xs)))
    (t : Checked Δ N p s log u f x c (frameOf w xs) Signed.Term.var A) :
    Proof Δ (offer A N p s log (seed xs) u f x c (frameOf w xs) Signed.Term.var
      (vector (width A) (pack xs)) 0 A) :=
  dispatch (Position.root A) t (atTuple w xs scope (enough (root A false)))
    (Stored.add no (Stored.empty _)) (memHead _ _)

def atRoot {N p s log u f x c w : Term (m+1)}
    (scope : A.arity ≤ m)
    (t : Checked [Denial.root k m A] N p s log u f x c
      (frameOf w (Reflection.variables m)) Signed.Term.var A) :
    let xs := Reflection.variables m
    Proof [Denial.root k m A] (offer A N p s log (seed xs) u f x c
      (frameOf w xs) Signed.Term.var (vector (width A) (pack xs)) 0 A) :=
  firstCall (by simpa only [Reflection.variables,List.length_ofFn] using scope)
    (.conjRight (.logical (.premise .zero))) t

end TimeTravelZF.Inaccessible.Induction.NumericBridge
