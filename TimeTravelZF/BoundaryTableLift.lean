import TimeTravelZF.BoundaryTableLiftAtom

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace TableLift
open ObjectLift
open TimeTravelZF.Inaccessible.Deduction.Permanent
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {σ τ : Nat → Nat}
open Track.Batch (changeRight baseAt)
open Cert.Vault.Correspondence (agreement)
open Joint (mask maskPush)
open NumericLift (rebuild terminal castLink pairEq)

def correct {y v x c : Term n} (A : F) {σ τ : Nat → Nat} (e : Bindings Δ σ τ y v)
    (link : Proof Δ (agreement y v (val (form (A.rename σ))) (val (form (A.rename τ)))))
    (old : Proof Δ (Parametric.valid ByTable.testAt N p s log y (val (form (A.rename σ))) x c)) :
    Proof Δ (Parametric.valid ByTable.testAt N p s log v (val (form (A.rename τ))) x (NumericLift.rebuild (A.rename τ) v x c)) := by
  cases A
  case eq i j => exact atomic (.eq i j) e link old (NumericLift.terminal 0 (by decide) _)
  case mem i j => exact atomic (.mem i j) e link old (NumericLift.terminal 1 (by decide) _)
  case prec i j => exact atomic (.prec i j) e link old (NumericLift.terminal 2 (by decide) _)
  case roof i => exact atomic (.roof i) e link old (NumericLift.terminal 3 (by decide) _)
  case bank i => exact atomic (.bank i) e link old (NumericLift.terminal 4 (by decide) _)
  case row i j => exact atomic (.row i j) e link old (NumericLift.terminal 5 (by decide) _)
  case numEq i j => exact atomic (.numEq i j) e link old (NumericLift.terminal 6 (by decide) _)
  case lt i j => exact atomic (.lt i j) e link old (NumericLift.terminal 7 (by decide) _)
  case neg i => exact atomic (.neg i) e link old (NumericLift.terminal 8 (by decide) _)
  case conj A B =>
    have src := pairEq (Δ := Δ) (A.rename σ) (B.rename σ)
    have dst := pairEq (Δ := Δ) (A.rename τ) (B.rename τ)
    have kids := Parametric.split (d := pair (val (form (A.rename σ))) (val (form (B.rename σ)))) (Parametric.relabel (.refl _) src (.refl _) old)
    have nums := arithmeticPair (castLink src dst link)
    have l := correct A e (.conjLeft nums) (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids)))
    have r := correct B e (.conjRight nums) (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids)))
    exact castHead dst (.conjLeft kids) (ByTable.combine (pointer c) l r)
  case ex A =>
    have src := Library.Encode.tag 10 (ident (Δ := Δ) (form (A.rename (ZF.up σ))))
    have dst := Library.Encode.tag 10 (ident (Δ := Δ) (form (A.rename (ZF.up τ))))
    have kid := Parametric.object (Parametric.relabel (.refl _) src (.refl _) old)
    have nums := arithmeticObject (lhs x) (lhs x) (castLink src dst link)
    have sub := correct A (e.obj _) nums (.conjRight (.conjRight kid))
    exact castHead dst (.conjLeft kid) (ByTable.packObject (pointer c) .zero (.conjLeft (.conjRight kid)) sub)
  case exN A =>
    have src := Library.Encode.tag 11 (ident (Δ := Δ) (form (A.rename σ)))
    have dst := Library.Encode.tag 11 (ident (Δ := Δ) (form (A.rename τ)))
    have kid := Parametric.number (Parametric.relabel (.refl _) src (.refl _) old)
    have nums := Fusion.Form.openBoth (lhs x) (castLink src dst link)
    have sub := correct A (e.num _) nums (.conjRight kid)
    exact castHead dst (.conjLeft kid) (ByTable.packNumber (pointer c) .zero sub)
termination_by structural A
end TableLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
