import TimeTravelZF.TripAgreementProofTreeNumericBuild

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
namespace NumericLift
open Cert.Vault.Correspondence (agreement)
open Track.Batch
open Library.Encode Source.Quote

def pairEq (A B : F) : Proof Δ (.eq (val (form (.conj A B)))
    (joinCode 9 (val (form A)) (val (form B)))) :=
  Library.Encode.tag 9 (Library.Encode.join (ident _) (ident _))

def correct {y v x c : Term n} (A : F) (σ : Nat → Num)
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (val (form A)) (val (form (A.substN σ)))))
    (old : Proof Δ (valid N p s log y (val (form A)) x c)) :
    Proof Δ (valid N p s log v (val (form (A.substN σ))) x (rebuild (A.substN σ) v x c)) := by
  cases A
  case eq => exact atomic _ σ e link old (terminal 0 (by decide) _)
  case mem => exact atomic _ σ e link old (terminal 1 (by decide) _)
  case prec => exact atomic _ σ e link old (terminal 2 (by decide) _)
  case roof => exact atomic _ σ e link old (terminal 3 (by decide) _)
  case bank => exact atomic _ σ e link old (terminal 4 (by decide) _)
  case row => exact atomic _ σ e link old (terminal 5 (by decide) _)
  case numEq => exact atomic _ σ e link old (terminal 6 (by decide) _)
  case lt => exact atomic _ σ e link old (terminal 7 (by decide) _)
  case neg => exact atomic _ σ e link old (terminal 8 (by decide) _)
  case conj A B =>
    have src := pairEq (Δ := Δ) A B
    have dst := pairEq (Δ := Δ) (A.substN σ) (B.substN σ)
    have kids := ProofTree.split (d := pair (val (form A)) (val (form B))) (relabel (.refl _) src (.refl _) old)
    have nums := arithmeticPair (castLink src dst link)
    have l := correct A σ e (.conjLeft nums) (relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids)))
    have r := correct B σ e (.conjRight nums) (relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids)))
    exact castHead dst (.conjLeft kids) (combine (pointer c) l r)
  case ex A =>
    have src := Library.Encode.tag 10 (ident (Δ := Δ) (form A))
    have dst := Library.Encode.tag 10 (ident (Δ := Δ) (form (A.substN σ)))
    have kid := ProofTree.object (relabel (.refl _) src (.refl _) old)
    have nums := arithmeticObject (lhs x) (lhs x) (castLink src dst link)
    have sub := correct A σ (extendObjects false _ e) nums (.conjRight (.conjRight kid))
    exact castHead dst (.conjLeft kid) (packObject (pointer c) .zero (.conjLeft (.conjRight kid)) sub)
  case exN A =>
    have src := Library.Encode.tag 11 (ident (Δ := Δ) (form A))
    have dst := Library.Encode.tag 11 (ident (Δ := Δ) (form (A.substN (Aux.under σ))))
    have kid := ProofTree.number (relabel (.refl _) src (.refl _) old)
    have nums := Fusion.Form.openBoth (lhs x) (castLink src dst link)
    have sub := correct A (Aux.under σ) (extendObjects true _ e) nums (.conjRight kid)
    exact castHead dst (.conjLeft kid) (packNumber (pointer c) .zero sub)
termination_by structural A
end NumericLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
