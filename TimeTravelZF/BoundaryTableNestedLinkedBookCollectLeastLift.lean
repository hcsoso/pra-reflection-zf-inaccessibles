import TimeTravelZF.BoundaryTableNestedLinkedBookCollectRegularQuoted
import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimum
import TimeTravelZF.BoundaryTableLiftAtom

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace LeastLift
variable {k : Nat} {table bound : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy

open ObjectLift
open TimeTravelZF.Inaccessible.Deduction.Permanent
open Library.Encode Source.Quote
open ObjectWalk Occurrence
variable {σ τ : Nat → Nat}
open Track.Batch (changeRight baseAt)
open Cert.Vault.Correspondence (agreement)
open Joint (mask maskPush)
open NumericLift (rebuild terminal castLink pairEq)

variable {out : Term n}
def changeCert (e : Proof Δ (.eq out c)) (h : Proof Δ (Parametric.valid (Nested.test k) N p s log y f x c)) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log y f x out) := by
  have kids := mapOne .rightCode (mapOne .pred e)
  have info := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (mapOne .leftCode (mapOne .pred e))))
  have stampEq := mapTwo .nodeCode
    (mapTwo .pairCode (.refl f) (mapTwo .pairCode (.refl x) (mapTwo .pairCode (.refl y) info)))
    (mapTwo .pairCode (mapOne .leftCode kids) (mapOne .rightCode kids))
  exact .conjIntro (e.eqTrans ((Proof.conjLeft h).eqTrans stampEq.symmEq))
    ((mapTwo (paramCourse (Parametric.step (Nested.test k))) e (.refl _)).eqTrans (.conjRight h))

def castHead (ef : Proof Δ (.eq g f)) (ex : Proof Δ (.eq t x))
    (old : Proof Δ (Parametric.valid (Nested.test k) N p s log y f x (node (header f x y z) a b))) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log y g t (node (header g t y z) a b)) :=
  changeCert (mapTwo .nodeCode
    (mapTwo .pairCode ef (mapTwo .pairCode ex (.refl _))) (.refl _))
    (Parametric.relabel (.refl _) ef.symmEq ex.symmEq old)

def leaf (data : Proof Δ (row (Nested.test k) (baseAt N p s log y (Env.obj y)) f x z))
    (other : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log y f x (node (header f x y z) .zero .zero)) :=
  Parametric.make (.conjIntro data
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft other)) assumeEq)))
      (.conjIntro
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight other))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight other))) assumeEq))))))

def inverseLeaf (A : F) (σ : Nat → Num)
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (val (form (A.substN σ))) (val (form A))))
    (old : Proof Δ (Nested.tree k N table p b s log bound y (val (form (A.substN σ))) x c))
    (small : Proof Δ (Cert.terminalTag (val (form A)))) :
    let f := val (form A)
    Proof Δ (Nested.tree k N table p b s log bound v f x (node (header f x v (pointer c)) .zero .zero)) := by
  let P : Formula n := Formula.eq (hd (val (form A))) (.numeral 8)
  have tag : Proof (P :: Δ) P := assumeEq
  have src := Nested.take (PRA.under P (Parametric.active old))
  have same := Signature.reverse (Signature.numbers (Δ := Δ) A σ)
  have before := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tag
  have prior := Proof.impElim (ByTable.take (Proof.conjLeft src)) before
  have body := Proof.conjRight (Proof.conjRight (Proof.conjRight prior))
  have moved := NumericLift.inverseBody A σ tag body
  have row := ByTable.give (.impIntro
    (TableLift.changeBody (PRA.under P same) (PRA.under P link) tag prior moved))
  have base := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl table)
    (mapTwo .pairCode (Proof.refl s) (mapTwo .pairCode (Proof.refl log)
      (mapTwo .pairCode (Proof.refl v) e.symmEq))))
  exact leaf (Nested.give (.conjIntro ((mapTwo ByTable.testAt (.refl _) base).eqTrans row)
    (.impIntro (.impElim (.conjRight src) before)))) small

def inverseCorrect {y v x c : Term n} (A : F) (σ : Nat → Num)
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (val (form (A.substN σ))) (val (form A))))
    (old : Proof Δ (Nested.tree k N table p b s log bound y (val (form (A.substN σ))) x c)) :
    Proof Δ (Nested.tree k N table p b s log bound v (val (form A)) x (NumericLift.rebuild A v x c)) := by
  cases A
  case eq => exact inverseLeaf _ σ e link old (NumericLift.terminal 0 (by decide) _)
  case mem => exact inverseLeaf _ σ e link old (NumericLift.terminal 1 (by decide) _)
  case prec => exact inverseLeaf _ σ e link old (NumericLift.terminal 2 (by decide) _)
  case roof => exact inverseLeaf _ σ e link old (NumericLift.terminal 3 (by decide) _)
  case bank => exact inverseLeaf _ σ e link old (NumericLift.terminal 4 (by decide) _)
  case row => exact inverseLeaf _ σ e link old (NumericLift.terminal 5 (by decide) _)
  case numEq => exact inverseLeaf _ σ e link old (NumericLift.terminal 6 (by decide) _)
  case lt => exact inverseLeaf _ σ e link old (NumericLift.terminal 7 (by decide) _)
  case neg => exact inverseLeaf _ σ e link old (NumericLift.terminal 8 (by decide) _)
  case conj A B =>
    have dst := NumericLift.pairEq (Δ := Δ) A B
    have src := NumericLift.pairEq (Δ := Δ) (A.substN σ) (B.substN σ)
    have kids := Parametric.split (d := pair (val (form (A.substN σ))) (val (form (B.substN σ)))) (Parametric.relabel (.refl _) src (.refl _) old)
    have nums := arithmeticPair (castLink src dst link)
    have l := inverseCorrect A σ e (.conjLeft nums) (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids)))
    have r := inverseCorrect B σ e (.conjRight nums) (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids)))
    exact castHead dst (.conjLeft kids) (Nested.combine (pointer c) l r)
  case ex A =>
    have dst := Library.Encode.tag 10 (ident (Δ := Δ) (form A))
    have src := Library.Encode.tag 10 (ident (Δ := Δ) (form (A.substN σ)))
    have kid := Parametric.object (Parametric.relabel (.refl _) src (.refl _) old)
    have nums := arithmeticObject (lhs x) (lhs x) (castLink src dst link)
    have sub := inverseCorrect A σ (NumericLift.extendObjects false _ e) nums (.conjRight (.conjRight kid))
    exact castHead dst (.conjLeft kid) (Nested.packObject (pointer c) .zero (.conjLeft (.conjRight kid)) sub)
  case exN A =>
    have dst := Library.Encode.tag 11 (ident (Δ := Δ) (form A))
    have src := Library.Encode.tag 11 (ident (Δ := Δ) (form (A.substN (Aux.under σ))))
    have kid := Parametric.number (Parametric.relabel (.refl _) src (.refl _) old)
    have nums := Fusion.Form.openBoth (lhs x) (castLink src dst link)
    have sub := inverseCorrect A (Aux.under σ) (NumericLift.extendObjects true _ e) nums (.conjRight kid)
    exact castHead dst (.conjLeft kid) (Nested.packNumber (pointer c) .zero sub)
termination_by structural A

end LeastLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
