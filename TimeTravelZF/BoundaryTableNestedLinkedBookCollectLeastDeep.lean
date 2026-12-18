import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastSlots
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
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace LeastDeep
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Right.ArithmeticCopy renaming read → readDeep
open Cert.Vault.Correspondence (agreement)
open NumericLift (castLink)
variable {op : Program 2}

def split (tree : Proof Δ (Parametric.valid op N p s log y (tagTerm 9 f) x c)) (h : Proof Δ (Deep.ok c)) :
    Proof Δ (.conj (Deep.ok (lhs c)) (Deep.ok (rhs c))) :=
  .impElim (.conjLeft (.conjRight (readDeep tree h))) (headEq _ _)

def unpackObject (tree : Proof Δ (Parametric.valid op N p s log y (tagTerm 10 f) x c)) (h : Proof Δ (Deep.ok c)) :
    Proof Δ (Deep.ok (lhs c)) :=
  .impElim (.conjLeft (.conjRight (.conjRight (readDeep tree h)))) (headEq _ _)

def unpackNumber (tree : Proof Δ (Parametric.valid op N p s log y (tagTerm 11 f) x c)) (h : Proof Δ (Deep.ok c)) :
    Proof Δ (Deep.ok (lhs c)) :=
  .impElim (.conjRight (.conjRight (.conjRight (readDeep tree h)))) (headEq _ _)


def castRoot (e : Proof Δ (.eq g f))
    (h : Proof Δ (Deep.ok (node (header f x y z) a b))) :
    Proof Δ (Deep.ok (node (header g x y z) a b)) :=
  (mapTwo (paramCourse Deep.step) (mapTwo .nodeCode (mapTwo .pairCode e (.refl _))
    (.refl _)) (.refl _)).eqTrans h

def entry (link : Proof Δ (agreement y v f g)) (same : Proof Δ (compatible f g))
    (old : Proof Δ (Parametric.valid op N p s log y f x c)) (h : Proof Δ (Deep.ok c)) :
    Proof Δ (Truth.entry v g x) := by
  have root := Proof.conjLeft (readDeep old h)
  refine .conjIntro (Truth.change link (.conjLeft root)) (.impIntro ?_)
  let P := Formula.eq (hd g) (.numeral 11)
  have tg : Proof (P :: Δ) P := assumeEq
  have tag := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tg
  exact Truth.moveBody (PRA.under P link) (.refl _)
    (.impElim (PRA.under P (.conjRight root)) tag)

def atomic (A : F) (σ : Nat → Num)
    (link : Proof Δ (agreement y v (val (form (A.substN σ))) (val (form A))))
    (old : Proof Δ (Parametric.valid op N p s log y (val (form (A.substN σ))) x c))
    (h : Proof Δ (Deep.ok c)) (stop : Proof Δ (Cert.terminalTag (val (form A)))) :
    Proof Δ (Deep.ok (node (header (val (form A)) x v (pointer c)) .zero .zero)) :=
  Deep.make _ _ (.conjIntro (entry link (Signature.reverse (Signature.numbers A σ)) old h)
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft stop)) assumeEq)))
      (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight stop))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight stop))) assumeEq))))))

def numbers {y v x c : Term n} (A : F) (σ : Nat → Num)
    (link : Proof Δ (agreement y v (val (form (A.substN σ))) (val (form A))))
    (old : Proof Δ (Parametric.valid op N p s log y (val (form (A.substN σ))) x c))
    (h : Proof Δ (Deep.ok c)) :
    Proof Δ (Deep.ok (NumericLift.rebuild A v x c)) := by
  cases A
  case eq => exact atomic _ σ link old h (NumericLift.terminal 0 (by decide) _)
  case mem => exact atomic _ σ link old h (NumericLift.terminal 1 (by decide) _)
  case prec => exact atomic _ σ link old h (NumericLift.terminal 2 (by decide) _)
  case roof => exact atomic _ σ link old h (NumericLift.terminal 3 (by decide) _)
  case bank => exact atomic _ σ link old h (NumericLift.terminal 4 (by decide) _)
  case row => exact atomic _ σ link old h (NumericLift.terminal 5 (by decide) _)
  case numEq => exact atomic _ σ link old h (NumericLift.terminal 6 (by decide) _)
  case lt => exact atomic _ σ link old h (NumericLift.terminal 7 (by decide) _)
  case neg => exact atomic _ σ link old h (NumericLift.terminal 8 (by decide) _)
  case conj A B =>
    have dst := NumericLift.pairEq (Δ := Δ) A B
    have src := NumericLift.pairEq (Δ := Δ) (A.substN σ) (B.substN σ)
    have tree := Parametric.relabel (.refl _) src (.refl _) old
    have chk := split tree h
    have kids := Proof.conjRight (Parametric.split tree)
    have nums := arithmeticPair (castLink src dst link)
    have l := numbers A σ (.conjLeft nums)
      (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft kids)) (.conjLeft chk)
    have r := numbers B σ (.conjRight nums)
      (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight kids)) (.conjRight chk)
    exact castRoot dst (Deep.combine l r)
  case ex A =>
    have dst := Encode.tag 10 (ident (Δ := Δ) (form A))
    have src := Encode.tag 10 (ident (Δ := Δ) (form (A.substN σ)))
    have tree := Parametric.relabel (.refl _) src (.refl _) old
    have nums := arithmeticObject (lhs x) (lhs x) (castLink src dst link)
    have sub := numbers A σ nums (.conjRight (.conjRight (Parametric.object tree))) (unpackObject tree h)
    exact castRoot dst (Deep.object sub)
  case exN A =>
    have dst := Encode.tag 11 (ident (Δ := Δ) (form A))
    have src := Encode.tag 11 (ident (Δ := Δ) (form (A.substN (Aux.under σ))))
    have tree := Parametric.relabel (.refl _) src (.refl _) old
    have nums := Fusion.Form.openBoth (lhs x) (castLink src dst link)
    have sub := numbers A (Aux.under σ) nums (.conjRight (Parametric.number tree)) (unpackNumber tree h)
    have root := entry link (Signature.reverse (Signature.numbers (.exN A) σ)) old h
    exact castRoot dst (Deep.make _ _ (.conjIntro (Truth.cast dst (.refl _) root)
      (.conjIntro (inactive (by decide))
        (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ sub))))))
termination_by structural A

end LeastDeep
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
