import TimeTravelZF.BoundaryTIProvenanceFrozenDynamicTests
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
namespace DynamicLift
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
open LeastLift (leaf castHead)

open TimeTravelZF.Inaccessible.Induction.Transfer.Specialize (formula)
open TimeTravelZF.Inaccessible.Induction.Transfer.Specialize renaming shape → dynamicShape
open Track.Batch

def rebuild (ys : List (Term n)) (j : Nat) (A : F) (v x c : Term n) : Term n :=
  let h := header (formula ys j A) x v (pointer c)
  match A with
  | .conj B D => node h (rebuild ys j B v (lhs x) (lhs c)) (rebuild ys j D v (rhs x) (rhs c))
  | .ex B => node h (rebuild ys j B (Env.extended false v (lhs x)) (rhs x) (lhs c)) .zero
  | .exN B => node h (rebuild ys (j+1) B (Env.extended true v (lhs x)) (rhs x) (lhs c)) .zero
  | _ => node h .zero .zero

def terminal (j : Nat) (small : j < 9) (P : Term n) :
    Proof Δ (Cert.terminalTag (tagTerm j P)) := by
  have h := headEq (Δ := Δ) (.numeral j) P
  exact .conjIntro (.impIntro (.impElim (Anchor.distinct j 9 (by omega))
    ((PRA.under _ h.symmEq).eqTrans assumeEq))) (.conjIntro
      (.impIntro (.impElim (Anchor.distinct j 10 (by omega)) ((PRA.under _ h.symmEq).eqTrans assumeEq)))
      (.impIntro (.impElim (Anchor.distinct j 11 (by omega)) ((PRA.under _ h.symmEq).eqTrans assumeEq))))

def moveBody (xs ys : List (Term n)) (i j : Nat) (A : F)
    (tagged : Proof Δ (.eq (hd (formula ys j A)) (.numeral 8)))
    (old : Proof Δ (Joint.valid f (tl (formula xs i A)) s m q)) :
    Proof Δ (Joint.valid f (tl (formula ys j A)) s m q) := by
  have prior := (Proof.conjLeft (Links.weak (dynamicShape xs ys i j A))).eqTrans tagged
  have whole := changeRight (tagShape prior).symmEq (ObjectWalk.Reverse.negate old)
  exact Joint.neg (changeRight (tagShape tagged) (Numerical.Dynamic.tests xs ys i j A whole))

def inverseLeaf (xs ys : List (Term n)) (i j : Nat) (A : F)
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (formula xs i A) (formula ys j A)))
    (old : Proof Δ (Nested.tree k N table p b s log bound y (formula xs i A) x c))
    (small : Proof Δ (Cert.terminalTag (formula ys j A))) :
    let f := formula ys j A
    Proof Δ (Nested.tree k N table p b s log bound v f x (node (header f x v (pointer c)) .zero .zero)) := by
  let P : Formula n := Formula.eq (hd (formula ys j A)) (.numeral 8)
  have tag : Proof (P :: Δ) P := assumeEq
  have src := Nested.take (PRA.under P (Parametric.active old))
  have same := dynamicShape (Δ := Δ) xs ys i j A
  have before := (PRA.under P (Proof.conjLeft (Links.weak same))).eqTrans tag
  have prior := Proof.impElim (ByTable.take (Proof.conjLeft src)) before
  have body := Proof.conjRight (Proof.conjRight (Proof.conjRight prior))
  have moved := moveBody xs ys i j A tag body
  have row := ByTable.give (.impIntro
    (TableLift.changeBody (PRA.under P same) (PRA.under P link) tag prior moved))
  have base := mapTwo .pairCode (Proof.refl N) (mapTwo .pairCode (Proof.refl table)
    (mapTwo .pairCode (Proof.refl s) (mapTwo .pairCode (Proof.refl log)
      (mapTwo .pairCode (Proof.refl v) e.symmEq))))
  exact LeastLift.leaf (Nested.give (.conjIntro ((mapTwo ByTable.testAt (.refl _) base).eqTrans row)
    (.impIntro (.impElim (.conjRight src) before)))) small

def inverseCorrect {y v x c : Term n} (xs ys : List (Term n)) (i j : Nat) (A : F)
    (e : Proof Δ (.eq (Env.obj y) (Env.obj v)))
    (link : Proof Δ (agreement y v (formula xs i A) (formula ys j A)))
    (old : Proof Δ (Nested.tree k N table p b s log bound y (formula xs i A) x c)) :
    Proof Δ (Nested.tree k N table p b s log bound v (formula ys j A) x (rebuild ys j A v x c)) := by
  cases A
  case eq => exact inverseLeaf xs ys i j _ e link old (terminal 0 (by decide) _)
  case mem => exact inverseLeaf xs ys i j _ e link old (terminal 1 (by decide) _)
  case prec => exact inverseLeaf xs ys i j _ e link old (terminal 2 (by decide) _)
  case roof => exact inverseLeaf xs ys i j _ e link old (terminal 3 (by decide) _)
  case bank => exact inverseLeaf xs ys i j _ e link old (terminal 4 (by decide) _)
  case row => exact inverseLeaf xs ys i j _ e link old (terminal 5 (by decide) _)
  case numEq => exact inverseLeaf xs ys i j _ e link old (terminal 6 (by decide) _)
  case lt => exact inverseLeaf xs ys i j _ e link old (terminal 7 (by decide) _)
  case neg => exact inverseLeaf xs ys i j _ e link old (terminal 8 (by decide) _)
  case conj A B =>
    have kids := Parametric.split (d := pair (formula xs i A) (formula xs i B)) old
    have nums := arithmeticPair link
    have l := inverseCorrect xs ys i j A e (.conjLeft nums) (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids)))
    have r := inverseCorrect xs ys i j B e (.conjRight nums) (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids)))
    exact castHead (.refl _) (.conjLeft kids) (Nested.combine (pointer c) l r)
  case ex A =>
    have kid := Parametric.object old
    have nums := arithmeticObject (lhs x) (lhs x) link
    have sub := inverseCorrect xs ys i j A (NumericLift.extendObjects false _ e) nums (.conjRight (.conjRight kid))
    exact castHead (.refl _) (.conjLeft kid) (Nested.packObject (pointer c) .zero (.conjLeft (.conjRight kid)) sub)
  case exN A =>
    have kid := Parametric.number old
    have nums := Fusion.Form.openBoth (lhs x) link
    have sub := inverseCorrect xs ys (i+1) (j+1) A (NumericLift.extendObjects true _ e) nums (.conjRight kid)
    exact castHead (.refl _) (.conjLeft kid) (Nested.packNumber (pointer c) .zero sub)
termination_by structural A

end DynamicLift
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
