import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineFamilyArg
import TimeTravelZF.CertificateSessionMinimumSeedWalkResult
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120

namespace NumericOnly
open TreeScan Lowering
open TreeScan.Travel (fst snd)
open TreeScan.Travel.Inputs
open ObjectWalk (check world)
open ObjectWalk.DiagonalRead (ones accepts)
open SeedDenotation (translated tag arithmetic)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Quoted (numberBody)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j r s : Term n}

def testAt (r d x : Term n) := Formula.imp (Internal.lower r x)
  (.conj (.eq (Rename.Target.entry liftIndex x r (TreeScan.Rename.key r .zero)) x)
    (check x r x r (world r ObjectWalk.Joint.probe (ones d) (ones d))))

def value (r d x : Term n) := Pattern.form (direct (four r d x x)) (testAt (.var 0) (.var 1) (.var 2))

def neg (h : Proof Δ (testAt r d x)) : Proof Δ (testAt r d (tagTerm 8 x)) := by
  refine .impIntro ?_
  let H := Internal.lower r (tagTerm 8 x)
  have u : Proof (H :: Δ) H := .logical (.premise .zero)
  let l := (PRA.under H h).impElim (withinPrev (extendBound u (bodySmaller _ _)))
  exact .conjIntro ((Rename.Target.atNeg _ _ _ _ u).eqTrans (mapTwo .nodeCode (.refl _) l.conjLeft))
    (ObjectWalk.makeNeg u u l.conjRight)

def bind (h : Proof Δ (testAt r d x)) : Proof Δ (testAt r d (tagTerm 11 x)) := by
  refine .impIntro ?_
  let H := Internal.lower r (tagTerm 11 x)
  have u : Proof (H :: Δ) H := .logical (.premise .zero)
  let l := (PRA.under H h).impElim (withinPrev (extendBound u (bodySmaller _ _)))
  exact .conjIntro ((numberBody _ _ _ _ u).eqTrans (mapTwo .nodeCode (.refl _) l.conjLeft))
    (ObjectWalk.makeNumber u u l.conjRight)

def both (h : Proof Δ (testAt r d x)) (k : Proof Δ (testAt r d y)) :
    Proof Δ (testAt r d (joinCode 9 x y)) := by
  refine .impIntro ?_
  let H := Internal.lower r (joinCode 9 x y)
  have u : Proof (H :: Δ) H := .logical (.premise .zero)
  let l := (PRA.under H h).impElim (withinPrev (extendBound u (leftSmaller _ _ _)))
  let q := (PRA.under H k).impElim (withinPrev (extendBound u (rightSmaller _ _ _)))
  exact .conjIntro ((Rename.Target.atJoin _ _ _ _ _ u).eqTrans (mapTwo .nodeCode (.refl _)
    (mapTwo .pairCode l.conjLeft q.conjLeft))) (ObjectWalk.makeBoth u u l.conjRight q.conjRight)

def atom (k : Nat) (h : k = 6 ∨ k = 7) (r d x : Term n) : Proof Δ (testAt r d (tagTerm k x)) := by
  refine .impIntro (.conjIntro ?_ (ObjectWalk.makeNumberAtom k (by omega) (by omega) _ _ _ _ _))
  by_cases h' : k = 6
  · subst k; exact Rename.Target.atNumEq _ _ _ _
  · have j : k = 7 := by omega
    subst k; exact Rename.Target.atLt _ _ _ _

def stable (h : Proof Δ (testAt x d x)) : Proof Δ (.eq (.unary Commute.targetLift x) x) := by
  let xs : Fin 1 → Term n := Fin.cases x Fin.elim0
  exact (binaryComp (Commute.targetRename liftIndex) (.proj 0) (.zero 1) xs
    (.equation (.proj 0 xs)) (.equation (.zero xs))).eqTrans
    ((Commute.launch liftIndex x .zero).eqTrans (h.impElim (withinSelf x)).conjLeft)

def fits (h : Proof Δ (testAt x d x)) : Proof Δ (accepts d x) :=
  ObjectWalk.DiagonalRead.write (h.impElim (withinSelf x)).conjRight

def move (e : Proof Δ (.eq x a)) (f : Proof Δ (.eq d b)) (h : Proof Δ (.eq r c)) :
    Proof Δ (.eq (value r d x) (value c b a)) :=
  Carry.formMove (v := four r d x x) (z := four c b a a)
    (Fin.cases h (Fin.cases f (Fin.cases e (Fin.cases e (fun j => Fin.elim0 j))))) _

theorem numeralAt (v : Fin m → Term n) (k : Nat) :
    Pattern.expr v (.numeral k) = Pattern.expr (fun j => cons .zero (.numeral j.val)) (Term.numeral (n := 0) k) := by
  let σ : Fin 0 → Term m := fun j => Fin.elim0 j
  have h := plugged v σ (.numeral k)
  rw [Pattern.substNum] at h
  rw [h]
  congr 1
  funext j
  exact Fin.elim0 j

def tagEq (k : Nat) (v : Fin m → Term n) (a : Term m) :
    Proof Δ (.eq (tag k (Pattern.expr v a)) (Pattern.expr v (tagTerm k a))) := by
  have e := SeedDenotation.numeralEq (Δ := Δ) (n := n) k
  rw [← numeralAt v k] at e
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e (.refl _))))

theorem composed (v : Fin m → Term n) (a b c : Term m) :
    value (Pattern.expr v a) (Pattern.expr v b) (Pattern.expr v c) =
      Pattern.form (direct v) (testAt a b c) := by
  unfold value testAt
  simp only [Internal.lower,Rename.Target.entry,TreeScan.Rename.key,ObjectWalk.check,ObjectWalk.addr,
    world,ObjectWalk.Joint.probe,ObjectWalk.Joint.dots2,ObjectWalk.Joint.edges,ones,TreeScan.Travel.pair,
    push,Pattern.form,ClaimCode.Path.ArithmeticRead.direct,Links.onFour,Term.subst_binary,Term.subst_zero,Term.subst_one]
  rfl

end NumericOnly
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
