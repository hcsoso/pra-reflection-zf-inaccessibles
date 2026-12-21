import TimeTravelZF.CertificatePathScanDispatch

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TreeScan.Travel.Inputs
variable {g : Term n}

namespace ArithmeticRead
variable {m : Nat} {xs : Fin m → Term n} {p q u v : Term n}
open TupleSyntax (arithmetic bin)

namespace Traverse
open Translation (split fromTail fromLeft fromRight leftAt rightAt)
variable {e : Term n} {back : Bool}

open Script.Scan (scopeValue needLive)
open ArityProgram (termArity)
open Bounds (inTerm)
open Descent (bump bumpZero bumpNext normalize give take)
variable {s : Term n}

def binaryRule (back : Bool) (s a b : Term n) (j : Nat) (f : Program 2)
    (ar : ∀ {Γ : List (Formula n)}, Proof Γ (.eq (.unary termArity (split (.numeral j) a b))
      (TreeScan.joinValue (.unary termArity a) (.unary termArity b))))
    (op : ∀ {Γ : List (Formula n)} (k : Term n),
      Proof Γ (.eq (TupleSyntax.arithmetic (split (.numeral j) a b) k)
        (bin (program f) (TupleSyntax.arithmetic a k) (TupleSyntax.arithmetic b k))))
    (code : ∀ {Γ : List (Formula n)} (e : Term n),
      Proof Γ (.eq (run back (split (.numeral j) a b) e)
        (double back f e a (run back a e) b (run back b e)))) :
    Case back s (split (.numeral j) a b) := by
  intro Γ old h ok
  have both := Bounds.splitAt ar ok
  have l := use old h (Translation.lhsLt _ _ _) both.conjLeft
  have r := use old h (Translation.rhsLt _ _ _) both.conjRight
  exact changeCode (code _) (changeEnds (binaryRead _ _ _ _ _ _ _ f op) (binaryRead _ _ _ _ _ _ _ f op)
    (Binary.run f h.conjRight.conjRight l r))

def nodeCase (back : Bool) (s i x : Term n) : Case back s (cons i x) := by
  refine dispatch 0 i x (variableRule back s x) ?_
  refine dispatch 1 _ x (literalRule back s x) ?_
  refine dispatch 2 _ x (successorRule back s x) ?_
  refine dispatch 3 _ x (unpack 3 x (fun a b =>
    binaryRule back s a b 3 .add (Bounds.plusEq a b) (TupleSyntax.addEq a b) (addEq back a b))) ?_
  refine dispatch 4 _ x (unpack 4 x (fun a b =>
    binaryRule back s a b 4 .mul (Bounds.timesEq a b) (TupleSyntax.mulEq a b) (mulEq back a b))) ?_
  exact impossible (Bounds.overflow Bounds.termRows _ x)

def inductionStep (back : Bool) : Prefix.Step (test back) := by
  intro k Γ a s h
  refine encode (.impIntro (.impIntro ?_))
  let E := inTerm (snd s) a
  let H := ready (fst s)
  have ok : Proof (E :: H :: Γ) E := .logical (.premise .zero)
  have nz : Proof (E :: H :: Γ) (nonzeroTerm a) :=
    .impIntro (.impElim (PRA.under _ (needLive ok))
      ((mapOne termArity (.logical (.premise .zero))).eqTrans (Bounds.nullEq Bounds.termRows)))
  exact changeCase (PairRange.nonempty nz).symmEq (PRA.under _ (PRA.under _ h))
    (.logical (.premise (.succ .zero))) ok (nodeCase _ _ _ _)

def verified (back : Bool) (a s : Term n) : Proof Δ (law back a s) :=
  decode (Prefix.run _ (inductionStep back) _ _)

end Traverse

end ArithmeticRead

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path