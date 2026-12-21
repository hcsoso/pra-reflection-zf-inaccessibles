import TimeTravelZF.CertificateOperandCases

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Operand
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


open TreeScan (tagTerm joinCode)
open TreeScan.Library.Eval (atCode)
open TreeScan
open TreeScan.Library
open Path (component componentOk unary fromEnv)
open Path.ArithmeticRead (directValid)
open SourceProgram.Checked (quotedTerm quotedPair quotedOk normalized runOk)
open Script.Scan (needLive nonzeroTerm liveEq)
open ArityProgram (termArity)
open Bounds (inTerm)
open Translation (split)
open Walk (Action)
open Template (pairMove)
variable {f t u v z : Term n}

namespace Compute
open TreeScan.Travel (fst snd pair)
open TreeScan.Travel.Agreement hiding project
open Path.ArithmeticRead.Traverse (call callEq five firstArg lastArg)
open Translation (fromTail fromLeft fromRight leftAt rightAt)
open Script.Scan (scopeValue)
open Descent (bump bumpZero bumpNext normalize give take)
variable {e s q : Term n}

def nodeCase (s i x : Term n) : Case s (cons i x) := by
  refine dispatch 0 i x (variableRule s x) ?_
  refine dispatch 1 _ x (literalRule s x) ?_
  refine dispatch 2 _ x (successorRule s x) ?_
  refine dispatch 3 _ x (unpack 3 x (addRule s)) ?_
  refine dispatch 4 _ x (unpack 4 x (mulRule s)) ?_
  exact impossible (Bounds.overflow Bounds.termRows _ x)

def inductionStep : Prefix.Step test := by
  intro k Γ a s h
  refine encode (.impIntro ?_)
  let A := Guard s a
  have inputs : Proof (A :: Γ) A := .logical (.premise .zero)
  have nz : Proof (A :: Γ) (nonzeroTerm a) :=
    .impIntro (.impElim (PRA.under _ (needLive inputs.conjRight))
      ((mapOne termArity (.logical (.premise .zero))).eqTrans (Bounds.nullEq Bounds.termRows)))
  exact changeCase (PairRange.nonempty nz).symmEq (PRA.under _ h)
    inputs.conjLeft inputs.conjRight (nodeCase _ _ _)

def verified (a s : Term n) : Proof Δ (law a s) :=
  decode (Prefix.run _ inductionStep _ _)

def request (w g i p f y a q : Term n) :=
  Formula.imp (.conj (available w g i p f y) (inTerm i a)) (checked q w g (joint a f y))

def full := request (.var (n := 8) 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

theorem free : QuantifierFree full :=
  .imp (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
    (.imp (.eq _ _) .falsum)) (.eq _ _)

def inputs (w g i p f y a q : Term n) : Fin 8 → Term n :=
  Path.ArithmeticRead.Binary.args w g i p f y a q

theorem subFull (w g i p f y a q : Term n) :
    full.subst (inputs w g i p f y a q) = request w g i p f y a q := by
  simp only [full,request,available,checked,seq,cons,expression,envOk,Matching.linksAt,
    inTerm,Bounds.valid,Bounds.fitsWidth,nonzeroTerm,Formula.neg,scopeValue,subJoint,
    Formula.subst,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_one,
    Term.subst_zero,Term.subst]
  rfl

end Compute

end Operand
end TimeTravelZF.Arithmetic.Certificate.ClaimCode