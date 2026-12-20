import TimeTravelZF.CertificateInstanceProof

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.AuxCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)

open Aux
open Target (raw l r wrapP c)
open Substitution (raised raisedSucc)
variable {m d k : Nat} {xs : List (Term n)}

def atom (u : Program 2) :=
  ifZero.apply₃ (lhs u) (Target.wrapP 6 (rhs u)) (Target.wrapP 7 (rhs u))
def step :=
  let both := pairCode.apply₂ (fetch l W) (fetch r W)
  choose 0 (atom raw) (choose 1 (wrapP 8 (fetch raw W))
    (choose 2 (wrapP 9 both) (wrapP 11 (fetch raw W))))
def signed := scan step
def N (x : Nat) := atKey step x 0
def atomN (x : Nat) := if fstN x = 0 then node 6 (sndN x) else node 7 (sndN x)

theorem atomEval (u : Program 2) (ρ : Fin 2 → Nat) :
    (atom u).eval ρ = atomN (u.eval ρ) := by
  rw [atom,app₃,eval_ifZero,lhsValue,wrapEq,wrapEq,rhsValue]
  rfl

theorem nodeEq (j x : Nat) : N (node j x) =
    if j = 0 then atomN x else if j = 1 then node 8 (N x)
    else if j = 2 then node 9 (Coding.pair (N (unpair x).1) (N (unpair x).2))
    else node 11 (N x) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  unfold N
  rw [evalScan]
  change (choose 0 _ (choose 1 _ (choose 2 _ _))).eval (Indexed.env step _ _) = _
  simp only [choice,atomEval,wrapEq,app₂,eval_pairCode,Target.rawAt,
    previous,previousL,previousR,unpair_pair]

theorem unchanged (t : Num) : subTerm Signed.Term.var t = t := by
  induction t <;> simp only [subTerm, *]

theorem atomEq (a : Signed.Atom) :
    atomN a.code = formulaCode (ArithTransfer.numericAtom Signed.Term.var a) := by
  cases a <;> simp only [atomN,Signed.Atom.code,fstNode,sndNode,ArithTransfer.numericAtom,
    formulaCode,unchanged,reduceCtorEq,↓reduceIte]

theorem signedEq (A : Signed.Formula) :
    N A.code = formulaCode (ArithTransfer.numeric Signed.Term.var A) := by
  induction A with
  | atom a => rw [Signed.Formula.code,nodeEq]; exact atomEq a
  | neg a ih => rw [Signed.Formula.code,nodeEq,ih]; rfl
  | conj a b l r => rw [Signed.Formula.code,nodeEq,unpair_pair,l,r]; rfl
  | ex a ih =>
    rw [Signed.Formula.code,nodeEq,ih,ArithTransfer.numeric,Transfer.Matrix.underVar]
    rfl

end TimeTravelZF.Arithmetic.Certificate.AuxCode