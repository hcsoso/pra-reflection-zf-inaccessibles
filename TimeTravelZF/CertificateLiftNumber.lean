import TimeTravelZF.CertificateAddressQuote

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.LiftNumber
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)
open Source.Quote (form lit num mk)
open SourceProgram (P)
open Pattern (eval)
variable {m : Nat}
open SourceProgram (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq mkEq literal literalEq)
open Aux ZF.Bisimulation
open Script.Counter (matrixCode block bindRev omegaCode)
open Target (raw l r wrapP)
open Indexed (env width)

def bump (d i : Nat) := Signed.Term.var (if i < d then i else i+1)
theorem next (d : Nat) : Aux.under (bump d) = bump (d+1) := by
  funext i
  cases i with
  | zero => simp [Aux.under,ZF.push,bump]
  | succ i =>
    change subTerm nextVar (bump d i) = bump (d+1) (i+1)
    simp only [bump,Nat.succ_lt_succ_iff]
    split <;> rfl

def numStep :=
  let both := pairCode.apply₂ (fetch l W) (fetch r W)
  choose 0 Shift.variableP (choose 1 X (choose 2 (wrapP 2 (fetch raw W))
    (choose 3 (wrapP 3 both) (wrapP 4 both))))
def numP := scan numStep
def N (x d : Nat) := atKey numStep x d

theorem varEq (s : P) (i x d : Nat) :
    Shift.variableP.eval (Indexed.env s (node i x) d) = (bump d x).code := by
  rw [Shift.variableP,app₂,eval_nodeCode,eval_ifLt,Symbol.succEval,Shift.raw,
    rhsValue,Indexed.source,sndNode,Indexed.width,Symbol.zeroEval,bump,Signed.Term.code]

theorem numNode (i x d : Nat) :
    N (node i x) d =
      if i = 0 then (bump d x).code else if i = 1 then node i x
      else if i = 2 then node 2 (N x d)
      else node (if i = 3 then 3 else 4) (Coding.pair (N (unpair x).1 d) (N (unpair x).2 d)) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  unfold N
  rw [evalScan]
  change (choose 0 _ (choose 1 _ (choose 2 _ (choose 3 _ _)))).eval (Indexed.env numStep _ _) = _
  simp only [choice,varEq,Indexed.source,wrapEq,app₂,eval_pairCode,previous,previousL,previousR,unpair_pair]
  by_cases e : i = 3 <;> simp only [e,↓reduceIte]

theorem numEq (t : Num) (d : Nat) :
    N t.code d = (subTerm (bump d) t).code := by
  induction t <;> simp [Signed.Term.code,numNode,subTerm, *]

def stepFor (p : P) :=
  let row := pairCode.apply₂ (p.apply₂ l W) r
  let nums := pairCode.apply₂ (p.apply₂ l W) (p.apply₂ r W)
  let both := pairCode.apply₂ (fetch l W) (fetch r W)
  choose 5 (wrapP 5 row) (choose 6 (wrapP 6 nums) (choose 7 (wrapP 7 nums)
    (choose 8 (wrapP 8 (fetch raw W)) (choose 9 (wrapP 9 both)
      (choose 10 (wrapP 10 (fetch raw W)) (choose 11 (wrapP 11 (fetch raw (succ.apply₁ W))) X))))))

theorem nodeFor (p : P) (i x d : Nat) :
    atKey (stepFor p) (node i x) d =
      let a := (unpair x).1
      let b := (unpair x).2
      let nums := Coding.pair (p.eval (two a d)) (p.eval (two b d))
      if i = 5 then node 5 (Coding.pair (p.eval (two a d)) b)
      else if i = 6 then node 6 nums else if i = 7 then node 7 nums
      else if i = 8 then node 8 (atKey (stepFor p) x d)
      else if i = 9 then node 9 (Coding.pair (atKey (stepFor p) a d) (atKey (stepFor p) b d))
      else if i = 10 then node 10 (atKey (stepFor p) x d)
      else if i = 11 then node 11 (atKey (stepFor p) x (d+1)) else node i x := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  have binder : (fetch raw (succ.apply₁ W)).eval
      (Indexed.env (stepFor p) (node i (Coding.pair a b)) d) = atKey (stepFor p) (Coding.pair a b) (d+1) :=
    Indexed.lookup (Target.rawAt _ _ _ _) ((Symbol.succEval _ _).trans (congrArg Nat.succ (Indexed.width _ _ _)))
      (Indexed.deeper _ (right_lt_node _ _))
  rw [evalScan]
  change (choose 5 _ (choose 6 _ (choose 7 _ (choose 8 _ (choose 9 _ (choose 10 _ (choose 11 _ _))))))).eval
    (Indexed.env (stepFor p) _ _) = _
  simp only [choice,wrapEq,app₂,eval_pairCode,Target.leftAt,Target.rightAt,
    Indexed.width,Indexed.source,previous,previousL,previousR,binder,unpair_pair]

theorem numValue (t : Num) (d : Nat) :
    numP.eval (two t.code d) = (subTerm (bump d) t).code := numEq _ _
theorem formEq (A : F) (d : Nat) :
    atKey (stepFor numP) (formulaCode A) d = formulaCode (A.substN (bump d)) := by
  induction A generalizing d <;>
    simp [formulaCode,nodeFor,F.substN,next,numValue, *]

def number := (scan (stepFor numP)).apply₂ (.proj 0 : Program 1) (.zero 1)
def obj := RenameCode.rename.apply₃ (.proj 0 : Program 1) (.zero 1) (constNat 1 1)
theorem numberEq (A : F) :
    number.eval (Fin.cases (formulaCode A) Fin.elim0) = formulaCode A.liftN := by
  have e : bump 0 = nextVar := by funext i; simp [bump,nextVar]
  exact (SourceProgram.rootEval _ _).trans ((formEq A 0).trans (by rw [e]; rfl))
theorem objEq (A : F) :
    obj.eval (Fin.cases (formulaCode A) Fin.elim0) = formulaCode A.lift := by
  have e : RenameCode.index 0 1 = Nat.succ := by funext i; simp [RenameCode.index]
  rw [obj,app₃,eval_constNat]
  exact (RenameCode.correct A 0 1).trans (by rw [e]; rfl)

end TimeTravelZF.Arithmetic.Certificate.LiftNumber