import TimeTravelZF.BoundaryCommandTrip
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

/-- The request supplies a birth, a descent position, or a travel
address and grade. The expansion fills the fields checked by replay. -/
def drawCode (k : Nat) : Program 2 :=
  Inputs.Test.term (issueDraw k (decode (.var 0)).board (.var 1))
def issuePair (b a : Term n) :=
  ticket .zero .one (nine (fst b) (parts b) (companions b) (charge b) (pointer b) a .zero .zero .zero)

def doubleCode : Program 2 :=
  Inputs.Test.term (issuePair (decode (.var 0)).board (.var 1))

def doubleCodeEq (v a : Term n) :
    Proof Δ (.eq (.binary doubleCode v a) (issuePair (decode v).board a)) := by
  have e : (issuePair (decode (.var 0)).board (.var 1)).subst (args v a) =
      issuePair (decode v).board a := by
    simp only [issuePair,decode,nine,ticket,parts,charge,pointer,companions,controls,pair,fst,snd,
      Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst]
    all_goals rfl
  rw [← e]
  exact Inputs.Test.termEq (args v a) _

def resetCode : Program 2 :=
  Inputs.Test.term (issueReset (decode (.var 0)).board (.var 1))
def travelCode (k : Nat) : Program 3 :=
  Inputs.Test.term (issueTravel k (decode (.var 0)).log (decode (.var 0)).board (.var 1) (.var 2))

def drawCodeEq (k : Nat) (v a : Term n) :
    Proof Δ (.eq (.binary (drawCode k) v a) (issueDraw k (decode v).board a)) := by
  have e : (issueDraw k (decode (.var 0)).board (.var 1)).subst (args v a) =
      issueDraw k (decode v).board a := by
    simp only [issueDraw,decode,label,drawTicket,nine,ticket,parts,charge,pointer,debit,
      chargedBody,Target.body,Target.pair,companions,controls,pair,fst,snd,
      Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
    all_goals rfl
  rw [← e]
  exact Inputs.Test.termEq (args v a) _

def resetCodeEq (v a : Term n) :
    Proof Δ (.eq (.binary resetCode v a) (issueReset (decode v).board a)) := by
  have e : (issueReset (decode (.var 0)).board (.var 1)).subst (args v a) =
      issueReset (decode v).board a := by
    simp only [issueReset,decode,resetTicket,five,ticket,parts,companions,controls,pair,fst,snd,
      Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst]
    all_goals rfl
  rw [← e]
  exact Inputs.Test.termEq (args v a) _

def travelCodeEq (k : Nat) (v t H : Term n) :
    Proof Δ (.eq (.ternary (travelCode k) v t H)
      (issueTravel k (decode v).log (decode v).board t H)) := by
  have e : (issueTravel k (decode (.var 0)).log (decode (.var 0)).board (.var 1) (.var 2)).subst
      (triple v t H) = issueTravel k (decode v).log (decode v).board t H := by
    simp only [issueTravel,decode,travelTicket,nine,ticket,atDot,atIndex,Return.history,Return.tick,
      pair,fst,snd,Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst]
    all_goals rfl
  rw [← e]
  exact Inputs.Test.termEq (triple v t H) _

def expanded (k : Nat) (v z : Term n) :=
  Term.ternary .ifZero (opcode z)
    (.ternary .ifZero (grade z) (.binary (drawCode k) v (raw z)) (.binary doubleCode v (raw z)))
    (.ternary .ifZero (.unary .pred (opcode z)) (.binary resetCode v (raw z))
      (.ternary (travelCode k) v (raw z) (grade z)))

def expandCode (k : Nat) : Program 2 := Inputs.Test.term (expanded k (.var 0) (.var 1))
def expandEq (k : Nat) (v z : Term n) :
    Proof Δ (.eq (.binary (expandCode k) v z) (expanded k v z)) := by
  have e : (expanded k (.var 0) (.var 1)).subst (args v z) = expanded k v z := by
    simp only [expanded,opcode,raw,grade,fst,snd,Term.subst_binary,Term.subst_unary,
      Term.subst_ternary,Term.subst]
    all_goals rfl
  rw [← e]
  exact Inputs.Test.termEq (args v z) _

def compile (k : Nat) (driver : Program 3) := (expandCode k).apply₂ (.proj 1) driver

variable {driver : Program 3}
def dispatch (k : Nat) (cmd : Proof Δ (.eq (.ternary driver i v g) z)) :
    Proof Δ (.eq (.ternary (compile k driver) i v g) (expanded k v z)) := by
  let ys := triple i v g
  exact (binaryComp (expandCode k) (.proj 1) driver ys (.equation (.proj 1 ys)) cmd).eqTrans
    (expandEq k v z)

def askDraw (a : Term n) := ticket .zero .zero a
def askReset (x : Term n) := ticket .one .zero x
def askTrip (x y s r H : Term n) := ticket (.unary .succ .one) H (addr x y s r)

def emitDraw (k : Nat) (cmd : Proof Δ (.eq (.ternary driver i v g) (askDraw a))) :
    Proof Δ (.eq (.ternary (compile k driver) i v g) (issueDraw k (decode v).board a)) := by
  have op : Proof Δ (.eq (opcode (askDraw a)) .zero) := pairFields.left _ _
  have arg : Proof Δ (.eq (raw (askDraw a)) a) := rightField (pairFields.right _ _)
  have mode : Proof Δ (.eq (grade (askDraw a)) .zero) := leftField (pairFields.right _ _)
  exact (dispatch k cmd).eqTrans ((mapThree .ifZero op (.refl _) (.refl _)).eqTrans
    ((zeroBranch _ _).eqTrans ((mapThree .ifZero mode (mapTwo (drawCode k) (.refl v) arg)
      (.refl _)).eqTrans ((zeroBranch _ _).eqTrans (drawCodeEq _ _ _)))))

def askPair (a : Term n) := ticket .zero .one a

def emitPair (k : Nat) (cmd : Proof Δ (.eq (.ternary driver i v g) (askPair a))) :
    Proof Δ (.eq (.ternary (compile k driver) i v g) (issuePair (decode v).board a)) := by
  have op : Proof Δ (.eq (opcode (askPair a)) .zero) := pairFields.left _ _
  have mode : Proof Δ (.eq (grade (askPair a)) .one) := leftField (pairFields.right _ _)
  have arg : Proof Δ (.eq (raw (askPair a)) a) := rightField (pairFields.right _ _)
  exact (dispatch k cmd).eqTrans ((mapThree .ifZero op (.refl _) (.refl _)).eqTrans
    ((zeroBranch _ _).eqTrans ((mapThree .ifZero mode (.refl _)
      (mapTwo doubleCode (.refl v) arg)).eqTrans ((succBranch _ _ _).eqTrans (doubleCodeEq _ _)))))

def emitReset (k : Nat) (cmd : Proof Δ (.eq (.ternary driver i v g) (askReset x))) :
    Proof Δ (.eq (.ternary (compile k driver) i v g) (issueReset (decode v).board x)) := by
  have op : Proof Δ (.eq (opcode (askReset x)) .one) := pairFields.left _ _
  have arg : Proof Δ (.eq (raw (askReset x)) x) := rightField (pairFields.right _ _)
  have lo := (mapOne .pred op).eqTrans (predSucc _)
  exact (dispatch k cmd).eqTrans ((chooseRight (liveEq op.symmEq (.succNotZero .zero)) _ _).eqTrans
    ((mapThree .ifZero lo (mapTwo resetCode (.refl v) arg) (.refl _)).eqTrans
      ((zeroBranch _ _).eqTrans (resetCodeEq _ _))))

def emitTrip (k : Nat) (cmd : Proof Δ (.eq (.ternary driver i v g) (askTrip x y s r H))) :
    Proof Δ (.eq (.ternary (compile k driver) i v g)
      (issueTravel k (decode v).log (decode v).board (addr x y s r) H)) := by
  let z := askTrip x y s r H
  have op : Proof Δ (.eq (opcode z) (.unary .succ .one)) := pairFields.left _ _
  have arg : Proof Δ (.eq (raw z) (addr x y s r)) := rightField (pairFields.right _ _)
  have gr : Proof Δ (.eq (grade z) H) := leftField (pairFields.right _ _)
  have lo := (mapOne .pred op).eqTrans (predSucc _)
  exact (dispatch k cmd).eqTrans ((chooseRight (liveEq op.symmEq (.succNotZero .one)) _ _).eqTrans
    ((chooseRight (liveEq lo.symmEq (.succNotZero .zero)) _ _).eqTrans
      ((mapThree (travelCode k) (.refl v) arg gr).eqTrans (travelCodeEq _ _ _ _))))

end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
