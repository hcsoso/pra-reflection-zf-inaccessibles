import TimeTravelZF.BoundaryGenerateInduction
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

def ticket (op H t : Term n) := pair op (pair H t)
def nine (a b c d e f g h i : Term n) :=
  pair (pair (pair a b) (pair c d)) (pair (pair e f) (pair g (pair h i)))
def five (a b c d e : Term n) := pair (pair a b) (pair c (pair d e))

def drawTicket (d g m r s a i f x : Term n) :=
  ticket .zero .zero (nine d g m r s a i f x)

def drawOK (out : Proof Δ (.eq z (drawTicket d g m r s a i f x)))
    (board : Proof Δ (.eq src.board (chargedBody d g m (.unary .succ r) s)))
    (plan : Proof Δ (.eq (.binary (Machine.plan k) (chargedBody d g m r s) a)
      (.unary .succ (tag i f x)))) :
    Proof Δ (commandGuard k cfg src (raw z) z) := by
  have data := rightField (rightField out)
  have e0 := (leftField (leftField (leftField data)))
  have e1 := (rightField (leftField (leftField data)))
  have e2 := (leftField (rightField (leftField data)))
  have e3 := (rightField (rightField (leftField data)))
  have e4 := (leftField (leftField (rightField data)))
  have e5 := (rightField (leftField (rightField data)))
  have e6 := (leftField (rightField (rightField data)))
  have e7 := (leftField (rightField (rightField (rightField data))))
  have e8 := (rightField (rightField (rightField (rightField data))))
  have move {u v : Term n} (eq : Proof Δ (.eq u v)) :=
    mapTwo .pairCode e0 (mapTwo .pairCode e1 (mapTwo .pairCode e2 (mapTwo .pairCode eq e4)))
  have act := mapTwo (Machine.plan k) (move e3) e5
  have label := mapTwo .pairCode e6 (mapTwo .pairCode e7 e8)
  exact miss (.conjIntro (leftField out) (miss (.conjIntro (leftField (rightField out)) (.conjIntro
    (board.eqTrans (move (mapOne .succ e3)).symmEq)
    (act.eqTrans (plan.eqTrans (mapOne .succ label).symmEq))))))

def resetTicket (d g m s x : Term n) := ticket .one .zero (five d g m s x)

def resetOK (out : Proof Δ (.eq z (resetTicket d g m s x)))
    (board : Proof Δ (.eq src.board (Target.body d g m s)))
    (step : Proof Δ (.eq (.ternary (Machine.descendCode k) cfg.budget (pair src.log src.board) x)
      (.unary .succ (Target.board src.log d g m cfg.budget (.unary .succ x))))) :
    Proof Δ (commandGuard k cfg src (raw z) z) := by
  have data := rightField (rightField out)
  have e0 := (leftField (leftField data))
  have e1 := (rightField (leftField data))
  have e2 := (leftField (rightField data))
  have e3 := (leftField (rightField (rightField data)))
  have e4 := (rightField (rightField (rightField data)))
  have prior := mapTwo .pairCode e0 (mapTwo .pairCode e1 (mapTwo .pairCode e2 e3))
  have after := mapTwo .pairCode e0 (mapTwo .pairCode e1 (mapTwo .pairCode e2
    (mapTwo .pairCode (.refl cfg.budget) (mapOne .succ e4))))
  exact skip (miss (.conjIntro (leftField out) (.conjIntro (board.eqTrans prior.symmEq)
    ((mapThree (Machine.descendCode k) (.refl _) (.refl _) e4).eqTrans
      (step.eqTrans (mapOne .succ (mapTwo .pairCode (.refl _) after)).symmEq)))))

/-- A draw request needs only its birth code. Recover the debited
board and the plan fields from the current machine state. -/
def parts (b : Term n) := fst (snd b)
def charge (b : Term n) := Term.unary .pred (fst (controls b))
def pointer (b : Term n) := snd (controls b)
def debit (b : Term n) := chargedBody (fst b) (parts b) (companions b) (charge b) (pointer b)
def label (k : Nat) (b a : Term n) := Term.unary .pred (.binary (Machine.plan k) (debit b) a)
def issueDraw (k : Nat) (b a : Term n) :=
  let v := label k b a
  drawTicket (fst b) (parts b) (companions b) (charge b) (pointer b) a
    (fst v) (fst (snd v)) (snd (snd v))

def issueReset (b x : Term n) :=
  resetTicket (fst b) (parts b) (companions b) (controls b) x

def baseRead (board : Proof Δ (.eq b (Target.body d g m s))) :
    Proof Δ (.eq (fst b) d) × Proof Δ (.eq (parts b) g) ×
      Proof Δ (.eq (companions b) m) × Proof Δ (.eq (controls b) s) :=
  ⟨leftField board, leftField (rightField board),
    leftField (rightField (rightField board)), controlEq board⟩

def resetEq (x : Term n) (board : Proof Δ (.eq b (Target.body d g m s))) :
    Proof Δ (.eq (issueReset b x) (resetTicket d g m s x)) := by
  obtain ⟨ds,gr,ms,ctl⟩ := baseRead board
  exact mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapTwo .pairCode ds gr) (mapTwo .pairCode ms (mapTwo .pairCode ctl (.refl _)))))

def drawEq (board : Proof Δ (.eq b (chargedBody d g m (.unary .succ r) s)))
    (plan : Proof Δ (.eq (.binary (Machine.plan k) (chargedBody d g m r s) a)
      (.unary .succ (tag i f x)))) :
    Proof Δ (.eq (issueDraw k b a) (drawTicket d g m r s a i f x)) := by
  obtain ⟨ds,gr,ms,ctl⟩ := baseRead board
  have cost := (mapOne .pred (leftField ctl)).eqTrans (predSucc _)
  have pin := rightField ctl
  have body := mapTwo .pairCode ds (mapTwo .pairCode gr (mapTwo .pairCode ms (mapTwo .pairCode cost pin)))
  have act := (mapTwo (Machine.plan k) body (.refl a)).eqTrans plan
  have info := (mapOne .pred act).eqTrans (predSucc _)
  exact mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .pairCode (mapTwo .pairCode (mapTwo .pairCode ds gr) (mapTwo .pairCode ms cost))
      (mapTwo .pairCode (mapTwo .pairCode pin (.refl _)) (mapTwo .pairCode (leftField info)
        (mapTwo .pairCode (leftField (rightField info)) (rightField (rightField info)))))))

end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
