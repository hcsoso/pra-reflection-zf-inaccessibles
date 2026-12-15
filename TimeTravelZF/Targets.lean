import TimeTravelZF.BoardCodes
import TimeTravelZF.ReplayProgram
import TimeTravelZF.ReflectionCodes
import TimeTravelZF.PiOne

/-!
# The two remaining reductions

Fix the numerical encoding and the proof and translation programs. Both
reductions use the same replay function. Stopping applies to one specified
stream of moves. Arithmetic induction on histories instead takes a definable
family of histories, which need not be a path.
-/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic
open Coding Game Stopping

/-- The two operational correctness obligations remaining for the replay program. -/
structure MovePrograms where
  d : Program 3
  t : Program 3
  draws : ∀ N (s : State) x k, d.eval (three N s.code (pair x k)) =
    Program.Replay.saved State.code (draw N s x k)
  trips : ∀ N (s : State) x z y a j,
    t.eval (three N s.code (pair x (pair z (pair y (pair a j))))) =
    Program.Replay.saved State.code (trip N s x z y a j)

namespace MovePrograms

variable (M : MovePrograms)

def legal : Program 2 := Program.Replay.legal .seedCode M.d M.t

theorem correct : CodesLegal M.legal :=
  Program.Replay.codesLegal (enc := State.code) (init := .seedCode) (d := M.d) (t := M.t)
    ⟨Program.eval_seedCode, M.draws, M.trips⟩

theorem stopping (f : Program 3) :
    (stop (onHistories M.legal) f).Holds Fin.elim0 ↔
      ∀ a b, ∃ i, ¬ legalCode (b + 1)
        ((history .nodeCode f).eval (three i (b+1) a)) = true :=
  stop_iff M.correct f

def theory := HistoryInduction.onHistories M.legal

theorem maximality {m : Nat} (F : HistoryInduction.Family m) (ρ : Fin m → Nat) :
    (HistoryInduction.instanceFor M.theory F).Holds ρ ↔
      MaximalityAt (Legal (HistoryInduction.budget F ρ)) (HistoryInduction.propertyAt F ρ) :=
  HistoryInduction.onHistories_iff M.correct F ρ

/-- A local PRA proof of initialization and preservation would suffice for consistency. -/
def consistency {inv : Program 2} {bound : Program 1} {moves : Program 3}
    (h : (zfData M.legal inv bound moves).Progress) :
    WithStop (onHistories M.legal) conZF := zfConsistency h

/-- The counterexample transformation is a separate PRA derivation. -/
def piOne {inv : Program 2} {bound : Program 1} {moves f : Program 3} {δ : Signed.Formula}
    (h : (zfData M.legal inv bound moves).Progress)
    (c : PiOne.Certificate (zfData M.legal inv bound moves) Reflection.zfSymbols δ f) :
    WithStop (onHistories M.legal)
      (Reflection.instanceFor Reflection.zfSymbols (PiOne.universal δ)) :=
  PiOne.withStop h c

/-- This assembles a single object proof. The uniform proof generator is still required. -/
def reflect {a : Signed.Formula} {F : HistoryInduction.Family 2}
    (h : Reflection.LocalProofs M.theory Reflection.zfSymbols a F) :
    HistoryInduction.Proof M.theory [] (Reflection.instanceFor Reflection.zfSymbols a) :=
  Reflection.derive h

end MovePrograms
end TimeTravelZF.Arithmetic
